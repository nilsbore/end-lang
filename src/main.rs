use std::collections::HashMap;
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

mod ast;
mod checker;
mod diagnostics;
mod lexer;
mod module_system;
mod parser;

use crate::ast::{Def, Func, Program, Type};
use crate::checker::{
    check_program, check_program_with_imports, ExportRegistry, ImportRequirements, ModuleInterface,
    ModulePath, ResolvedRegistry,
};
use crate::diagnostics::{report, ErrorFormat};
use crate::module_system::{ModuleCollection, ModuleDiscovery};
use crate::parser::parse_program;

/// Dependency graph for module compilation
#[derive(Debug)]
struct DependencyGraph {
    /// Modules in the collection
    modules: Vec<ModulePath>,
    /// Dependencies: module -> list of modules it depends on
    dependencies: HashMap<ModulePath, Vec<ModulePath>>,
}

impl DependencyGraph {
    fn new() -> Self {
        Self {
            modules: Vec::new(),
            dependencies: HashMap::new(),
        }
    }

    fn add_module(&mut self, module_path: ModulePath) {
        if !self.modules.contains(&module_path) {
            self.modules.push(module_path.clone());
            self.dependencies.insert(module_path, Vec::new());
        }
    }

    fn add_dependency(&mut self, module: ModulePath, dependency: ModulePath) -> Result<(), String> {
        self.dependencies.entry(module)
            .or_insert_with(Vec::new)
            .push(dependency);
        Ok(())
    }

    fn validate_no_cycles(&self) -> Result<(), String> {
        // Simple cycle detection - for now just check for direct cycles
        for (module, deps) in &self.dependencies {
            for dep in deps {
                if let Some(dep_deps) = self.dependencies.get(dep) {
                    if dep_deps.contains(module) {
                        return Err(format!("Circular dependency detected between {} and {}",
                            module.to_string(), dep.to_string()));
                    }
                }
            }
        }
        Ok(())
    }

    fn topological_levels(&self) -> Vec<DependencyLevel> {
        let mut levels = Vec::new();
        let mut processed = std::collections::HashSet::new();

        // Start with modules that have no dependencies
        let mut current_level = 0;
        let mut level_modules = Vec::new();

        for module in &self.modules {
            let empty_deps = Vec::new();
            let deps = self.dependencies.get(module).unwrap_or(&empty_deps);
            if deps.is_empty() {
                level_modules.push(module.clone());
                processed.insert(module.clone());
            }
        }

        if !level_modules.is_empty() {
            levels.push(DependencyLevel {
                level: current_level,
                modules: level_modules,
            });
        }

        // Add remaining modules (simplified topological sort)
        current_level += 1;
        let remaining_modules: Vec<ModulePath> = self.modules.iter()
            .filter(|m| !processed.contains(m))
            .cloned()
            .collect();

        if !remaining_modules.is_empty() {
            levels.push(DependencyLevel {
                level: current_level,
                modules: remaining_modules,
            });
        }

        levels
    }
}

/// A level in the dependency graph compilation order
#[derive(Debug)]
struct DependencyLevel {
    level: usize,
    modules: Vec<ModulePath>,
}



/// Three-phase compilation architecture for module collections
fn compile_module_collection(collection: &ModuleCollection) -> Result<(), String> {
    trace!("=== Phase 1: Interface Collection ===");

    // Phase 1: Collect module interfaces from all modules (fully parallel in principle)
    let mut module_interfaces = HashMap::new();
    for (module_path, program) in &collection.modules {
        trace!("Collecting interface for module: {}", module_path.to_string());

        let interface = collect_module_interface(module_path.clone(), program)?;
        module_interfaces.insert(module_path.clone(), interface);
    }

    trace!("Phase 1 complete: Collected {} module interfaces", module_interfaces.len());

    trace!("=== Phase 2: Dependency Resolution ===");

    // Phase 2: Build dependency graph and validate imports
    let dependency_graph = build_dependency_graph(&module_interfaces)?;
    let resolved_registries = resolve_all_imports(&module_interfaces, &dependency_graph)?;

    trace!("Phase 2 complete: Resolved dependencies for {} modules", resolved_registries.len());

    trace!("=== Phase 3: Implementation Compilation ===");

    // Phase 3: Type check implementations with resolved registries
    // (parallel by dependency level in principle)
    for level in dependency_graph.topological_levels() {
        trace!("Compiling dependency level {} with {} modules", level.level, level.modules.len());

        for module_path in &level.modules {
            let program = collection.modules.get(module_path)
                .ok_or_else(|| format!("Module not found: {}", module_path.to_string()))?;
            let registry = resolved_registries.get(module_path)
                .ok_or_else(|| format!("Registry not found: {}", module_path.to_string()))?;

            trace!("Type checking module: {}", module_path.to_string());
            compile_module_implementation(program, registry)?;
        }
    }

    trace!("Phase 3 complete: All modules compiled successfully");
    Ok(())
}

/// Phase 1: Collect exports and imports from a single module
fn collect_module_interface(module_path: ModulePath, program: &Program) -> Result<ModuleInterface, String> {
    // Extract exports and imports without processing function bodies
    let exports = extract_exports(program)?;
    let imports = extract_imports(program)?;

    Ok(ModuleInterface {
        module_path,
        exports,
        imports,
        interface_version: 1, // Default version
        enhancement_inheritance: HashMap::new(), // TODO: Implement enhancement inheritance
    })
}

/// Extract export information from a module's AST
fn extract_exports(program: &Program) -> Result<ExportRegistry, String> {
    let mut exports = ExportRegistry::new();

    for def in &program.defs {
        match def {
            Def::Type(typedef) => {
                if typedef.exported {
                    let type_signature = extract_type_signature(&typedef.ty.0)?;
                    exports.types.insert(typedef.name.0.clone(), type_signature);
                }
            }
            Def::Func(funcdef) => {
                if funcdef.exported {
                    let func_signature = extract_function_signature(funcdef)?;
                    exports.functions.insert(funcdef.ident.clone(), func_signature);
                }
            }
            Def::Const(constdef) => {
                if constdef.exported {
                    exports.constants.insert(constdef.name.0.clone(), constdef.ty.0.clone());
                }
            }
            Def::Open(openblock) => {
                if openblock.exported {
                    let enhancement_name = format_enhancement(&openblock.ty.0)?;
                    exports.enhancements.insert(enhancement_name);
                }
            }
            _ => {} // Skip other defs for interface collection
        }
    }

    Ok(exports)
}

/// Extract import requirements from a module's AST
fn extract_imports(program: &Program) -> Result<ImportRequirements, String> {
    let mut imports = ImportRequirements::new();

    for def in &program.defs {
        match def {
            Def::Import(import_stmt) => {
                match import_stmt {
                    crate::ast::ImportStatement::From(from_import) => {
                        let module_path = ModulePath::new(from_import.module_path.clone());
                        imports.add_from_import(module_path, from_import.items.clone());
                    }
                    crate::ast::ImportStatement::Direct(direct_import) => {
                        let module_path = ModulePath::new(direct_import.module_path.clone());
                        imports.add_direct_import(module_path, direct_import.item.clone());
                    }
                }
            }
            _ => {}
        }
    }

    Ok(imports)
}

/// Phase 2: Build dependency graph from module interfaces
fn build_dependency_graph(interfaces: &HashMap<ModulePath, ModuleInterface>) -> Result<DependencyGraph, String> {
    let mut graph = DependencyGraph::new();

    // Add all modules as nodes
    for module_path in interfaces.keys() {
        graph.add_module(module_path.clone());
    }

    // Add dependencies based on imports
    for (module_path, interface) in interfaces {
        for dependency in interface.imports.get_dependencies() {
            graph.add_dependency(module_path.clone(), dependency)?;
        }
    }

    // Check for circular dependencies
    graph.validate_no_cycles()?;

    Ok(graph)
}

/// Phase 2: Resolve all imports and merge with local symbols
fn resolve_all_imports(
    interfaces: &HashMap<ModulePath, ModuleInterface>,
    dependency_graph: &DependencyGraph,
) -> Result<HashMap<ModulePath, ResolvedRegistry>, String> {
    let mut resolved = HashMap::new();

    // Process modules in dependency order
    for level in dependency_graph.topological_levels() {
        for module_path in &level.modules {
            let interface = interfaces.get(module_path)
                .ok_or_else(|| format!("Interface not found: {}", module_path.to_string()))?;

            let registry = resolve_module_imports(interface, interfaces, &resolved)?;
            resolved.insert(module_path.clone(), registry);
        }
    }

    Ok(resolved)
}

/// Resolve imports for a single module
fn resolve_module_imports(
    interface: &ModuleInterface,
    all_interfaces: &HashMap<ModulePath, ModuleInterface>,
    _resolved_dependencies: &HashMap<ModulePath, ResolvedRegistry>,
) -> Result<ResolvedRegistry, String> {
    let mut registry = ResolvedRegistry::new();

    // Add local exports
    registry.merge_exports(&interface.exports);

    // Resolve each import requirement
    for (source_module, imported_items) in interface.imports.from_imports.iter() {
        let source_interface = all_interfaces.get(source_module)
            .ok_or_else(|| format!("Source module not found: {}", source_module.to_string()))?;

        // Validate that all imported items are actually exported
        for item in imported_items {
            if !source_interface.exports.contains_item(item) {
                return Err(format!(
                    "Module {} does not export item: {}",
                    source_module.to_string(),
                    item
                ));
            }
        }

        // Add imported symbols to the registry
        for item in imported_items {
            if let Some(exported_type) = source_interface.exports.types.get(item) {
                registry.types.insert(item.clone(), exported_type.clone());

                // Automatically import all enhancements for this type
                for enhancement in &source_interface.exports.enhancements {
                    if enhancement.ends_with(&format!("^{}", item)) || enhancement.starts_with(&format!("{}^", item)) {
                        registry.enhancements.insert(enhancement.clone());
                    }
                }
            }
            if let Some(exported_function) = source_interface.exports.functions.get(item) {
                registry.functions.insert(item.clone(), exported_function.clone());
            }
            if let Some(exported_constant) = source_interface.exports.constants.get(item) {
                registry.constants.insert(item.clone(), exported_constant.clone());
            }
            // Check if item is an enhancement
            if source_interface.exports.enhancements.contains(item) {
                registry.enhancements.insert(item.clone());
            }
        }
    }

    Ok(registry)
}

/// Phase 3: Type check a single module implementation
fn compile_module_implementation(program: &Program, registry: &ResolvedRegistry) -> Result<(), String> {
    // Use the new multi-module type checker with imported symbols
    match check_program_with_imports(program, registry) {
        Ok(()) => Ok(()),
        Err(error) => {
            Err(format!("Type error: {}", error))
        }
    }
}

/// Helper function to extract type signature from type definition
fn extract_type_signature(type_def: &Type) -> Result<Type, String> {
    // Return the type definition as-is
    // The existing type checker already handles intersection type creation
    Ok(type_def.clone())
}

/// Helper function to extract function signature
fn extract_function_signature(funcdef: &Func) -> Result<Type, String> {
    // Create function type from parameters and return type
    let param_types: Vec<Type> = funcdef.args.iter()
        .map(|param| param.ty.0.clone())
        .collect();

    let func_type = if param_types.is_empty() {
        // Nullary function: () -> ReturnType
        let unit_type = Type::Tuple(Vec::new()); // Empty tuple for unit type
        Type::Func(Box::new((unit_type, 0..0)), Box::new(funcdef.rtn.clone()))
    } else if param_types.len() == 1 {
        // Unary function: ParamType -> ReturnType
        Type::Func(Box::new((param_types[0].clone(), 0..0)), Box::new(funcdef.rtn.clone()))
    } else {
        // Multi-parameter function: (Param1, Param2, ...) -> ReturnType
        let param_tuple = Type::Tuple(param_types.into_iter().map(|t| (t, 0..0)).collect());
        Type::Func(Box::new((param_tuple, 0..0)), Box::new(funcdef.rtn.clone()))
    };

    // For now, ignore generics since Type::Quantified doesn't exist
    // TODO: Add proper generic support when quantified types are implemented
    Ok(func_type)
}

/// Helper function to format enhancement name
fn format_enhancement(type_annotation: &Type) -> Result<String, String> {
    // Extract enhancement string from intersection type
    match type_annotation {
        Type::Intersection(left, right) => {
            Ok(format!("{}^{}", type_to_string(left), type_to_string(right)))
        }
        _ => Err(format!("Invalid enhancement type: expected intersection, got {}", type_to_string(type_annotation)))
    }
}

/// Helper function to convert type to string representation
fn type_to_string(typ: &Type) -> String {
    match typ {
        Type::Ident(name) => {
            if name.type_args.is_empty() {
                name.path[0].0.clone()
            } else {
                format!("{}[{}]",
                    name.path[0].0,
                    name.type_args.iter()
                        .map(|arg| type_to_string(&arg.0))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        Type::Intersection(left, right) => {
            format!("{}^{}", type_to_string(left), type_to_string(right))
        }
        _ => format!("{:?}", typ) // Fallback for other types
    }
}

/// Check if the provided path is a directory (module collection) or single file
fn is_directory_mode(path: &Path) -> bool {
    path.is_dir() || (!path.exists() && !path.to_string_lossy().ends_with(".alg"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Def, DefType, Func, Item, Program, Type};
    use crate::diagnostics::Span;
    use std::collections::HashMap;

    #[test]
    fn test_three_phase_compilation_architecture() {
        // Create a simple test module collection
        let mut module_collection = ModuleCollection::new();

        // Create a simple main module
        let main_program = Program {
            defs: vec![
                Def::Func(Func {
                    ident_span: Span::default(),
                    ty: None,
                    ident: "main".to_string(),
                    args: vec![],
                    rtn: (Type::Ident(crate::ast::QualifiedType {
                        path: vec![("i32".to_string(), 0..3)],
                        type_args: vec![]
                    }), 0..3),
                    generics: None,
                    body: Box::new(crate::ast::AssignExpr::Expr(Box::new((
                        crate::ast::Expr::Literal(crate::ast::Literal::Nat(42)),
                        0..2
                    )))),
                    exported: false,
                })
            ]
        };

        module_collection.modules.insert(
            ModulePath::new(vec![]),
            main_program
        );

        // Test three-phase compilation
        let result = compile_module_collection(&module_collection);
        assert!(result.is_ok(), "Three-phase compilation should succeed: {:?}", result);
    }

    #[test]
    fn test_interface_collection_phase() {
        // Test Phase 1: Interface Collection
        let program = Program {
            defs: vec![
                Def::Type(DefType {
                    name: ("TestType".to_string(), 0..8),
                    generics: None,
                    ty: (Type::Ident(crate::ast::QualifiedType {
                        path: vec![("i32".to_string(), 0..3)],
                        type_args: vec![]
                    }), 0..3),
                    exported: true,
                }),
                Def::Func(Func {
                    ident_span: Span::default(),
                    ty: None,
                    ident: "testFunc".to_string(),
                    args: vec![],
                    rtn: (Type::Ident(crate::ast::QualifiedType {
                        path: vec![("i32".to_string(), 0..3)],
                        type_args: vec![]
                    }), 0..3),
                    generics: None,
                    body: Box::new(crate::ast::AssignExpr::Expr(Box::new((
                        crate::ast::Expr::Literal(crate::ast::Literal::Nat(42)),
                        0..2
                    )))),
                    exported: true,
                })
            ]
        };

        let module_path = ModulePath::new(vec!["test".to_string()]);
        let interface = collect_module_interface(module_path.clone(), &program).unwrap();

        // Verify interface collection
        assert_eq!(interface.module_path, module_path);
        assert!(interface.exports.types.contains_key("TestType"));
        assert!(interface.exports.functions.contains_key("testFunc"));
    }

    #[test]
    fn test_dependency_graph_creation() {
        // Test Phase 2: Dependency Resolution
        let mut interfaces = HashMap::new();

        // Create modules with no dependencies for simplicity
        let main_interface = ModuleInterface {
            module_path: ModulePath::new(vec![]),
            exports: ExportRegistry::new(),
            imports: ImportRequirements::new(),
            interface_version: 1,
            enhancement_inheritance: HashMap::new(),
        };

        let math_interface = ModuleInterface {
            module_path: ModulePath::new(vec!["math".to_string()]),
            exports: ExportRegistry::new(),
            imports: ImportRequirements::new(),
            interface_version: 1,
            enhancement_inheritance: HashMap::new(),
        };

        interfaces.insert(ModulePath::new(vec![]), main_interface);
        interfaces.insert(ModulePath::new(vec!["math".to_string()]), math_interface);

        let dependency_graph = build_dependency_graph(&interfaces).unwrap();

        // Verify dependency graph
        assert_eq!(dependency_graph.modules.len(), 2);
        assert!(dependency_graph.dependencies.contains_key(&ModulePath::new(vec![])));
        assert!(dependency_graph.dependencies.contains_key(&ModulePath::new(vec!["math".to_string()])));
    }

    #[test]
    fn test_export_extraction() {
        // Test export extraction from AST
        let program = Program {
            defs: vec![
                Def::Type(DefType {
                    name: ("ExportedType".to_string(), 0..12),
                    generics: None,
                    ty: (Type::Ident(crate::ast::QualifiedType {
                        path: vec![("i32".to_string(), 0..3)],
                        type_args: vec![]
                    }), 0..3),
                    exported: true,
                }),
                Def::Type(DefType {
                    name: ("PrivateType".to_string(), 0..11),
                    generics: None,
                    ty: (Type::Ident(crate::ast::QualifiedType {
                        path: vec![("i32".to_string(), 0..3)],
                        type_args: vec![]
                    }), 0..3),
                    exported: false,
                })
            ]
        };

        let exports = extract_exports(&program).unwrap();

        // Verify only exported items are included
        assert!(exports.types.contains_key("ExportedType"));
        assert!(!exports.types.contains_key("PrivateType"));
    }

    #[test]
    fn test_function_signature_extraction() {
        // Test function signature extraction
        let func = Func {
            ident_span: Span::default(),
            ty: None,
            ident: "testFunc".to_string(),
            args: vec![
                Item {
                    name_span: Span::default(),
                    name: "x".to_string(),
                    ty: (Type::Ident(crate::ast::QualifiedType {
                        path: vec![("i32".to_string(), 0..3)],
                        type_args: vec![]
                    }), 0..3),
                }
            ],
            rtn: (Type::Ident(crate::ast::QualifiedType {
                path: vec![("i32".to_string(), 0..3)],
                type_args: vec![]
            }), 0..3),
            generics: None,
            body: Box::new(crate::ast::AssignExpr::Expr(Box::new((
                crate::ast::Expr::Literal(crate::ast::Literal::Nat(42)),
                0..2
            )))),
            exported: true,
        };

        let signature = extract_function_signature(&func).unwrap();

        // Verify function signature is correct
        match signature {
            Type::Func(param_type, ret_type) => {
                // Single parameter function should have direct parameter type
                assert!(matches!(param_type.0, Type::Ident(_)));
                assert!(matches!(ret_type.0, Type::Ident(_)));
            }
            _ => panic!("Expected function type"),
        }
    }

    #[test]
    fn test_three_phase_compilation_with_exports() {
        // Test complete three-phase compilation with actual exports
        let mut module_collection = ModuleCollection::new();

        // Create a module with exports
        let lib_program = Program {
            defs: vec![
                Def::Type(DefType {
                    name: ("Number".to_string(), 0..6),
                    generics: None,
                    ty: (Type::Struct(vec![
                        Item {
                            name_span: Span::default(),
                            name: "value".to_string(),
                            ty: (Type::Ident(crate::ast::QualifiedType {
                                path: vec![("i32".to_string(), 0..3)],
                                type_args: vec![]
                            }), 0..3),
                        }
                    ]), 0..10),
                    exported: true,
                }),
                Def::Func(Func {
                    ident_span: Span::default(),
                    ty: None,
                    ident: "add".to_string(),
                    args: vec![
                        Item {
                            name_span: Span::default(),
                            name: "x".to_string(),
                            ty: (Type::Ident(crate::ast::QualifiedType {
                                path: vec![("Number".to_string(), 0..6)],
                                type_args: vec![]
                            }), 0..6),
                        }
                    ],
                    rtn: (Type::Ident(crate::ast::QualifiedType {
                        path: vec![("Number".to_string(), 0..6)],
                        type_args: vec![]
                    }), 0..6),
                    generics: None,
                    body: Box::new(crate::ast::AssignExpr::Expr(Box::new((
                        crate::ast::Expr::QualifiedIdent(crate::ast::QualifiedType {
                            path: vec![("x".to_string(), 0..1)],
                            type_args: vec![]
                        }),
                        0..1
                    )))),
                    exported: true,
                })
            ]
        };

        module_collection.modules.insert(
            ModulePath::new(vec!["lib".to_string()]),
            lib_program
        );

        // Test three-phase compilation
        let result = compile_module_collection(&module_collection);
        assert!(result.is_ok(), "Three-phase compilation with exports should succeed: {:?}", result);
    }
}

const USAGE: &str = "\
usage: alg-lang [options] <file.alg | directory>

options:
  --parse-only            stop after parsing
  --error-format=short    print errors as path:line:column: error: message
  --trace                 print the syntax tree and the type checker's steps";

struct Options {
    path: String,
    parse_only: bool,
    error_format: ErrorFormat,
}

fn parse_arguments(args: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut path = None;
    let mut parse_only = false;
    let mut error_format = ErrorFormat::Pretty;
    for arg in args {
        match arg.as_str() {
            "--parse-only" => parse_only = true,
            "--error-format=short" => error_format = ErrorFormat::Short,
            "--trace" => diagnostics::set_trace(true),
            _ if arg.starts_with('-') => return Err(format!("unknown option `{}`", arg)),
            _ if path.is_some() => return Err("expected only one path".to_string()),
            _ => path = Some(arg),
        }
    }
    Ok(Options {
        path: path.ok_or("expected a file or a directory")?,
        parse_only,
        error_format,
    })
}

/// Errors with a location are printed here. Any other error is returned.
fn run(options: &Options) -> Result<bool, String> {
    let path = Path::new(&options.path);
    if is_directory_mode(path) {
        let discovered = ModuleDiscovery::new(path).discover_modules()?;
        if discovered.is_empty() {
            return Err(format!("no .alg files in {}", options.path));
        }
        let collection = match ModuleCollection::from_discovered_modules(discovered) {
            Ok(collection) => collection,
            Err(mut modules) => {
                modules.sort_by(|a, b| a.file_path.cmp(&b.file_path));
                for module in &modules {
                    for error in &module.errors {
                        let path = module.file_path.to_string_lossy();
                        report(error, &path, &module.source_code, options.error_format);
                    }
                }
                return Ok(false);
            }
        };
        if !options.parse_only {
            compile_module_collection(&collection)?;
        }
        return Ok(true);
    }

    let source =
        fs::read_to_string(path).map_err(|e| format!("cannot read {}: {}", options.path, e))?;
    let program = match parse_program(&source) {
        Ok(program) => program,
        Err(errors) => {
            for error in &errors {
                report(error, &options.path, &source, options.error_format);
            }
            return Ok(false);
        }
    };
    trace!("{:#?}", program);
    if !options.parse_only {
        check_program(&program)?;
    }
    Ok(true)
}

fn main() -> ExitCode {
    let options = match parse_arguments(env::args().skip(1)) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("error: {}\n\n{}", error, USAGE);
            return ExitCode::from(2);
        }
    };
    // The type checker still signals type errors by panicking, and tries alternatives by
    // catching those panics. The messages that matter are returned as errors.
    if !diagnostics::trace_enabled() {
        std::panic::set_hook(Box::new(|_| {}));
    }
    match std::panic::catch_unwind(|| run(&options)) {
        Ok(Ok(true)) => ExitCode::SUCCESS,
        Ok(Ok(false)) => ExitCode::FAILURE,
        Ok(Err(error)) => {
            eprintln!("error: {}", error);
            ExitCode::FAILURE
        }
        Err(_) => {
            eprintln!("error: the compiler crashed, run it again with --trace for details");
            ExitCode::from(101)
        }
    }
}
