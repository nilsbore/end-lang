//! What debuggers have to know about a program: which line each instruction is from, where variables are, and what their types look like.
//!
//! It is metadata of LLVM, which `clang` turns into DWARF. There is none for optimized programs, unless somebody asks for it.
//!
//! - Types are structures as C has them, since all debuggers know those. What is special about a `String` or `Vec` is in `debugger.py`, which shows values
//!   as they look in End. It finds these by their form: only what the compiler makes here has pointers and unions
//! - A `let` starts a block of its own, until the one around it ends. So a second variable with the same name hides the first
//! - A variable loses its value when that moves or is released, which can be long before the end of its block. To look at it would be to look at memory that
//!   has something else in it. So if something in it counts its owners, there is a second variable with its address, which is null while there is no value.
//!   `mir::check::values` says when that is. Optimized programs do not have these, as LLVM could not put variables into registers any more
//! - What a module is compiled to cannot depend on other modules (`changes.rs`). So types do not say where they are written

use super::build::Built;
use super::emit::{const_symbol, Definition, Instance, ModuleWriter, BOX_HEADER, CLOSURE_CODE, CONSTANTS, VEC_ELEMENTS};
use crate::checker::infer::Infer;
use crate::checker::types::*;
use crate::diagnostics::Span;
use crate::ir::EVERYWHERE;
use crate::mir::{self, Field, LocalId, Op, Shape, Type};
use std::collections::HashMap;
use std::fmt::Write;

/// What a program has for debuggers.
pub struct Info {
    /// Where each module is on this computer, starting with the prelude.
    pub paths: Vec<String>,
    pub is_optimized: bool,
}

type Node = usize;

/// The metadata of a module.
#[derive(Default)]
pub struct Nodes {
    text: Vec<String>,
    files: HashMap<usize, Node>,
    types: HashMap<mir::TypeId, Node>,
    /// Those that are the same wherever they are needed.
    shared: HashMap<String, Node>,
}

/// The module itself, which is the first one.
const UNIT: Node = 0;

impl Nodes {
    fn add(&mut self, text: String) -> Node {
        self.text.push(text);
        self.text.len() - 1
    }

    /// One that can be the same as an earlier one.
    fn share(&mut self, text: String) -> Node {
        if let Some(known) = self.shared.get(&text) {
            return *known;
        }
        let node = self.add(text.clone());
        self.shared.insert(text, node);
        node
    }

    fn list(&mut self, nodes: impl IntoIterator<Item = Node>) -> Node {
        let nodes: Vec<String> = nodes.into_iter().map(|node| format!("!{}", node)).collect();
        self.share(format!("!{{{}}}", nodes.join(", ")))
    }

    fn pointer(&mut self, to: Node) -> Node {
        self.share(format!("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: !{}, size: 64)", to))
    }

    fn basic(&mut self, name: &str, bytes: u64, encoding: &str) -> Node {
        self.share(format!("!DIBasicType(name: {}, size: {}, encoding: DW_ATE_{})", text(name), bytes * 8, encoding))
    }

    fn member(&mut self, name: &str, offset: u64, size: u64, ty: Node) -> Node {
        self.share(format!("!DIDerivedType(tag: DW_TAG_member, name: {}, baseType: !{}, size: {}, offset: {})", text(name), ty, size * 8, offset * 8))
    }

    /// `tag` is `structure` or `union`.
    fn whole(&mut self, tag: &str, name: &str, size: u64, members: Vec<Node>) -> String {
        let members = self.list(members);
        format!("distinct !DICompositeType(tag: DW_TAG_{}_type, name: {}, size: {}, elements: !{})", tag, text(name), size * 8, members)
    }

    pub fn write(self) -> String {
        if self.text.is_empty() {
            return String::new();
        }
        let mut all = format!(
            "\n!llvm.dbg.cu = !{{!{}}}\n!llvm.module.flags = !{{!{}, !{}}}\n",
            UNIT,
            self.text.len(),
            self.text.len() + 1
        );
        let flags = ["!{i32 7, !\"Dwarf Version\", i32 4}".to_string(), "!{i32 2, !\"Debug Info Version\", i32 3}".to_string()];
        for (node, text) in self.text.into_iter().chain(flags).enumerate() {
            let _ = writeln!(all, "!{} = {}", node, text);
        }
        all
    }
}

fn text(text: &str) -> String {
    format!("\"{}\"", super::emit::escape(text.as_bytes()))
}

/// `(i32, String | Missing)` for `(i32,<String,.Missing>)`. The main module has no name.
fn shown_type(name: &str) -> String {
    let mut shown = String::new();
    let mut is_union = Vec::new();
    let mut before = ' ';
    let mut characters = name.chars().peekable();
    while let Some(c) = characters.next() {
        match c {
            '.' if !before.is_alphanumeric() && before != '_' => {}
            '-' if characters.peek() == Some(&'>') => {
                characters.next();
                shown += " -> ";
            }
            '<' => is_union.push(true),
            '>' => drop(is_union.pop()),
            '(' | '[' => {
                is_union.push(false);
                shown.push(c);
            }
            ')' | ']' => {
                is_union.pop();
                shown.push(c);
            }
            ',' => shown += if is_union.last() == Some(&true) { " | " } else { ", " },
            _ => shown.push(c),
        }
        before = c;
    }
    shown
}

/// A name for `break`, such as `Vec.map`, `Box.show` or `fn in area`.
fn function_name(env: &Env, id: FuncId) -> String {
    let def = env.func(id);
    let owner = match &def.owner {
        Owner::Module => return def.name.trim_matches('"').to_string(),
        Owner::Type(ty) => ty,
        Owner::Impl(id) => &env.impl_(*id).target,
    };
    let owner = env.show(owner);
    // Whatever its type arguments are.
    let name = owner.split('[').next().filter(|name| !name.is_empty() && !owner.starts_with('(')).unwrap_or(&owner);
    format!("{}.{}", name, def.name)
}

/// What is known about a function while it is written.
pub struct Function {
    pub subprogram: Node,
    home: usize,
    /// Where it is defined, for what has no other place.
    start: Node,
    /// The places where variables have their names, from the outer to the inner ones.
    scopes: Vec<Scope>,
    /// The scope of each variable that somebody can see.
    of_variables: HashMap<LocalId, usize>,
    /// Which round of each part of the text is running. Nothing is the first.
    rounds: HashMap<(usize, usize), usize>,
    /// The line that the next instructions are from.
    pub location: Option<Node>,
    /// The same at the end of each block that is done.
    ends: HashMap<mir::BlockId, (Option<Node>, HashMap<(usize, usize), usize>)>,
}

/// A part of the text. A `const for` over a tuple has the same text once for each round, and each of them has its own variables.
struct Scope {
    span: Span,
    round: usize,
    node: Node,
    /// The one around it. Only the function itself has none.
    outer: Option<usize>,
}

/// How a debugger finds a variable.
pub struct Variable {
    pub local: LocalId,
    node: Node,
    location: Node,
    offset: u64,
}

impl Variable {
    /// What LLVM has to be told. `address` is where the variable is, or where its address is.
    pub fn declare(&self, address: &str, is_indirect: bool) -> String {
        let mut steps: Vec<String> = Vec::new();
        if is_indirect {
            steps.push("DW_OP_deref".to_string());
        }
        if self.offset > 0 {
            steps.push(format!("DW_OP_plus_uconst, {}", self.offset));
        }
        format!("call void @llvm.dbg.declare(metadata ptr {}, metadata !{}, metadata !DIExpression({})), !dbg !{}", address, self.node, steps.join(", "), self.location)
    }
}

impl ModuleWriter<'_> {
    fn info(&self) -> &Info {
        self.program.debug.as_ref().expect("somebody has asked before")
    }

    fn debug_file(&mut self, module: usize) -> Node {
        if self.nodes.text.is_empty() {
            self.nodes.add(String::new());
            let own = if self.module == CONSTANTS { PRELUDE } else { self.module };
            let file = self.debug_file(own);
            // `gdb` only believes what is said about the start of a function if the name starts like this.
            self.nodes.text[UNIT] = format!(
                "distinct !DICompileUnit(language: DW_LANG_C99, file: !{}, producer: \"clang LLVM (endc {})\", isOptimized: {}, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false)",
                file,
                env!("CARGO_PKG_VERSION"),
                self.info().is_optimized
            );
        }
        if let Some(known) = self.nodes.files.get(&module) {
            return *known;
        }
        let node = format!("!DIFile(filename: {}, directory: \"\")", text(&self.info().paths[module]));
        let node = self.nodes.add(node);
        self.nodes.files.insert(module, node);
        node
    }

    fn debug_location(&mut self, home: usize, at: usize, scope: Node) -> Node {
        let (line, column) = self.program.files[home].line(at);
        // LLVM has no room for more.
        let column = if column > u16::MAX as usize { 0 } else { column };
        self.nodes.share(format!("!DILocation(line: {}, column: {}, scope: !{})", line, column, scope))
    }

    /// The type of a variable, as the debugger sees it.
    fn debug_type(&mut self, id: mir::TypeId) -> Node {
        if let Some(known) = self.nodes.types.get(&id) {
            return *known;
        }
        let ty = self.interned.types.get(id).clone();
        let name = shown_type(&ty.name);
        // Types can contain themselves, so it has to be there already.
        let node = match ty.shape {
            Shape::Plain(llvm) => self.basic_type(&ty, llvm, &name),
            _ => self.nodes.add(String::new()),
        };
        self.nodes.types.insert(id, node);
        let count = self.nodes.basic("u64", 8, "unsigned");
        // What every pointer leads to. The name says what it is.
        let owners = self.nodes.member("owners", 0, 8, count);
        let (kind, size, more) = match &ty.shape {
            Shape::Plain(_) => return node,
            Shape::Record(fields) => {
                let members = self.members(fields);
                self.nodes.text[node] = self.nodes.whole("structure", &name, ty.size, members);
                return node;
            }
            Shape::Enum(cases) => {
                let bits = if let Some(bits) = ty.tag.strip_prefix('i') { bits.parse::<u64>().expect("it is a number") } else { 8 };
                let base = self.nodes.basic(&format!("i{}", bits), bits / 8, "signed");
                let names: Vec<Node> = cases.iter().map(|case| self.nodes.share(format!("!DIEnumerator(name: {}, value: {})", text(&shown_type(&case.name)), case.number))).collect();
                let names = self.nodes.list(names);
                let tag = format!("!DICompositeType(tag: DW_TAG_enumeration_type, name: {}, baseType: !{}, size: {}, elements: !{})", text(&format!("case of {}", name)), base, bits, names);
                let tag = self.nodes.share(tag);
                let mut members = vec![self.nodes.member("case", 0, bits / 8, tag)];
                for case in cases.iter().filter(|case| !case.values.is_empty()) {
                    let values = self.members(&case.values);
                    let case_name = shown_type(&case.name);
                    let whole = self.nodes.whole("structure", &format!("{} of {}", case_name, name), ty.size, values);
                    let whole = self.nodes.add(whole);
                    members.push(self.nodes.member(&case_name, 0, ty.size, whole));
                }
                self.nodes.text[node] = self.nodes.whole("union", &name, ty.size, members);
                return node;
            }
            Shape::Array(element, count) => {
                let element = self.debug_type(*element);
                let range = self.nodes.share(format!("!DISubrange(count: {})", count));
                let range = self.nodes.list([range]);
                let array = format!("!DICompositeType(tag: DW_TAG_array_type, baseType: !{}, size: {}, elements: !{})", element, ty.size * 8, range);
                self.nodes.text[node] = array;
                return node;
            }
            Shape::Text => {
                let byte = self.nodes.basic("char", 1, "unsigned_char");
                let bytes = self.nodes.pointer(byte);
                ("text", 24, vec![self.nodes.member("length", 8, 8, count), self.nodes.member("bytes", 16, 8, bytes)])
            }
            Shape::Vec(element) => {
                let element = self.debug_type(*element);
                // Only the program knows how many.
                let range = self.nodes.share("!DISubrange(count: -1)".to_string());
                let range = self.nodes.list([range]);
                let elements = self.nodes.share(format!("!DICompositeType(tag: DW_TAG_array_type, baseType: !{}, elements: !{})", element, range));
                let more = [("length", 8, 8, count), ("capacity", 16, 8, count), ("elements", VEC_ELEMENTS, 0, elements)];
                ("list", VEC_ELEMENTS, more.map(|(name, offset, size, ty)| self.nodes.member(name, offset, size, ty)).to_vec())
            }
            Shape::Box(contents) => {
                let size = self.interned.types.get(*contents).size;
                let contents = self.debug_type(*contents);
                ("box", BOX_HEADER + size, vec![self.nodes.member("value", BOX_HEADER, size, contents)])
            }
            Shape::Func(_) => {
                let code = self.nodes.share("!DISubroutineType(types: !{null})".to_string());
                let code = self.nodes.pointer(code);
                ("function", CLOSURE_CODE + 8, vec![self.nodes.member("code", CLOSURE_CODE, 8, code)])
            }
            Shape::Handle => ("handle", 8, Vec::new()),
        };
        let members = std::iter::once(owners).chain(more).collect();
        let inside = self.nodes.whole("structure", &format!("{} of {}", kind, name), size, members);
        let inside = self.nodes.add(inside);
        let inside = self.nodes.pointer(inside);
        let member = self.nodes.member("inside", 0, 8, inside);
        self.nodes.text[node] = self.nodes.whole("structure", &name, 8, vec![member]);
        node
    }

    fn members(&mut self, fields: &[Field]) -> Vec<Node> {
        let member = |field: &Field| {
            let ty = self.debug_type(field.ty);
            // The values of a tuple, which debuggers would take for numbers.
            let name = if field.name.starts_with(|c: char| c.is_ascii_digit()) { format!("_{}", field.name) } else { field.name.clone() };
            self.nodes.member(&name, field.offset, self.interned.types.get(field.ty).size, ty)
        };
        fields.iter().map(member).collect()
    }

    fn basic_type(&mut self, ty: &Type, llvm: &str, name: &str) -> Node {
        // It can have a name.
        let prim = match ty.ty {
            Ty::Prim(prim) => Some(prim),
            _ => Infer::new(self.program.env, &[]).facts(&ty.ty).base.and_then(|base| if let Ty::Prim(prim) = base { Some(prim) } else { None }),
        };
        let encoding = match prim {
            Some(Prim::Bool) => "boolean",
            Some(Prim::Char) => "UTF",
            Some(Prim::Float(_)) => "float",
            Some(Prim::Int(_, false)) => "unsigned",
            _ if llvm == "double" || llvm == "float" => "float",
            _ => "signed",
        };
        self.nodes.basic(name, ty.size, encoding)
    }

    /// Nothing for functions that nobody has written, such as those that release something. Debuggers step over them.
    pub fn debug_function(&mut self, instance: &Instance, built: &Built) -> Option<(Function, Vec<Variable>)> {
        self.program.debug.as_ref()?;
        let env = self.program.env;
        let of_definition = |definition: Definition| match definition {
            Definition::Func(id) => (function_name(env, id), env.func(env.written(id)).span.start),
            Definition::Const(id) => (shown_type(&const_symbol(env, id).replacen(':', ".", 1)), env.const_(id).span.start),
        };
        let home = Definition::Func;
        let (definition, is_inside) = match instance {
            // It only makes the state, and `next` has the body.
            Instance::Func(id, _) if self.program.func(*id).generator.is_some() => return None,
            Instance::Func(id, _) | Instance::Next(id, _) => (home(*id), false),
            Instance::Const(id) => (Definition::Const(*id), false),
            Instance::Closure(id, _) => (id.definition, true),
            Instance::Direct(own) => (match own.home { Home::Func(id) => home(id), Home::Const(id) => Definition::Const(id) }, true),
            _ => return None,
        };
        let function = &built.function;
        let (name, mut start) = of_definition(definition);
        let starts = function.blocks.iter().flat_map(|block| &block.statements).map(|statement| &statement.span);
        let first = starts.filter(|span| span.end > 0).map(|span| span.start).min();
        if is_inside || matches!(definition, Definition::Const(_)) {
            start = first.unwrap_or(start);
        }
        let name = if is_inside { format!("fn in {}", name) } else { name };
        let home = self.home(instance);
        let file = self.debug_file(home);

        // What is given in the memory is not where debuggers look for it.
        let result = self.interned.types.get(function.signature.result).clone();
        let result = match result.scalar() {
            Some(_) if !function.signature.gives_mut => format!("!{}", self.debug_type(function.signature.result)),
            _ => "null".to_string(),
        };
        let types = self.nodes.share(format!("!{{{}}}", result));
        let ty = self.nodes.share(format!("!DISubroutineType(types: !{})", types));
        let (line, _) = self.program.files[home].line(start);
        let empty = self.nodes.list([]);
        let optimized = if self.info().is_optimized { " | DISPFlagOptimized" } else { "" };
        let subprogram = self.nodes.add(format!(
            "distinct !DISubprogram(name: {}, scope: !{file}, file: !{file}, line: {line}, type: !{ty}, scopeLine: {line}, spFlags: DISPFlagDefinition{optimized}, unit: !{UNIT}, retainedNodes: !{empty})",
            text(&name),
        ));
        let start = self.debug_location(home, start, subprogram);
        let mut found = Function { subprogram, home, start, scopes: Vec::new(), of_variables: HashMap::new(), rounds: HashMap::new(), location: None, ends: HashMap::new() };
        found.scopes.push(Scope { span: EVERYWHERE, round: 0, node: subprogram, outer: None });

        // What never gets a value has nothing to show, such as a variable that only the compiler knows.
        let mut has_value: Vec<bool> = (0..function.locals.len()).map(|id| function.is_given(id)).collect();
        for statement in function.blocks.iter().flat_map(|block| &block.statements) {
            if let Op::Assign(id, _) = statement.op {
                has_value[id] = true;
            }
        }
        // Each name that is there several times in the same part of the text has one variable for each round.
        let mut times: HashMap<(usize, usize, &str), usize> = HashMap::new();
        let mut shown: Vec<(LocalId, &Span, usize)> = Vec::new();
        for (id, span) in built.scopes.iter().enumerate().filter_map(|(id, scope)| Some((id, scope.as_ref()?))) {
            let round = times.entry((span.start, span.end, &built.names[id])).or_default();
            shown.push((id, span, *round));
            *round += 1;
        }
        let mut rounds: HashMap<(usize, usize), usize> = HashMap::new();
        for ((start, end, _), count) in times {
            let most = rounds.entry((start, end)).or_default();
            *most = count.max(*most);
        }
        shown.retain(|(id, ..)| has_value[*id] && !built.names[*id].is_empty());
        // Outer ones first.
        let mut parts: Vec<(LocalId, &Span, usize)> = shown.iter().filter(|(_, span, _)| **span != EVERYWHERE).copied().collect();
        parts.sort_by_key(|(id, span, round)| (std::cmp::Reverse(span.end), span.start, *round, *id));
        for (id, span, round) in parts {
            let known = found.scopes.iter().position(|scope| scope.span == *span && scope.round == round);
            let scope = known.unwrap_or_else(|| {
                // Of 6 inner rounds, the first 3 are in the first of 2 outer ones.
                let of = |span: &Span| rounds.get(&(span.start, span.end)).copied().unwrap_or(1);
                let is_around = |scope: &Scope| scope.span != *span && scope.span.start <= span.start && span.end <= scope.span.end && scope.round == round * of(&scope.span) / of(span);
                let outer = (0..found.scopes.len()).filter(|index| is_around(&found.scopes[*index])).min_by_key(|index| found.scopes[*index].size()).unwrap_or(0);
                let node = self.debug_block(home, span.start, found.scopes[outer].node, file);
                found.scopes.push(Scope { span: span.clone(), round, node, outer: Some(outer) });
                found.scopes.len() - 1
            });
            found.of_variables.insert(id, scope);
        }

        let mut variables = Vec::new();
        for (id, span, _) in shown {
            let scope = found.scopes[found.of_variables.get(&id).copied().unwrap_or(0)].node;
            let ty = self.debug_type(function.locals[id].ty);
            let at = if *span == EVERYWHERE { None } else { Some(span.start) };
            let arg = if at.is_none() && !function.captures.contains(&id) && id < function.params() { id + 1 } else { 0 };
            variables.push(self.debug_variable(home, id, &built.names[id], scope, at, arg, ty, 0, start));
        }
        for stored in &built.stored {
            // These are always there, and only their `Option` knows if they have a value.
            let state = self.interned.types.get(function.locals[0].ty).clone();
            let Shape::Record(fields) = &state.shape else { unreachable!("{} is no state", state.name) };
            let Field { offset, ty, .. } = fields[stored.at];
            let node = match &self.interned.types.get(ty).clone().shape {
                Shape::Enum(cases) if stored.is_option => {
                    let inside = self.debug_type(ty);
                    let name = shown_type(&self.interned.types.get(cases[1].values[0].ty).name);
                    let size = self.interned.types.get(ty).size;
                    // The form of this says that it is only an `Option` while the generator waits.
                    let member = self.nodes.member("stored", 0, size, inside);
                    let whole = self.nodes.whole("union", &name, size, vec![member]);
                    self.nodes.add(whole)
                }
                _ => self.debug_type(ty),
            };
            let (scope, at) = match stored.scope == EVERYWHERE {
                true => (subprogram, None),
                false => (self.scope_of_stored(&mut found, &stored.scope, file), Some(stored.scope.start)),
            };
            variables.push(self.debug_variable(home, 0, &stored.name, scope, at, 0, node, offset, start));
        }
        Some((found, variables))
    }

    fn scope_of_stored(&mut self, function: &mut Function, span: &Span, file: Node) -> Node {
        if let Some(known) = function.scopes.iter().find(|scope| scope.span == *span) {
            return known.node;
        }
        let is_around = |scope: &Scope| scope.span.start <= span.start && span.end <= scope.span.end;
        let outer = (0..function.scopes.len()).filter(|index| is_around(&function.scopes[*index])).min_by_key(|index| (function.scopes[*index].size(), *index)).unwrap_or(0);
        let node = self.debug_block(function.home, span.start, function.scopes[outer].node, file);
        function.scopes.push(Scope { span: span.clone(), round: 0, node, outer: Some(outer) });
        node
    }

    fn debug_block(&mut self, home: usize, at: usize, outer: Node, file: Node) -> Node {
        let (line, column) = self.program.files[home].line(at);
        self.nodes.add(format!("distinct !DILexicalBlock(scope: !{}, file: !{}, line: {}, column: {})", outer, file, line, column.min(u16::MAX as usize)))
    }

    #[allow(clippy::too_many_arguments)]
    fn debug_variable(&mut self, home: usize, local: LocalId, name: &str, scope: Node, at: Option<usize>, arg: usize, ty: Node, offset: u64, start: Node) -> Variable {
        let file = self.debug_file(home);
        let location = at.map_or(start, |at| self.debug_location(home, at, scope));
        let line = at.map_or(String::new(), |at| format!(", line: {}", self.program.files[home].line(at).0));
        let arg = if arg > 0 { format!(", arg: {}", arg) } else { String::new() };
        let node = self.nodes.add(format!("!DILocalVariable(name: {}{}, scope: !{}, file: !{}{}, type: !{})", text(name), arg, scope, file, line, ty));
        self.declarations.insert("declare void @llvm.dbg.declare(metadata, metadata, metadata)".to_string());
        Variable { local, node, location, offset }
    }

    /// The instructions that come next are from this place. Without one, they belong to what came before.
    pub fn debug_at(&mut self, function: &mut Function, op: Option<&Op>, span: &Span) {
        if let Some(op) = op {
            mir::optimize::uses(op, &mut |id| function.is_in_round_of(id));
        }
        if span.end > 0 {
            let node = function.scopes[function.scope_at(span.start)].node;
            function.location = Some(self.debug_location(function.home, span.start, node));
        } else if let (None, Some(Op::Assign(_, mir::Value::Call(..)))) = (function.location, op) {
            // LLVM wants to know it for every call.
            function.location = Some(function.start);
        }
        if let Some(Op::Assign(id, _)) = op {
            function.is_in_round_of(*id);
        }
    }
}

impl Scope {
    fn key(&self) -> (usize, usize) {
        (self.span.start, self.span.end)
    }

    fn size(&self) -> usize {
        self.span.end - self.span.start
    }
}

impl Function {
    /// A scope, and those around it.
    fn outwards(&self, scope: usize) -> impl Iterator<Item = usize> + '_ {
        std::iter::successors(Some(scope), |scope| self.scopes[*scope].outer)
    }

    /// Whoever uses a variable is in the same round. Nothing else says in which one a statement is.
    fn is_in_round_of(&mut self, variable: LocalId) {
        // Most functions have no other rounds.
        let Some(own) = self.of_variables.get(&variable).copied().filter(|_| self.scopes.iter().any(|scope| scope.round > 0)) else { return };
        let inner = (0..self.scopes.len()).rev().filter(|scope| self.outwards(*scope).any(|outer| outer == own));
        let all: Vec<usize> = inner.chain(self.outwards(own)).collect();
        for scope in all {
            self.rounds.insert(self.scopes[scope].key(), self.scopes[scope].round);
        }
    }

    /// The smallest scope around a place, in the rounds that are running.
    fn scope_at(&self, at: usize) -> usize {
        let is_running = |scope: usize| {
            let scope = &self.scopes[scope];
            self.rounds.get(&scope.key()).copied().unwrap_or(0) == scope.round
        };
        let is_around = |index: &usize| {
            let Scope { span, .. } = &self.scopes[*index];
            span.start <= at && at < span.end && self.outwards(*index).all(is_running)
        };
        (0..self.scopes.len()).filter(is_around).min_by_key(|index| self.scopes[*index].size()).unwrap_or(0)
    }

    /// Nothing says which line the first instructions of a block are from, so they go on with that of one before it.
    pub fn enter(&mut self, before: &[mir::BlockId]) {
        let known = before.iter().find_map(|block| self.ends.get(block)).cloned();
        (self.location, self.rounds) = known.unwrap_or((if before.is_empty() { None } else { Some(self.start) }, HashMap::new()));
    }

    pub fn leave(&mut self, block: mir::BlockId) {
        self.ends.insert(block, (self.location, self.rounds.clone()));
    }

    /// Every instruction in a text says where it is from.
    pub fn mark(&self, code: &str) -> String {
        let Some(location) = self.location else { return code.to_string() };
        let mark = |line: &str| if line.starts_with("  ") { format!("{}, !dbg !{}\n", line, location) } else { format!("{}\n", line) };
        code.lines().map(mark).collect()
    }
}

/// Where the value of a variable is while the function runs.
#[derive(Clone, Copy, PartialEq)]
pub enum Held {
    /// In a place on the stack.
    Here,
    /// This place has its address.
    Behind,
    /// Only a register has the address, which can have something else in it soon.
    Register,
}

#[cfg(test)]
mod tests {
    use super::shown_type;

    #[test]
    fn types_look_like_in_the_program() {
        assert_eq!(shown_type("Vec[.Tree]"), "Vec[Tree]");
        assert_eq!(shown_type("Result[i32,<String,.Missing>]"), "Result[i32, String | Missing]");
        assert_eq!(shown_type("Map[shop.Item,(i32,bool)]"), "Map[shop.Item, (i32, bool)]");
        assert_eq!(shown_type("(i32,.Box)->bool"), "(i32, Box) -> bool");
    }
}
