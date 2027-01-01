//! Programs from the tests of the previous type checker.
//!
//! That checker accepted some of them only because it missed mistakes. Those are now expected
//! to fail, or were corrected. Generic code now also says where it moves values.

use super::tests::{accepts, rejects};

#[test]
fn automatic_intersection_context_resolution() {
    accepts(
        r#"
def type Config = {
    host: String,
    port: i32,
    timeout: i32,
}

def getHost(cfg: Config) -> String = cfg.host
def getPort(cfg: Config) -> i32 = cfg.port
def getTimeout(cfg: Config) -> i32 = cfg.timeout

def serverConfig: Config = {
    host = "localhost",
    port = 8080,
    timeout = 30,
}

def hostName: String = getHost(serverConfig)
def portNumber: i32 = getPort(serverConfig)
def timeoutValue: i32 = getTimeout(serverConfig)
"#,
    );
}

#[test]
fn automatic_nominal_intersection_creation() {
    accepts(
        r#"
def type Student = {
    name: String,
    grade: i32,
}

def type Teacher = {
    name: String,
    subject: String,
}

def processStudent(s: Student) -> String = s.name
def processTeacher(t: Teacher) -> String = t.name
"#,
    );
}

#[test]
fn basic_constant() {
    accepts(
        r#"
def answer: i32 = 42
"#,
    );
}

#[test]
fn basic_trait_bound() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T
}

def type Number = {value: i32}

open Add & Number
def add(a: Number, b: Number) -> Number =
    Number(value = a.value + b.value)
close Add & Number

def sum(x: T, y: T) -> T for T: Add = x.add(y)

def test() -> Number =
    let n1 = Number(value = 5)
    let n2 = Number(value = 3)
    sum(n1, n2)
"#,
    );
}

#[test]
fn binary_operations() {
    accepts(
        r#"
def result: i32 = 2 + 3
"#,
    );
}

#[test]
fn block_return_type_isolation() {
    accepts(
        r#"
def testBlockTypes() -> i32 =
    let result = 
        let local_var = 42
        local_var * 2  # Block returns i32
    result  # Should be i32 from the block

def testNestedBlockTypes() -> bool =
    let outer_flag = true
    let inner_result = 
        if outer_flag:
            let temp = 100
            temp > 50  # Returns bool
        else:
            false      # Returns bool
    inner_result  # Should be bool
"#,
    );
}

#[test]
fn chained_constrained_calls() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T
}

def type Number = {value: i32}

open Add & Number
def add(a: Number, b: Number) -> Number =
    Number(value = a.value + b.value)
close Add & Number

def increment(x: T) -> T for T: Add = x.add(x)

def quadruple(x: T) -> T for T: Add =
    let doubled = increment(x)
    increment(doubled)

def test() -> Number =
    let n = Number(value = 5)
    quadruple(n)
"#,
    );
}

#[test]
fn comparison_operations() {
    accepts(
        r#"
def isEqual: bool = 5 == 3
def isGreater: bool = 10 > 5
def isLessEq: bool = 2 <= 7
"#,
    );
}

#[test]
fn complete_expr_coverage() {
    accepts(
        r#"
def testAllExprs() -> i32 =
    let tuple = (1, 2, 3)          # Expr::Tuple
    let obj = {x = 5, y = 10}      # Expr::Object  
    let sum = obj.x + obj.y        # Expr::Member + Expr::Binary
    let result = add(sum, 42)      # Expr::Call
    result                         # Expr::QualifiedIdent

def add(a: i32, b: i32) -> i32 = a + b  # Function for testing calls
"#,
    );
}

#[test]
fn complete_module_registry() {
    accepts(
        r#"
def type Person = { name: String, age: i32 }

def greet(p: Person) -> String = p.name

def trait Display for T: type = {
    show: (T) -> String,
}

open Display & Person
def show(p: Person) -> String = p.name
close Display & Person
"#,
    );
}

#[test]
fn complete_module_registry_1() {
    accepts(
        r#"
def type Counter = { value: i32 }
def trait Add for T: type = { add: (T, T) -> T }
open Add & Counter
def add(a: Counter, b: Counter) -> Counter = a
close Add & Counter
"#,
    );
}

#[test]
fn complex_field_intersection() {
    accepts(
        r#"
def type ComplexType = {
    name: String,
    count: i32,
    active: bool,
}

def instance: ComplexType = {
    name = "test",
    count = 42,
    active = true,
}
"#,
    );
}

#[test]
fn comprehensive_enhanced_type_resolution() {
    accepts(
        r#"
# Complex forward references between types, functions, and constants
def processData(data: DataProcessor) -> ProcessedResult = makeResult()

def transform(result: ProcessedResult) -> String = result.output

def makeResult() -> ProcessedResult = { output = "processed" }

def type DataProcessor = { 
    input: String,
    config: Config,
}

def type Config = { debug: bool }

def type ProcessedResult = { output: String }

def trait Processor for T: type = {
    process: (T) -> ProcessedResult,
}
"#,
    );
}

#[test]
fn comprehensive_method_transformation() {
    accepts(
        r#"
def trait Greet for T: type = {
    greet: (T, String) -> String,
}

def type Person = { name: String, age: i32 }

open Greet & Person
def greet(self: Person, greeting: String) -> String = greeting
close Greet & Person

def test_method_with_args() -> String =
    let p: Person = { name = "Alice", age = 30 }
    p.greet("Hello World")
"#,
    );
}

#[test]
fn constraint_inheritance_through_intersection() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T
}

def trait Multiply for T: type = {
    multiply: (T, T) -> T
}

def type Number = {value: i32}

open Add & Number
def add(a: Number, b: Number) -> Number =
    Number(value = a.value + b.value)
close Add & Number

open Multiply & Number
def multiply(a: Number, b: Number) -> Number =
    Number(value = a.value * b.value)
close Multiply & Number

def addTwice(x: T, y: T) -> T for T: Add =
    let temp = x.add(y)
    temp.add(y)

def multiplyAndAdd(x: T, y: T) -> T for T: Add & Multiply =
    let prod = x.multiply(y)
    addTwice(prod, x)

def test() -> Number =
    let n1 = Number(value = 5)
    let n2 = Number(value = 3)
    multiplyAndAdd(n1, n2)
"#,
    );
}

#[test]
fn constraint_with_enhanced_types() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T
}

def type Counter = {value: i32}

open Add & Counter
def add(a: Counter, b: Counter) -> Counter =
    Counter(value = a.value + b.value)
close Add & Counter

def double(x: T) -> T for T: Add = x.add(x)

def test() -> Counter =
    let c = Counter(value = 5)
    double(c)
"#,
    );
}

#[test]
fn control_flow_if_expression() {
    accepts(
        r#"
def testIf(flag: bool) -> i32 =
    if flag:
        42
    else:
        0
"#,
    );
}

#[test]
fn control_flow_let_bindings() {
    accepts(
        r#"
def testLet() -> i32 =
    let x: i32 = 10
    let y = x + 5
    y
"#,
    );
}

#[test]
fn control_flow_match_expression() {
    accepts(
        r#"
def type Option for T: type = 
    | None
    | Some(T)

def testMatch(opt: Option[i32]) -> bool =
    match opt:
    | None => false
    | Some(val) => true
"#,
    );
}

#[test]
fn control_flow_simple_block() {
    accepts(
        r#"
def testBlock() -> i32 =
    let a = 5
    let b = 3
    a + b
"#,
    );
}

#[test]
fn control_flow_while_expression() {
    accepts(
        r#"
def testWhile() -> () =
    let n: i32 = 5
    while n > 0:
        n = n - 1
"#,
    );
}

#[test]
fn enhanced_intersection_types_in_blocks() {
    accepts(
        r#"
def type Counter = { value: i32 }
def trait Add for T: type = { add: (T, T) -> T }
open Add & Counter
def add(a: Counter, b: Counter) -> Counter = a
close Add & Counter

def type Option for T: type =
    | None
    | Some(T)

def pass() -> () = ()

def testEnhancedTypesInBlocks() -> Counter =
    let counter: Counter = { value = 0 }
    
    # Test in if expression
    let counter2 = if true:
        let temp: Counter = { value = counter.value + 1 }
        temp
    else:
        counter
        
    # Test in for loop  
    for i in range(0, 3):
        let loop_counter: Counter = { value = i }
        pass
        
    # Test in match expression
    let final_counter = 
        match Some(counter2):
            | Some(c) => 
                let result: Counter = { value = c.value + 10 }
                result
            | None => { value = 999 }
    
    final_counter
"#,
    );
}

#[test]
fn enhancement_registry_population() {
    rejects(
        r#"
def type Person = { name: String }
def trait Add for T: type = {}

open Add & Person
def add(a: Person, b: Person) -> Person = a
close Add & Person
"#,
        "`add` is not a member",
    );
}

#[test]
fn field_constraint_to_nominal_subtyping() {
    accepts(
        r#"
def type Person = {
    name: String,
    age: i32,
}

def alice: Person = {
    name = "Alice",
    age = 30,
}

def bob: Person = {
    name = "Bob", 
    age = 25,
}
"#,
    );
}

#[test]
fn field_intersection_parsing() {
    accepts(
        r#"
def type Point = {
    x: i32,
    y: i32,
}

def origin: Point = {
    x = 0,
    y = 0,
}
"#,
    );
}

#[test]
fn field_not_found() {
    rejects(
        r#"
def type Person = {
    name: String,
    age: i32,
}

def getBadField(p: Person) -> String = p.nonexistent
"#,
        "has no field `nonexistent`",
    );
}

#[test]
fn for_loop_variable_leakage_should_fail() {
    rejects(
        r#"
def pass() -> () = ()

def testForLeakage() -> i32 =
    for i in range(0, 5):
        pass()
    i  # This should NOT be accessible - should cause error when scoping is fixed
"#,
        "`i` is not defined",
    );
}

#[test]
fn for_loop_variable_scoping() {
    accepts(
        r#"
def testForScoping() -> i32 =
    let x = 10
    for i in range(0, 5):
        let y = x + i  # Should access parent scope x
        pass
    # i and y should NOT be accessible here - this should work without error
    x  # Return parent scope variable
    
def pass() -> () = ()
"#,
    );
}

#[test]
fn forward_references_with_complete_registry() {
    accepts(
        r#"
# Early function using later-defined type
def useCounter(c: Counter) -> i32 = c.value

# Later type definition 
def type Counter = { value: i32 }

# Early constant using later-defined function
def result: i32 = add(5, 3)

# Later function definition
def add(a: i32, b: i32) -> i32 = a + b
"#,
    );
}

#[test]
fn function_with_parameters() {
    accepts(
        r#"
def add(x: i32, y: i32) -> i32 = x + y
"#,
    );
}

#[test]
fn generic_function() {
    rejects(
        r#"
def times(a: T, b: T) -> T for T: type = a * b
"#,
        "needs the trait `Multiply`, which `T` does not implement",
    );
}

#[test]
fn if_branch_type_mismatch_should_fail() {
    rejects(
        r#"
def testTypeMismatch(flag: bool) -> i32 =
    if flag:
        42
    else:
        true
"#,
        "expected `i32`, found `bool`",
    );
}

#[test]
fn if_branch_variable_leakage_should_fail() {
    rejects(
        r#"
def testIfLeakage(flag: bool) -> i32 =
    if flag:
        let branch_local = 42
        branch_local
    else:
        10
    branch_local  # This should NOT be accessible - should cause error when scoping is fixed
"#,
        "`branch_local` is not defined",
    );
}

#[test]
fn if_checking_mode_with_explicit_annotation() {
    accepts(
        r#"
def testIfChecking(x: i32) -> i32 =
    let result: i32 = if x > 0:
        x
    else:
        0
    result
"#,
    );
}

#[test]
fn if_condition_must_be_bool() {
    rejects(
        r#"
def testNonBoolCondition(x: i32) -> i32 =
    if x:
        1
    else:
        0
"#,
        "expected `bool`, found `i32`",
    );
}

#[test]
fn if_elif_else_chain() {
    accepts(
        r#"
def testIfElifElse(x: i32) -> i32 =
    if x > 0:
        1
    elif x == 0:
        0
    else:
        42
"#,
    );
}

#[test]
fn if_expression_scoping() {
    accepts(
        r#"
def testIfScoping(flag: bool) -> i32 =
    let x = 10
    if flag:
        let y = x + 5  # Local to if branch
        y
    else:
        let z = x + 3  # Local to else branch  
        z
    # y and z should NOT be accessible here
    # This function should return i32 from the if expression

def testIfScopingWithParentAccess(flag: bool) -> i32 =
    let parent_var = 42
    if flag:
        parent_var + 1  # Should access parent scope
    else:
        parent_var - 1  # Should access parent scope
"#,
    );
}

#[test]
fn if_in_function_return_checking() {
    accepts(
        r#"
def getMax(x: i32, y: i32) -> i32 =
    if x > y:
        x
    else:
        y
"#,
    );
}

#[test]
fn if_with_block_bodies() {
    accepts(
        r#"
def testBlockBodies(x: i32) -> i32 =
    if x > 0:
        let temp = x + 1
        temp * 2
    else:
        let temp = x - 1
        temp * 2
"#,
    );
}

#[test]
fn if_with_complex_conditions() {
    accepts(
        r#"
def testComplexCondition(x: i32, y: i32, z: i32) -> bool =
    if (x > 0) == (y > 0):
        true
    else:
        false
"#,
    );
}

#[test]
fn in_place_enhancement_with_debug_output() {
    accepts(
        r#"
def type Person = { name: String }
def trait Display for T: type = { show: (T) -> String }

open Display & Person
def show(p: Person) -> String = p.name
close Display & Person
"#,
    );
}

#[test]
fn intersection_type_field_mismatch() {
    rejects(
        r#"
def type Person = {
    name: String,
    age: i32,
}

def badPerson: Person = {
    name = "Alice",
    wrongField = 30,
}
"#,
        "`Person` has no field `wrongField`",
    );
}

#[test]
fn intersection_types() {
    accepts(
        r#"
def type Person = {
    name: String,
    age: i32,
}

def processName(p: Person) -> String = p.name
"#,
    );
}

#[test]
fn let_binding_scoping() {
    accepts(
        r#"
def testLetScoping() -> i32 =
    let x = 10
    let y = 
        let temp = x * 2  # Inner let expression
        temp + 5          # temp is accessible here
    # temp should NOT be accessible here
    x + y  # Should access outer scope variables

def testShadowing() -> i32 =
    let x = 10
    let result = 
        let x = 20  # Shadow outer x
        x + 5       # Should use inner x (20)
    x + result      # Should use outer x (10) + result (25) = 35
"#,
    );
}

#[test]
fn match_branch_type_mismatch_should_fail() {
    rejects(
        r#"
def type Option for T: type =
    | None
    | Some(T)

def testTypeMismatch(opt: Option[i32]) -> i32 =
    match opt:
        | None => 0
        | Some(val) => true
"#,
        "expected `i32`, found `bool`",
    );
}

#[test]
fn match_checking_mode_with_explicit_annotation() {
    accepts(
        r#"
def type Option for T: type =
    | None
    | Some(T)

def testMatchChecking(opt: Option[i32]) -> i32 =
    let result: i32 = match opt:
        | None => 0
        | Some(val) => val
    result
"#,
    );
}

#[test]
fn match_expression_scoping() {
    accepts(
        r#"
def type Option for T: type =
    | None
    | Some(T)

def testMatchScoping(opt: Option[i32]) -> i32 =
    let default_val = 42
    match opt:
        | Some(value) => value + default_val  # Access parent + pattern variable
        | None => default_val * 2            # Access parent scope
    # computed, fallback should NOT be accessible here
    # value from pattern should NOT be accessible here
"#,
    );
}

#[test]
fn match_in_function_return_checking() {
    accepts(
        r#"
def type Option for T: type =
    | None
    | Some(T)

def unwrapOrZero(opt: Option[i32]) -> i32 =
    match opt:
        | None => 0
        | Some(val) => val
"#,
    );
}

#[test]
fn match_pattern_variable_types() {
    accepts(
        r#"
def type Option for T: type =
    | None
    | Some(T)

def testPatternTypes(opt: Option[i32]) -> i32 =
    match opt:
        | None => 0
        | Some(val) => val + 1
"#,
    );
}

#[test]
fn match_with_generic_types() {
    accepts(
        r#"
def type Result for T: type, E: type =
    | Ok(T)
    | Err(E)

def unwrapOr(res: Result[i32, String], default: i32) -> i32 =
    match res:
        | Ok(val) => val
        | Err(msg) => default
"#,
    );
}

#[test]
fn match_with_guards_and_complex_bodies() {
    accepts(
        r#"
def type Option for T: type =
    | None
    | Some(T)

def processOption(opt: Option[i32]) -> i32 =
    match opt:
        | None =>
            let default = 42
            default
        | Some(val) =>
            let doubled = val * 2
            doubled + 1
"#,
    );
}

#[test]
fn match_with_multiple_variants() {
    accepts(
        r#"
def type Color =
    | Red
    | Green
    | Blue
    | Custom(i32, i32, i32)

def colorToInt(c: Color) -> i32 =
    match c:
        | Red => 0
        | Green => 1
        | Blue => 2
        | Custom(r, g, b) => r + g + b
"#,
    );
}

#[test]
fn member_access() {
    accepts(
        r#"
def type Person = {
    name: String,
    age: i32,
}

def getName(p: Person) -> String = p.name
"#,
    );
}

#[test]
fn member_access_on_intersection_types() {
    accepts(
        r#"
def type Vehicle = {
    brand: String,
    year: i32,
}

def getBrand(v: Vehicle) -> String = v.brand
def getYear(v: Vehicle) -> i32 = v.year

def myCar: Vehicle = {
    brand = "Toyota",
    year = 2022,
}

def carBrand: String = getBrand(myCar)
def carYear: i32 = getYear(myCar)
"#,
    );
}

#[test]
fn method_call_detection() {
    rejects(
        r#"
def type Person = {
    name: String,
    age: i32,
}

def greet(self: Person, greeting: String) -> String = greeting

def test(p: Person) -> String = p.greet("Hello")
"#,
        "call it with `greet(...)`",
    );
}

#[test]
fn method_call_transformation() {
    rejects(
        r#"
def type Person = { name: String }

def greet(p: Person) -> String = "Hello"

open Person

def test_method_call() -> String =
    let person: Person = { name = "Alice" }
    person.greet()
"#,
        "call it with `greet(...)`",
    );
}

#[test]
fn method_collection_from_open_block() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T,
}

def type Counter = {
    value: i32,
}

open Add & Counter

def add(a: Counter, b: Counter) -> Counter = a

close Add & Counter
"#,
    );
}

#[test]
fn method_collection_with_local_type() {
    accepts(
        r#"
def type MyCounter = {
    count: i32,
}

def trait Display for T: type = {
    show: (T) -> String,
}

# MyCounter is local, Display is local -> should work
open Display & MyCounter

def show(c: MyCounter) -> String = "counter"

close Display & MyCounter
"#,
    );
}

#[test]
fn method_dispatch_chained_calls() {
    accepts(
        r#"
def trait Fluent for T: type = {
    setValue: (T, i32) -> T,
    getValue: (T) -> i32,
}

def type FluentNumber = { value: i32 }

open Fluent & FluentNumber
def setValue(self: FluentNumber, newValue: i32) -> FluentNumber = FluentNumber(value = newValue)
def getValue(self: FluentNumber) -> i32 = self.value
close Fluent & FluentNumber

def test() -> i32 =
    let num: FluentNumber = FluentNumber(value = 0)
    let updated = num.setValue(42)
    updated.getValue()
"#,
    );
}

#[test]
fn method_dispatch_fallback_to_function_call() {
    rejects(
        r#"
def type Simple = { value: i32 }

def process(obj: Simple, data: String) -> String = data

def test() -> String =
    let s: Simple = Simple(value = 10)
    s.process("hello")
"#,
        "call it with `process(...)`",
    );
}

#[test]
fn method_dispatch_with_complex_intersection_types() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T,
}

def trait Multiply for T: type = {
    multiply: (T, T) -> T,
}

def type Number = { value: i32 }

open Add & Number
def add(self: Number, other: Number) -> Number = Number(value = 42)
close Add & Number
open Multiply & Number
def multiply(self: Number, other: Number) -> Number = Number(value = 84)
close Multiply & Number

def test() -> Number =
    let a: Number = Number(value = 5)
    let b: Number = Number(value = 3)
    let sum = a.add(b)
    sum.multiply(b)
"#,
    );
}

#[test]
fn method_dispatch_with_multiple_arguments() {
    accepts(
        r#"
def trait Calculator for T: type = {
    calculate: (T, i32, i32, i32) -> i32,
}

def type Calc = { name: String }

open Calculator & Calc
def calculate(self: Calc, a: i32, b: i32, c: i32) -> i32 = a + b + c
close Calculator & Calc

def test() -> i32 =
    let calc: Calc = { name = "test" }
    calc.calculate(10, 20, 30)
"#,
    );
}

#[test]
fn method_dispatch_with_no_arguments() {
    accepts(
        r#"
def type Counter = { value: i32 }

open Counter
def getCount(self: Counter) -> i32 = self.value
close Counter

def test() -> i32 =
    let c: Counter = { value = 42 }
    c.getCount()
"#,
    );
}

#[test]
fn method_dispatch_with_open_blocks() {
    accepts(
        r#"
def trait Greet for T: type = {
    greet: (T, String) -> String,
}

def type Person = {
    name: String,
    age: i32,
}

open Greet & Person

def greet(self: Person, greeting: String) -> String = greeting

close Greet & Person

def test(p: Person) -> String = p.greet("Hello")
"#,
    );
}

#[test]
fn method_dispatch_with_structural_compatibility() {
    accepts(
        r#"
def trait Display for T: type = {
    show: (T) -> String,
}

def type Person = { name: String, age: i32 }

open Display & Person
def show(self: Person) -> String = self.name
close Display & Person

def test() -> String =
    let obj: Person = { name = "Alice", age = 30 }
    obj.show()
"#,
    );
}

#[test]
fn method_outside_open_block() {
    rejects(
        r#"
def trait Add for T: type = {}
def type Counter = { value: i32 }

def regularFunction() -> i32 = 42

open Add & Counter
def traitMethod() -> i32 = 42  
close Add & Counter

def anotherRegularFunction() -> i32 = 42
"#,
        "`traitMethod` is not a member",
    );
}

#[test]
fn missing_field_in_object_literal() {
    rejects(
        r#"
def type Complete = {
    field1: String,
    field2: i32,
}

def incomplete: Complete = {
    field1 = "value",
    # missing field2
}
"#,
        "missing field `field2`",
    );
}

#[test]
fn multi_argument_function_call() {
    accepts(
        r#"
def add(a: i32, b: i32) -> i32 = a + b

def result: i32 = add(5, 3)
"#,
    );
}

#[test]
fn multi_parameter_type_pattern_matching() {
    accepts(
        r#"
def type Pair for T: type, U: type =
    | MkPair(T, U)

def type Triple for T: type, U: type, V: type =
    | MkTriple(T, U, V)

def type Either for T: type, U: type =
    | Left(T)
    | Right(U)

def testPairPattern(p: Pair[i32, bool]) -> i32 =
    match p:
        | MkPair(num, flag) =>
            if flag:
                num
            else:
                0

def testTriplePattern(t: Triple[i32, String, bool]) -> i32 =
    match t:
        | MkTriple(num, text, flag) =>
            if flag:
                num
            else:
                0

def testEitherPattern(e: Either[i32, String]) -> i32 =
    match e:
        | Left(num) => num
        | Right(text) => 0

def testNestedMultiParam(p: Pair[Pair[i32, bool], String]) -> i32 =
    match p:
        | MkPair(inner, text) =>
            match inner:
                | MkPair(num, flag) =>
                    if flag:
                        num
                    else:
                        0
"#,
    );
}

#[test]
fn multiple_generic_parameters_with_constraints() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T
}

def trait Show for T: type = {
    show: (T) -> String
}

def type Number = {value: i32}

open Add & Number
def add(a: Number, b: Number) -> Number =
    Number(value = a.value + b.value)
close Add & Number

open Show & Number
def show(self: Number) -> String = "num"
close Show & Number

def combine(a: T, b: U) -> T for T: Add, U: Show =
    let msg = b.show()
    a.add(a)

def test() -> Number =
    let n1 = Number(value = 5)
    let n2 = Number(value = 3)
    combine(n1, n2)
"#,
    );
}

#[test]
fn multiple_methods_in_open_block() {
    accepts(
        r#"
def trait Math for T: type = {
    add: (T, T) -> T,
    multiply: (T, T) -> T,
}

def type Number = {
    value: i32,
}

open Math & Number

def add(a: Number, b: Number) -> Number = a
def multiply(a: Number, b: Number) -> Number = a

close Math & Number
"#,
    );
}

#[test]
fn multiple_trait_bounds_intersection() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T
}

def trait Print for T: type = {
    print: (T) -> String
}

def type Number = {value: i32}

open Add & Number
def add(a: Number, b: Number) -> Number =
    Number(value = a.value + b.value)
close Add & Number

open Print & Number
def print(self: Number) -> String = "number"
close Print & Number

def processAndDisplay(x: T, y: T) -> String for T: Add & Print =
    let sum = x.add(y)
    sum.print()

def test() -> String =
    let n1 = Number(value = 5)
    let n2 = Number(value = 3)
    processAndDisplay(n1, n2)
"#,
    );
}

#[test]
fn nat_to_integer_in_intersections() {
    accepts(
        r#"
def type Config = {
    port: i32,
    timeout: u32,
    retries: i64,
}

def defaultConfig: Config = {
    port = 8080,
    timeout = 5000,
    retries = 3,
}
"#,
    );
}

#[test]
fn nested_block_scoping() {
    accepts(
        r#"
def pass() -> () = ()

def testNestedBlocks() -> i32 =
    let outer = 10
    if true:
        let middle = outer + 5  # Access outer scope
        for i in range(0, 2):
            let inner = middle + i  # Access middle scope (if branch)
            pass
        # inner should NOT be accessible here
        # i should NOT be accessible here
        middle  # Should be accessible
    else:
        outer  # Should access outer scope
    # middle should NOT be accessible here
"#,
    );
}

#[test]
fn nested_field_intersections() {
    accepts(
        r#"
def type Inner = {
    value: i32,
}

def type Outer = {
    inner: Inner,
    label: String,
}

def createInner: Inner = {
    value = 42,
}

def createOuter: Outer = {
    inner = createInner,
    label = "test",
}
"#,
    );
}

#[test]
fn nested_generic_with_constraints() {
    accepts(
        r#"
def trait Multiply for T: type = {
    multiply: (T, T) -> T
}

def trait Add for T: type = {
    add: (T, T) -> T
}

def type Number = {value: i32}

open Add & Number
def add(a: Number, b: Number) -> Number =
    Number(value = a.value + b.value)
close Add & Number

open Multiply & Number
def multiply(a: Number, b: Number) -> Number =
    Number(value = a.value * b.value)
close Multiply & Number

def compute(a: T, b: T) -> T for T: Add & Multiply =
    let sum = a.add(b)
    sum.multiply(a)

def test() -> Number =
    let n1 = Number(value = 5)
    let n2 = Number(value = 3)
    compute(n1, n2)
"#,
    );
}

#[test]
fn nested_if_expressions() {
    accepts(
        r#"
def testNestedIf(x: i32, y: i32) -> i32 =
    if x > 0:
        if y > 0:
            x + y
        else:
            x
    else:
        y
"#,
    );
}

#[test]
fn nested_match_expressions() {
    accepts(
        r#"
def type Option for T: type =
    | None
    | Some(T)

def flatten(opt: Option[Option[i32]]) -> i32 =
    match opt:
        | None => 0
        | Some(inner) =>
            match inner:
                | None => 1
                | Some(val) => val
"#,
    );
}

#[test]
fn nested_member_access() {
    rejects(
        r#"
def type Address = {
    street: String,
    city: String,
}

def type Person = {
    name: String,
    address: Address,
}

def getCity(p: Person) -> String = p.address
"#,
        "found `Address`",
    );
}

#[test]
fn nested_open_blocks_not_allowed() {
    rejects(
        r#"
def trait A for T: type = {}
def trait B for T: type = {}
def type MyType = { x: i32 }

open A & MyType
open B & MyType
def method() -> i32 = 42
close B & MyType  
close A & MyType
"#,
        "`method` is not a member",
    );
}

#[test]
fn nullary_function_call() {
    accepts(
        r#"
def getAnswer() -> i32 = 42

def result: i32 = getAnswer()
"#,
    );
}

#[test]
fn object_literal_synthesis() {
    accepts(
        r#"
def type PersonType = {
    name: String,
    age: i32,
    active: bool,
}

def createPerson: PersonType = {
    name = "Alice",
    age = 30,
    active = true,
}
"#,
    );
}

#[test]
fn object_literal_with_expressions() {
    accepts(
        r#"
def type ComputedType = {
    sum: i32,
    comparison: bool,
    value: i32,
}

def computedObject: ComputedType = {
    sum = 5 + 3,
    comparison = 10 > 5,
    value = 42,
}
"#,
    );
}

#[test]
fn object_literal_with_nominal_types() {
    accepts(
        r#"
def type Address = {
    street: String,
    city: String,
}

def type PersonWithAddress = {
    name: String,
    age: i32,
    address: Address,
}

def home: Address = {
    street = "123 Main St",
    city = "Anytown",
}
"#,
    );
}

#[test]
fn orphan_rule_in_method_collection() {
    rejects(
        r#"
# Both i32 and String are built-in (external) types
open i32 & String

def convert(x: i32) -> String = "test"

close i32 & String
"#,
        "no value can have both",
    );
}

#[test]
fn orphan_rule_with_open_blocks() {
    accepts(
        r#"
# Open block appears before type definitions - should now work with two-pass approach
open Processor & DataProcessor
def process(dp: DataProcessor) -> ProcessedResult = { output = "processed" }
close Processor & DataProcessor

def type DataProcessor = { 
    input: String,
}

def type ProcessedResult = { output: String }

def trait Processor for T: type = {
    process: (T) -> ProcessedResult,
}
"#,
    );
}

#[test]
fn pattern_variable_type_extraction_from_sum_types() {
    accepts(
        r#"
def type Result for T: type, E: type =
    | Ok(T)
    | Err(E)

def type Maybe for T: type =
    | Nothing
    | Just(T)

def type Complex =
    | SimpleVariant
    | TupleVariant(i32, String)
    | SingleValue(bool)

def testResultPattern(r: Result[i32, String]) -> i32 =
    match r:
        | Ok(value) => value      # value should have type i32
        | Err(msg) => 0           # msg should have type String (not used but pattern variable extracted)

def testMaybePattern(m: Maybe[String]) -> String =
    match m:
        | Nothing => "default"
        | Just(content) => content  # content should have type String

def testComplexPattern(c: Complex) -> i32 =
    match c:
        | SimpleVariant => 0
        | TupleVariant(num, text) => num    # num: i32, text: String (only using num)
        | SingleValue(flag) => 1            # flag: bool (not used but extracted)

# Test with concrete constructor calls to verify the types work end-to-end
def testConstructorsAndPatterns() -> i32 =
    let success_result: Result[i32, String] = Ok(42)         # Ok: (∀T. T -> Result[T, E]) applied to 42 -> Result[Nat, E]
    let maybe_value = Just(100)         # Just: (∀T. T -> Maybe[T]) applied to 100 -> Maybe[Nat]
    
    match success_result:
        | Ok(val) => val                # val should be Nat, which subtypes to i32
        | Err(e) => 0

def testStringPatternExtraction() -> String =
    let string_maybe = Just("hello")    # Just applied to String -> Maybe[String]
    match string_maybe:
        | Nothing => "empty"
        | Just(text) => text            # text should be String
"#,
    );
}

#[test]
fn retroactive_enhancement_comprehensive() {
    accepts(
        r#"
# Declare variables BEFORE enhancement
def person1: Person = { name = "Alice" }

# Function using base type BEFORE enhancement  
def getName(p: Person) -> String = p.name

# LATER: Open block should enhance all existing Person types
open Display & Person
def show(p: Person) -> String = p.name
close Display & Person

# Variables declared AFTER should also get enhanced type
def person2: Person = { name = "Bob" }

def type Person = { name: String }
def trait Display for T: type = { show: (T) -> String }
"#,
    );
}

#[test]
fn retroactive_type_enhancement() {
    accepts(
        r#"
# Early variable declaration with base type
def counter1: Counter = { value = 10 }

# Early function using base type
def getCounterValue(c: Counter) -> i32 = c.value

# Later: open block should retroactively enhance ALL Counter types to Counter & Add
open Add & Counter
def add(a: Counter, b: Counter) -> Counter = { value = a.value + b.value }
close Add & Counter

# After open block: all Counter types are enhanced but we don't test method dispatch yet
def counter2: Counter = { value = 20 }

def type Counter = { value: i32 }

def trait Add for T: type = {
    add: (T, T) -> T,
}
"#,
    );
}

#[test]
fn retroactive_type_enhancement_foundation() {
    accepts(
        r#"
def type Base = {
    id: i32,
    name: String,
}

def type Extended = {
    id: i32,
    name: String,
    extra: bool,
}

# Base operations work immediately
def getBaseName(b: Base) -> String = b.name
def getBaseId(b: Base) -> i32 = b.id

# Extended operations work immediately  
def getExtendedInfo(e: Extended) -> String = e.name
def getExtendedExtra(e: Extended) -> bool = e.extra

# Object literals work with both
def baseObj: Base = {
    id = 1,
    name = "base",
}

def extendedObj: Extended = {
    id = 2, 
    name = "extended",
    extra = true,
}
"#,
    );
}

#[test]
fn single_argument_function_call() {
    accepts(
        r#"
def double(x: i32) -> i32 = x * 2

def result: i32 = double(5)
"#,
    );
}

#[test]
fn single_field_intersection() {
    accepts(
        r#"
def type Name = {
    value: String,
}

def myName: Name = {
    value = "Alice",
}
"#,
    );
}

#[test]
fn string_literal_to_string_type() {
    accepts(
        r#"
def type Message = {
    content: String,
    priority: i32,
}

def urgent: Message = {
    content = "System alert!",
    priority = 1,
}
"#,
    );
}

#[test]
fn struct_type_definition() {
    accepts(
        r#"
def type Person = {
    name: String,
    age: i32,
}
"#,
    );
}

#[test]
fn trait_bound_with_builtin_types() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T
}

open Add & i32
def add(a: i32, b: i32) -> i32 = a + b
close Add & i32

def sum(x: T, y: T) -> T for T: Add = x.add(y)

def test() -> i32 = sum(5, 3)
"#,
    );
}

#[test]
fn unconstrained_vs_constrained() {
    accepts(
        r#"
def trait Add for T: type = {
    add: (T, T) -> T
}

def identity(x: given T) -> T for T: type = x

def sum(x: T, y: T) -> T for T: Add = x.add(y)

def type Number = {value: i32}

open Add & Number
def add(a: Number, b: Number) -> Number =
    Number(value = a.value + b.value)
close Add & Number

def test() -> Number =
    let n = Number(value = 5)
    let id = identity(n)
    sum(id, n)
"#,
    );
}

#[test]
fn week3_context_enhancement_system() {
    accepts(
        r#"
def type Person = {
    name: String,
    age: i32,
}

# This should work because:
# 1. Person gets stored as Person & {name: String} & {age: i32} 
# 2. When we access p: Person, we get the full intersection type
# 3. Member access p.name works through intersection field lookup
def getPersonInfo(p: Person) -> String = p.name

# This should also work - object literal should subtype to nominal type
def alice: Person = {
    name = "Alice",
    age = 30,
}

# Function call with intersection type parameter
def result: String = getPersonInfo(alice)
"#,
    );
}

#[test]
fn week4_enhancement_registry_basic() {
    accepts(
        r#"
def type Person = {
    name: String,
    age: i32,
}

def trait Add for T: type = {
    add: (T, T) -> T,
}

open Add & Person

def add(a: Person, b: Person) -> Person = a

close Add & Person

def alice: Person = {
    name = "Alice",
    age = 30,
}
"#,
    );
}

#[test]
fn week4_local_type_enhancement_allowed() {
    accepts(
        r#"
def type MyType = {
    value: i32,
}

def trait ExternalTrait for T: type = {
    process: (T) -> T,
}

# This should be allowed: MyType is locally defined
open ExternalTrait & MyType

def process(x: MyType) -> MyType = x

close ExternalTrait & MyType

def instance: MyType = {
    value = 42,
}
"#,
    );
}

#[test]
fn week4_multiple_enhancements() {
    accepts(
        r#"
def type Number = {
    value: i32,
}

def trait Add for T: type = {
    add: (T, T) -> T,
}

def trait Multiply for T: type = {
    multiply: (T, T) -> T,
}

open Add & Number
def add(a: Number, b: Number) -> Number = a
close Add & Number

open Multiply & Number  
def multiply(a: Number, b: Number) -> Number = a
close Multiply & Number

def num: Number = {
    value = 42,
}
"#,
    );
}

#[test]
fn week4_orphan_rule_enforcement() {
    rejects(
        r#"
# This should fail orphan rule: neither i32 nor String are locally defined
# Both are built-in types, so neither is defined in current module
open i32 & String

def convert(x: i32) -> String = "test"

close i32 & String
"#,
        "no value can have both",
    );
}

#[test]
fn week4_retroactive_enhancement() {
    accepts(
        r#"
def type Counter = {
    count: i32,
}

# This Counter usage should get enhanced even though open block comes later
def initialCounter: Counter = {
    count = 0,
}

def trait Incrementable for T: type = {
    increment: (T) -> T,
}

# This enhancement should apply to ALL Counter variables in the module
open Incrementable & Counter

def increment(c: Counter) -> Counter = c

close Incrementable & Counter

def anotherCounter: Counter = {
    count = 5,
}
"#,
    );
}

#[test]
fn while_loop_scoping() {
    accepts(
        r#"
def testWhileScoping() -> i32 =
    let x = 10
    let counter = 0
    while counter < 3:
        let temp = x + counter  # Local to while body
        counter = counter + 1   # Should modify parent scope variable
    # temp should NOT be accessible here
    x + counter  # Should access parent scope variables

def testWhileParentAccess() -> i32 =
    let parent_var = 100
    let result = 0
    while result < 5:
        result = parent_var / 20  # Should access parent scope
    result
"#,
    );
}
