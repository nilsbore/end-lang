# import from another module
#import math.Number

# ends with close statement or end of file
#open Examples1

def answer: i32 = 42

def times(a: T, b: T) -> T for T: Multiply = a.multiply(b)

def times_lambda: (i32, i32) -> i32 = fn(a, b) => a*b

# A function can give a function, which keeps what it uses
def add_to(n: i32) -> (i32) -> i32 = fn(x) => x + n

# Sizes as type parameters. In the body they are numbers
def type tensor for T: type, M: size, N: size = {rows: Array[Array[T, N], M]}

def mmul(a: tensor[f64, M, N], b: tensor[f64, N, L]) -> tensor[f64, M, L] for L: size, M: size, N: size =
    let result: given tensor[f64, M, L] = {rows = Array.filled(Array.filled(0))}
    for i in range(0, M):
        for j in range(0, L):
            for k in range(0, N): result.rows[i][j] = result.rows[i][j] + a.rows[i][k] * b.rows[k][j]
    result

def type Person = {
    name: String,
    address: String,
    age: u8,
}

def type Vec3 for T: type = {
    x: T,
    y: T,
    z: T,
}

# A function of a type, called like Vec3[f32].filled(1)
def Vec3[T].filled(value: T) -> Vec3[T] for T: type =
    {x = value.share, y = value.share, z = value.give}

#def enum Option for T: type =
def type Option for T: type = # trying comments
    | None
    | Some(T)

def isEmpty(v: Option[i32]) -> bool = match v:
    | None => true
    | Some(val) => false

# The match can also go on its own line
def isPresent(v: Option[i32]) -> bool =
    match v:
    | None => false
    | Some(val) => true

def ifTest(val: String) -> () =
    if val == "one":
        print(1)
    elif val == "two":
        print(2)
    elif val == "three":
        print(3)
    else:
        print("invalid")

def assignTest() -> () =
    let a = 2
    a = 1

def whileTest(iters: u32) -> () =
    let i = 0
    while i < iters:
        i = i + 1

# NOTE: the trait definition just defines
# what members and member function a type
# should have
def trait Print for T: type = {
    print: (T) -> str,
}

def trait ScreenPrint for T: Print = {
    screen_print: (T) -> (),
}

open ScreenPrint^T for T: Print

def screen_print(t: T) -> () =
    print(t.print())

close ScreenPrint^T

def trait Add for T: type = {
    add: (T, T) -> T,
}

def trait Multiply for T: type = {
    multiply: (T, T) -> T,
}

def double(a: T) -> T for T: Add =
    return a.add(a)

open Add^i32

def add(a: i32, b: i32) -> i32 =
    a + b

close Add^i32

# type of i32 is now i32^Add, so it is a subtype of i32 and Add

def Add^Vec[T].add(a: Vec[T], b: Vec[T]) -> Vec[T] for T: Add =
    let c: given Vec[T] = []
    for i in range(0, a.len()):
        c.mut.push(a[i].add(b[i]))
    return c

# is equivalent to
#
# open Add^Vec[T] for T: Add
# def add(a: Vec[T], b: Vec[T]) -> Vec[T] = ...
# close Add^Vec[T]

def Person.changeAddress(self: mut Person, address: String) -> () =
    self.address = address

# is equivalent to
#
# open Person
# def changeAddress(self: mut Person, address: String) -> () = ...
# close Person

def let_examples() -> () =

    let v: Vec3[f32] = Vec3(x=1, y=2, z=3)
    # identical to
    # let v: Vec3 of f32 = Vec3(x=1, y=2, z=3)

    # functions without a name. The type of x comes from how f is used
    let f = fn x => x + 1
    let g = fn(x: i32) -> i32 =>
        let y = f(x)
        y * 2
    let i = g(2)
    let i = 3
    
    let t: (i32, String) = (1, "one")
    let (number, word) = t
    let l: Vec[i32] = [1, 2, 3, 4, 5]
    # a function can change variables around it. Functions that accept one say so: f: mut (i32) -> ()
    let total = 0
    l.each(fn(x) =>
        total = total + x)
    let doubled = l.filter(fn(x) => x != 5).map(fn(x) => 2*x)
    # TODO: let l: Vec[i32] = [2*i for i in range(0, 9) if i != 5]
    
    let p = Person(name="joe", address="Main str 1", age=42)
    let p2: Person = {
        name="joe",
        address="Main str 1",
        age=42,
    }
    p.mut.changeAddress("High road 2")
    let one = Vec3[f32].filled(1)

