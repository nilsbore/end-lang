# import from another module
#import math.Number

# ends with close statement or end of file
#open Examples1

def answer: i32 = 42

# Forward declarations for undefined types
def type tensor for T: type, M: size, N: size, L: size = pass
def type Vec for T: type = pass
def type size = pass

def times(a: T, b: T) -> T for T: Multiply = a.multiply(b)

#def times_lambda: (T, T) -> T for T: type = fn(a, b) => a*b

def mmul(a: tensor[T, M, N], b: tensor[T, N, L]) -> tensor[T, M, L] for T: type, L: size, M: size, N: size =
    let C: tensor[T, M, L] = tensor[T, M, L].zeros()
    for i in range(0, N):
        ()  # TODO: needs indexing
    return C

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
    let c = Vec[T].new()
    for i in range(0, a.len()):
        c.mut.push(a.get(i).add(b.get(i)))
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

    # TODO: let f = fn x => x + 1
    let i = 2 # let g = fn(x: i32) => x + 1
    let i = 3
    
    let l: (i32, i32, i32, i32, i32) = [1, 2, 3, 4, 5]
    # TODO: let l: (i32, i32, i32, i32, i32) = [2*i for i in range(0, 9) if i != 5]  # Note: [1,2,3] creates tuples, not lists
    
    let p = Person(name="joe", address="Main str 1", age=42)
    let p2: Person = {
        name="joe",
        address="Main str 1",
        age=42,
    }
    p.mut.changeAddress("High road 2")
    let one = Vec3[f32].ones()

