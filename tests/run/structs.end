def type Point for T: type = {x: T, y: T}
def type Point3 for T: type = {x: T, y: T, z: T}
def type Person = {name: String, age: u8, home: Address}
def type Address = {city: String, zip: i32}
def type Student = Person^{school: String}
def type Metres = f64
def type Pair = (i32, String)

def length(p: {x: f64, y: f64}) -> f64 = sqrt(p.x * p.x + p.y * p.y)
def city(p: {home: {city: String}}) -> String = p.home.city
def show(p: Person) -> String = p.name + " " + p.age.toString() + " " + p.home.city + " " + p.home.zip.toString()
def move(p: Point[i32], by: i32) -> Point[i32] =
    let q = p
    q.x = q.x + by
    q
def swap(p: given Point[T]) -> Point[T] for T: type = {x = p.y.give, y = p.x.give}
def order(x: i32) -> i32 =
    print(x)
    x

def main() -> () =
    print(length(Point(x = 3.0, y = 4.0)))
    let p3: Point3[f64] = {z = 99.0, y = 5.0, x = 12.0}
    print(length(p3))
    let home: Address = {zip = 12345, city = "Paris"}
    let s: Student = {name = "Ann", age = 20, home = home, school = "MIT"}
    print(show(s))
    print(city(s))
    print(s.school)
    let a = Point(x = 1, y = 2)
    let b = move(a, 10)
    print(a.x)
    print(b.x + b.y)
    print(swap(b).y)
    # Copies are independent
    let c = a
    c.y = 50
    print(a.y + c.y)
    # Fields are evaluated in the order they are written
    let d = Point(y = order(1), x = order(2))
    print(d.y)
    s.home.city = "Rome"
    print(show(s) + ", not " + home.city)
    let m: Metres = 2.5
    print(m + 1.0)
    let r = {inner = {deep = 7, other = true}, tag = 'x'}
    print(r.inner.deep)
    print(r.tag)
