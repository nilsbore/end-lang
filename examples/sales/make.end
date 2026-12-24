# Makes data to try the pipeline with, which has the mistakes that real data has. Always the same for the same numbers.
from csv import row

def type Random = {state: u32}
def Random.below(self: mut Random, limit: i32) -> i32 =
    self.state = u32((u64(self.state) * 1103515245 + 12345) % 2147483648)
    i32(self.state / 65536) % limit
def Random.pick(self: mut Random, items: Vec[T]) -> T for T: type = items[self.mut.below(items.len())].share
# Once in `n` times
def Random.once_in(self: mut Random, n: i32) -> bool = self.mut.below(n) == 0

def categories: Vec[String] = ["Kitchen", "Garden", "Books", "Toys", "Office"]
def first_names: Vec[String] = ["Ann", "Bo", "Carla", "Deniz", "Emil", "Freja", "Göran", "Hana"]
def last_names: Vec[String] = ["Smith", "Nilsson", "O'Hara", "Garcia", "Yilmaz", "Novak"]

export def make(dir: String, shops: i32, rows: i32) -> Result[(), FileError] =
    makeDirectory(dir)?
    let products = File.create(dir + "/products.csv")?
    products.write("code,name,category\n")
    for i in range(0, 200):
        # Names with commas need quotes
        let name = categories[i % 5] + " item " + i.toString() + (if i % 9 == 0: ", large" else: "")
        products.write(row([code(i), name, categories[i % 5]]) + "\n")
    products.close()?
    let list = File.create(dir + "/shops.csv")?
    list.write("name,file,rate\n")
    for i in range(0, shops): list.write(row(["Shop " + i.toString(), "shop" + i.toString() + ".csv", rate(i).toString()]) + "\n")
    list.close()?
    # Each file has random numbers of its own, so they can be written at the same time
    for written in collect(range(0, shops)).parallelMap(fn(i) => shop_file(dir, i, rows)): written?
    Ok(())

def rate(shop: i32) -> i32 = [10000, 9200, 870][shop % 3]
def code(i: i32) -> String = "P" + (1000 + i).toString()

def shop_file(dir: String, shop: i32, rows: i32) -> Result[(), FileError] =
    let random: given Random = {state = u32(shop * 7919 + 17)}
    let file = File.create(dir + "/shop" + shop.toString() + ".csv")?
    file.write("order,date,product,customer,quantity,price\n")
    let last = ""
    for i in range(0, rows):
        # Some rows are exported twice
        if i == 0 || !random.mut.once_in(50): last = sale_row(random.mut, shop, i)
        file.write(last + "\n")
    Ok(file.close()?)

def sale_row(random: mut Random, shop: i32, i: i32) -> String =
    let (day, month, year) = (1 + random.mut.below(28), 1 + random.mut.below(12), 2023 + random.mut.below(2))
    let date = if shop % 3 == 0: join([year.toString(), two(month), two(day)], "-")
    elif shop % 3 == 1: join([two(day), two(month), year.toString()], ".")
    else: join([month.toString(), day.toString(), year.toString()], "/")
    let customer = random.mut.pick(last_names) + ", " + random.mut.pick(first_names)
    let price = (1 + random.mut.below(2000)).toString() + "." + two(random.mut.below(100))
    let product = code(random.mut.below(200))
    let values: given Vec[String] = [shop.toString() + "-" + i.toString(), date, product, customer, (1 + random.mut.below(9)).toString(), price]
    if random.mut.once_in(40):
        let wrong = random.mut.below(6)
        values[wrong] = random.mut.pick(["", "n/a", "31.02.2024", "-5", "P9999", "abc"])
    if random.mut.once_in(8): values[5] = values[5] + " EUR"
    if random.mut.once_in(500): return join(values, ",")
    if random.mut.once_in(700): return row(values) + ",\"oops"
    row(values)

def two(n: i32) -> String = if n < 10: "0" + n.toString()
else: n.toString()
