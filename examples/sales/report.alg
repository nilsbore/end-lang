# Sums that can be made from parts of the data on their own, and put together afterwards.
from clean import Sale, Date, two

export def type Sum = {sales: i32, items: i32, cents: i64}
def nothing: Sum = {sales = 0, items = 0, cents = 0}
def Sum.add(self: Sum, other: Sum) -> Sum =
    {sales = self.sales + other.sales, items = self.items + other.items, cents = self.cents + other.cents}

export def type Report = {
    private total: Sum,
    private months: Map[(i32, i32), Sum],
    private categories: Map[String, Sum],
    private shops: Map[String, Sum],
    private customers: Map[String, Sum],
}

export def Report.new() -> Report =
    {total = nothing, months = Map.new(), categories = Map.new(), shops = Map.new(), customers = Map.new()}

export def Report.count(self: mut Report, sale: Sale) -> () =
    let sum = Sum(sales = 1, items = sale.quantity, cents = sale.cents)
    self.total = self.total.add(sum)
    add_to(self.months.mut, (sale.date.year, sale.date.month), sum)
    add_to(self.categories.mut, sale.product.category, sum)
    add_to(self.shops.mut, sale.shop, sum)
    add_to(self.customers.mut, sale.customer, sum)

export def Report.merge(self: mut Report, other: Report) -> () =
    self.total = self.total.add(other.total)
    for (key, sum) in other.months: add_to(self.months.mut, key, sum)
    for (key, sum) in other.categories: add_to(self.categories.mut, key, sum)
    for (key, sum) in other.shops: add_to(self.shops.mut, key, sum)
    for (key, sum) in other.customers: add_to(self.customers.mut, key, sum)

def add_to(sums: mut Map[K, Sum], key: K, sum: Sum) -> () for K: Hash =
    let found = sums.mut.at(key.give, nothing)
    found = found.add(sum)

def ToString^Report.toString(self: Report) -> String =
    let months: given Vec[((i32, i32), Sum)] = entries(self.months)
    months.mut.sortBy(fn(entry) =>
        let (month, _) = entry
        month)
    let lines: given Vec[String] = [line("Total", self.total), "", "By month"]
    for ((year, month), sum) in months: lines.mut.push(line(year.toString() + "-" + two(month), sum))
    lines.mut.append(section("By category", largest(self.categories, 10)))
    lines.mut.append(section("By shop", largest(self.shops, 10)))
    lines.mut.append(section("Best customers", largest(self.customers, 5)))
    join(lines, "\n") + "\n"

def section(title: String, sums: Vec[(String, Sum)]) -> Vec[String] =
    let lines: given Vec[String] = ["", title]
    for (name, sum) in sums: lines.mut.push(line(name, sum))
    lines

# By money, then by name, so that the order is always the same
def largest(sums: Map[String, Sum], count: i32) -> Vec[(String, Sum)] =
    let all = entries(sums)
    all.mut.sortBy(fn(entry) =>
        let (name, sum) = entry
        (-sum.cents, name))
    all.slice(0, min(count, all.len()))

def entries(map: Map[K, V]) -> Vec[(K, V)] for K: type, V: type =
    let found: given Vec[(K, V)] = []
    for (key, value) in map: found.mut.push((key.share, value.share))
    found

def line(name: String, sum: Sum) -> String =
    "  " + padded(name, 20, false) + padded(sum.sales.toString(), 9, true) + " sales" +
        padded(money(sum.cents), 16, true) + " EUR"

def padded(text: String, width: i32, before: bool) -> String =
    let space = join(collect(range(0, max(0, width - text.len()))).map(fn(_) => " "), "")
    if before: space + text
    else: text + space

export def money(cents: i64) -> String = (cents / 100).toString() + "." + two(i32(cents % 100))
