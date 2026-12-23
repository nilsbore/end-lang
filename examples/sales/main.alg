# Cleans the sales of several shops, and sums them up.
#
#     alg-lang run examples/sales -- make data 6 50000     # makes data to try it with. `data` must exist
#     alg-lang run examples/sales -- run data
#
# `shops.csv` lists the shops and their files, and `products.csv` the products. The result is `clean.csv`,
# `rejected.csv` with a reason for each row, and `report.txt`.
#
#     files -> one reader for each -> lines -> workers -> clean batches -> in order -> one part for each shop -> report
#
# The channel for lines is bounded, so readers wait when the workers are behind, however large the files are.
from csv import fields, row, BadQuotes
from clean import sale, cents_of, Sale, Shop, Product, Problem
from report import Report, money
from make import make

# Part of a file, and where it belongs
def type Lines = {shop: i32, part: i32, first: i32, lines: Vec[String]}
def type Rejected = {file: String, line: i32, reason: Problem}
def type Batch = {shop: i32, part: i32, sales: Vec[Sale], rejected: Vec[Rejected]}

# What comes out for one shop
def type Part = {report: Report, clean: String, rejected: String, sales: i32, doubles: i32, wrong: i32}

def type BadTable = {message: String}
def type Usage = {message: String}

def batch_size: i32 = 2000

def main() -> Result[(), FileError | BadTable | Usage] =
    let usage = Usage(message = "usage: sales make DIR SHOPS ROWS, or sales run DIR")
    let words = args()
    if words.len() == 4 && words[0] == "make":
        let (shops, rows) = (words[2].toInt().okOr(usage)?, words[3].toInt().okOr(usage)?)
        make(words[1], i32(shops), i32(rows))?
    elif words.len() == 2 && words[0] == "run":
        pipeline(words[1])?
    else:
        return Err(usage)
    Ok(())

def pipeline(dir: String) -> Result[(), FileError | BadTable] =
    let (shops, catalog) = both(fn() => read_shops(dir), fn() => read_catalog(dir))
    let shops = shops.give?
    let catalog = catalog.give?
    let (put_lines, lines) = boundedChannel(threads() * 4)
    let (put_batch, batches) = channel()
    let readers = collect(range(0, shops.len())).map(fn(i) => spawn(fn() => read_lines(dir, shops[i], i, put_lines)))
    for _ in range(0, threads()): spawn(fn() => clean_all(lines, shops, catalog, put_batch))
    let sorted = in_order(batches)

    for (shop, reader) in zip(shops, readers):
        match reader.wait():
        | Ok(count) => print(shop.name + ": " + count.toString() + " rows")
        # The others still count
        | Err(NotFound(e)) => printError("warning: " + e.message)
        | Err(e) => return Err(e)

    let parts = by_shop(sorted, shops.len()).parallelMap(fn(batches) => finish(batches))
    let report = Report.new()
    for part in parts: report.mut.merge(part.report)
    let sum = fn(count: (Part) -> i32) => parts.fold(0, fn(sum, part) => sum + count(part)).toString()
    print(sum(fn(p) => p.sales) + " sales, " + sum(fn(p) => p.doubles) + " doubles, " + sum(fn(p) => p.wrong) + " rejected")

    let titles = "order,date,shop,category,product,customer,quantity,total\n"
    writeFile(dir + "/clean.csv", titles + join(parts.map(fn(part) => part.clean), ""))?
    writeFile(dir + "/rejected.csv", "file,line,reason\n" + join(parts.map(fn(part) => part.rejected), ""))?
    writeFile(dir + "/report.txt", report.toString())?
    print(report)
    Ok(())

# Reading

# The rows of a small file, without the names of the columns.
def read_table(path: String, columns: i32) -> Result[Vec[Vec[String]], FileError | BadTable] =
    let rows: given Vec[Vec[String]] = []
    for line in readFile(path)?.trim().split("\n").items():
        let values = fields(line).mapErr(fn(e) => BadTable(message = path + ": the quotes in `" + line + "` are not closed"))?
        if values.len() != columns: return Err(BadTable(message = path + ": `" + line + "` needs " + columns.toString() + " columns"))
        rows.mut.push(values.give)
    if rows.isEmpty(): return Err(BadTable(message = path + " is empty"))
    Ok(rows.slice(1, rows.len()))

def read_shops(dir: String) -> Result[Vec[Shop], FileError | BadTable] =
    let shops: given Vec[Shop] = []
    for values in read_table(dir + "/shops.csv", 3)?:
        let rate = values[2].toInt().okOr(BadTable(message = "the rate of " + values[0] + " is not a number"))?
        shops.mut.push({name = values[0], file = values[1], rate = rate})
    Ok(shops.give)

def read_catalog(dir: String) -> Result[Map[String, Product], FileError | BadTable] =
    let catalog: given Map[String, Product] = Map.new()
    for values in read_table(dir + "/products.csv", 3)?:
        catalog[values[0]] = Product(code = values[0], name = values[1], category = values[2])
    Ok(catalog.give)

# Sends the lines of a file in parts, and gives their number.
def read_lines(dir: String, shop: Shop, index: i32, put: Sender[Lines]) -> Result[i32, FileError] =
    let file = File.open(dir + "/" + shop.file)?
    file.readLine()
    let lines: given Vec[String] = []
    let count = 0
    let part = 0
    for line in file:
        lines.mut.push(line)
        count = count + 1
        if lines.len() == batch_size:
            put.put({shop = index, part = part, first = count - lines.len(), lines = replace(lines.mut, [])})
            part = part + 1
    put.put({shop = index, part = part, first = count - lines.len(), lines = lines.give})
    file.close()?
    Ok(count)

# Cleaning

def clean_all(work: Receiver[Lines], shops: Vec[Shop], catalog: Map[String, Product], put: Sender[Batch]) -> () =
    for part in work:
        let shop = shops[part.shop]
        let sales: given Vec[Sale] = []
        let rejected: given Vec[Rejected] = []
        let number = part.first + 1
        for line in part.lines:
            number = number + 1
            match sale(line, shop, catalog):
            | Ok(sale) => sales.mut.push(sale)
            | Err(reason) => rejected.mut.push({file = shop.file, line = number, reason = reason})
        put.put({shop = part.shop, part = part.part, sales = sales.give, rejected = rejected.give})

# Batches arrive in any order, and the result should not depend on that.
def in_order(batches: Receiver[Batch]) -> Vec[Batch] =
    let all = collect(batches)
    all.mut.sortBy(fn(batch) => (batch.shop, batch.part))
    all

def by_shop(batches: Vec[Batch], shops: i32) -> Vec[Vec[Batch]] =
    let found: given Vec[Vec[Batch]] = collect(range(0, shops)).map(fn(_) => [])
    for batch in batches: found[batch.shop].mut.push(batch.share)
    found

# Results

# Order numbers are only unique in one shop. The first sale of each order counts.
def finish(batches: Vec[Batch]) -> Part =
    let report = Report.new()
    let seen: given Set[String] = Set.new()
    let clean: given Vec[String] = []
    let rejected: given Vec[String] = []
    let doubles = 0
    for batch in batches:
        for sale in batch.sales:
            if seen.mut.add(sale.order):
                report.mut.count(sale)
                clean.mut.push(clean_row(sale))
            else: doubles = doubles + 1
        for r in batch.rejected: rejected.mut.push(row([r.file, r.line.toString(), r.reason.toString()]) + "\n")
    {
        report = report.give,
        clean = join(clean, ""),
        rejected = join(rejected, ""),
        sales = clean.len(),
        doubles = doubles,
        wrong = rejected.len(),
    }

def clean_row(sale: Sale) -> String =
    let product = sale.product
    let values = [sale.order, sale.date.toString(), sale.shop, product.category, product.name, sale.customer]
    row(values) + "," + sale.quantity.toString() + "," + money(sale.cents) + "\n"

def zip(a: Vec[A], b: Vec[B]) -> Vec[(A, B)] for A: type, B: type =
    collect(range(0, min(a.len(), b.len()))).map(fn(i) => (a[i].share, b[i].share))
