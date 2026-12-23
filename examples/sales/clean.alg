# Turns rows of text into sales, or says what is wrong with them.
from csv import fields, BadQuotes

export def type Date = {year: i32, month: i32, day: i32}
export def type Product = {code: String, name: String, category: String}
export def type Shop = {name: String, file: String, rate: i64}

# Money is in cents, since `f64` cannot represent all of them
export def type Sale = {
    order: String,
    date: Date,
    shop: String,
    product: Product,
    customer: String,
    quantity: i32,
    cents: i64,
}

# What can be wrong with a row. Each of them knows what to tell the shop
export def type WrongColumns = {found: i32}
export def type Missing = {column: String}
export def type Invalid = {column: String, text: String}
export def type UnknownProduct = {code: String}
export def type Problem = BadQuotes | WrongColumns | Missing | Invalid | UnknownProduct

def ToString^WrongColumns.toString(self: WrongColumns) -> String = "expected 6 columns, found " + self.found.toString()
def ToString^Missing.toString(self: Missing) -> String = self.column + " is missing"
def ToString^Invalid.toString(self: Invalid) -> String = self.column + " is invalid: " + self.text
def ToString^UnknownProduct.toString(self: UnknownProduct) -> String = "unknown product " + self.code

def ToString^Date.toString(self: Date) -> String = join([self.year.toString(), two(self.month), two(self.day)], "-")
def Order^Date.compare(a: Date, b: Date) -> i32 = (a.year, a.month, a.day).compare((b.year, b.month, b.day))

export def two(n: i32) -> String = if n < 10: "0" + n.toString()
else: n.toString()

# `order,date,product,customer,quantity,price`
export def sale(line: String, shop: Shop, catalog: Map[String, Product]) -> Result[Sale, Problem] =
    let columns = fields(line)?
    if columns.len() != 6: return Err(WrongColumns(found = columns.len()))
    let code = upper(required(columns[2], "product")?)
    let product = catalog.get(code).okOr(UnknownProduct(code = code))?
    let quantity = quantity_of(columns[4])?
    let cents = cents_of(columns[5])?
    Ok({
        order = required(columns[0], "order")?,
        date = date_of(columns[1])?,
        shop = shop.name,
        product = product,
        customer = customer_of(columns[3]),
        quantity = quantity,
        cents = cents * i64(quantity) * shop.rate / 10000,
    })

def required(text: String, column: String) -> Result[String, Missing] =
    if is_empty(text): Err({column = column})
    else: Ok(text)

# Different systems have different ways to say nothing
def is_empty(text: String) -> bool = ["", "-", "n/a", "NULL"].contains(text)

# Not everybody has an account
def customer_of(text: String) -> String =
    if is_empty(text): "(guest)"
    else: join(text.split(" ").filter(fn(part) => !part.isEmpty()), " ")

def quantity_of(text: String) -> Result[i32, Missing | Invalid] =
    match required(text, "quantity")?.toInt():
    | Some(n) =>
        if n < 1 || n > 10000: Err(Invalid(column = "quantity", text = text))
        else: Ok(i32(n))
    | None => Err(Invalid(column = "quantity", text = text))

# `1234.5`, `EUR 1,234.50` or `12.50 EUR`
export def cents_of(text: String) -> Result[i64, Missing | Invalid] =
    let invalid = Invalid(column = "price", text = text)
    let digits = without(without(required(text, "price")?, "EUR"), ",").trim()
    let parts = digits.split(".")
    if parts.len() > 2 || digits.startsWith("-"): return Err(invalid)
    let whole = parts[0].toInt().okOr(invalid)?
    if parts.len() == 1: return Ok(whole * 100)
    let fraction = parts[1].toInt().okOr(invalid)?
    let places = parts[1].len()
    if places == 1: Ok(whole * 100 + fraction * 10)
    elif places == 2: Ok(whole * 100 + fraction)
    else: Err(invalid)

# `2024-03-05`, `05.03.2024` or `3/5/2024`
export def date_of(text: String) -> Result[Date, Missing | Invalid] =
    let invalid = Invalid(column = "date", text = text)
    let given_as = required(text, "date")?
    let (year, month, day) = if given_as.contains("-"): order_of(given_as.split("-"), 0, 1, 2).okOr(invalid)?
    elif given_as.contains("."): order_of(given_as.split("."), 2, 1, 0).okOr(invalid)?
    else: order_of(given_as.split("/"), 2, 0, 1).okOr(invalid)?
    if year < 1990 || year > 2100 || month < 1 || month > 12 || day < 1 || day > days_in(year, month): return Err(invalid)
    Ok({year = year, month = month, day = day})

def order_of(parts: Vec[String], year: i32, month: i32, day: i32) -> Option[(i32, i32, i32)] =
    if parts.len() != 3: return None
    Some((number(parts[year])?, number(parts[month])?, number(parts[day])?))

def number(text: String) -> Option[i32] = match text.toInt():
    | Some(n) => if n >= 0 && n < 10000: Some(i32(n))
    else: None
    | None => None

def days_in(year: i32, month: i32) -> i32 =
    let is_leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
    if month == 2: if is_leap: 29
    else: 28
    elif [4, 6, 9, 11].contains(month): 30
    else: 31

def without(text: String, part: String) -> String = join(text.split(part), "")

def upper(text: String) -> String = fromChars(text.chars().map(fn(c) =>
    if c >= 'a' && c <= 'z': char(u32(c) - 32)
    else: c))
