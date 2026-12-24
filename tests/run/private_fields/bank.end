export def type Account = {owner: String, private balance: i64, private log: Vec[String]}
export def Account.new(owner: String) -> Account = {owner = owner, balance = 0, log = []}
export def Account.deposit(self: mut Account, n: i64) -> () =
    self.balance = self.balance + n
    self.log.mut.push("+" + n.toString())
export def Account.balance(self: Account) -> i64 = self.balance
export def Account.history(self: Account) -> ref[self] Vec[String] = self.log
