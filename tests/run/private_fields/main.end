from bank import Account

def greet(x: {owner: String}) -> String = "hello " + x.owner

def main() -> () =
    let a: given Account = Account.new("al")
    a.mut.deposit(5)
    let before = a.share
    a.mut.deposit(7)
    a.owner = "bo"
    # The other fields are copied with it, although this module does not see them
    print((a.owner, a.balance()))
    print((before.owner, before.balance()))
    print(a.history())
    print(greet(a))
    let all = [a.give, before.give]
    print(all.map(fn(x) => x.balance()))
