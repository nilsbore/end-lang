# An interface that is described once, and updates only what depends on a state that changed.
#
#     alg-lang run examples/gui             # then type a number to press something, or `2 text` to write something
#     alg-lang run examples/gui -- bench    # how much work changes are in a list with 10000 rows
#     alg-lang run examples/gui -- check    # makes random changes, and compares with a screen that is made anew
#
# There is no real window. The screen is printed after each command, with the work that it took.
from state import Ui, State, Message, Binding
from screen import Screen
from view import View, each, live, column, either, text, toggle, field
from todo import todoApp, Todo

def main() -> () =
    if args().contains("bench"): bench()
    elif args().contains("check"): check(2000)
    else: interactive()

def interactive() -> () =
    let (put, inbox) = channel()
    let ui = Ui.new(put)
    let screen = Screen.new(ui, todoApp(ui))
    show(screen.mut)
    # The keyboard is one of several things that send messages
    spawn(fn() => read_commands(put))
    for message in inbox:
        match message:
        | Changed => ()
        | Press(at) => screen.press(at)
        | Enter(at, text) => screen.enter(at, text)
        | Quit => return ()
        show(screen.mut)

def read_commands(put: Sender[Message]) -> () =
    let going = true
    while going:
        match readLine():
        | None => going = false
        | Some(line) =>
            let words = line.trim().split(" ")
            match words[0].toInt():
            | Some(at) =>
                if words.len() == 1: put.put(Press(i32(at)))
                else: put.put(Enter(i32(at), join(words.slice(1, words.len()), " ")))
            | None => if words[0] == "quit": going = false
            else: print("type a number, a number and a text, or quit")
    put.put(Quit)

def show(screen: mut Screen) -> () =
    screen.mut.refresh()
    let work = screen.mut.takeWork()
    # Most changes were taken care of before their message arrives
    if work.computed > 0:
        print(screen)
        print("    " + work.toString())

def bench() -> () =
    let (put, _) = channel()
    let ui = Ui.new(put)
    let size = 10000
    let todos = ui.state(collect(range(0, size)).map(fn(i) => Todo(id = i, title = "todo " + i.toString(), done = false)))
    let view = each(ui, todos.binding(), fn(todo) => todo.id.toString(), fn(todo) => live(fn() => todo.get().title))
    let screen = Screen.new(ui, view)
    print("make " + size.toString() + " rows: " + screen.mut.takeWork().toString())
    let change = fn(name: String, f: (mut Vec[Todo]) -> ()) =>
        let start = seconds()
        todos.change(f)
        screen.mut.refresh()
        print(name + ": " + screen.mut.takeWork().toString() + ", " + i32((seconds() - start) * 1000).toString() + " ms")
    change("change one title", fn(todos) => todos[5000].title = "new")
    change("change nothing that shows", fn(todos) => todos[5000].done = true)
    change("add one", fn(todos) => todos.mut.push({id = size, title = "last", done = false}))
    change("remove one", fn(todos) =>
        todos.mut.remove(0)
        ())
    change("move the last to the front", fn(todos) =>
        match todos.mut.pop():
        | Some(todo) => todos.mut.insert(0, todo)
        | None => ())
    change("turn the list around", fn(todos) => todos.mut.reverse())

def check(times: i32) -> () =
    let (put, _) = channel()
    let ui = Ui.new(put)
    let todos: State[Vec[Todo]] = ui.state([])
    let filter = ui.state("")
    let only_open = ui.state(false)
    let shown = Binding(
        get = fn() => todos.get().filter(fn(todo) => todo.title.contains(filter.get()) && !(todo.done && only_open.get())),
        change = todos.binding().change)
    let view = fn() -> View => column([
        field("filter", filter.binding()),
        toggle("only open", only_open.binding()),
        # Reads one state or the other
        live(fn() => if only_open.get(): "open" else: "filter " + filter.get()),
        either(fn() => shown.get().isEmpty(), fn() => text("nothing"), fn() =>
            each(ui, shown, fn(todo) => todo.id.toString(), fn(todo) => column([
                toggle(todo.get().id.toString(), todo.part(fn(todo) => todo.done, fn(todo, f) => f(todo.done.mut))),
                either(fn() => todo.get().done, fn() => text("done"), fn() => live(fn() => todo.get().title)),
            ])))])
    let screen = Screen.new(ui, view())
    let seed = u64(7)
    let random = fn(limit: i32) =>
        seed = (seed * 1103515245 + 12345) % 2147483648
        i32(seed / 65536) % limit
    for i in range(0, times):
        # Sometimes several changes at once
        for turn in range(0, 1 + random(3)):
            let (what, at) = (random(8), random(max(1, todos.get().len())))
            let words = ["", "a", "b", "ab"]
            let word = words[random(4)]
            if what < 2: todos.change(fn(todos) => todos.mut.insert(at, {id = i * 10 + turn, title = word, done = false}))
            elif what == 2: filter.set(word)
            elif what == 3: only_open.change(fn(on) => on = !on)
            elif what == 4: screen.press(2 + random(6))
            elif !todos.get().isEmpty(): todos.change(fn(todos) => match what:
                | 5 =>
                    todos.mut.remove(at)
                    ()
                | 6 => todos[at].title = word
                | _ => todos.mut.swap(at, 0))
        screen.mut.refresh()
        let anew = Screen.new(ui, view())
        if screen.toString() != anew.toString():
            panic("different after " + i.toString() + ":\n" + screen.toString() + "\n--- but anew\n" + anew.toString())
    print("the same after " + times.toString() + " changes, with " + todos.get().len().toString() + " rows at the end")
    print(screen.mut.takeWork())
