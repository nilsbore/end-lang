# An app, from small views that only know the state they need.
from state import Ui, State, Binding
from view import View, text, live, button, field, toggle, column, row, when, either, each, keep

export def type Todo = {id: i32, title: String, done: bool}
def Equal^Todo.equals(a: Todo, b: Todo) -> bool = a.id == b.id && a.title == b.title && a.done == b.done

# Has a state of its own, which lasts as long as the view is there
export def counter(ui: Ui, label: String) -> View =
    let count = ui.state(0)
    row([
        live(fn() => label + ": " + count.get().toString()),
        button("+", fn() => count.change(fn(n) => n = n + 1)),
        when(fn() => count.get() > 2, fn() => text("that is a lot")),
    ])

# Counts tenths of a second on its own, until it is not shown any more
export def stopwatch(ui: Ui) -> View =
    let tenths = ui.state(0)
    keep(every(0.1, fn() => tenths.change(fn(n) => n = n + 1)),
        live(fn() => "Time: " + (tenths.get() / 10).toString() + "." + (tenths.get() % 10).toString()))

# Changes a todo that belongs to somebody else
def todoRow(todo: Binding[Todo], remove: (i32) -> ()) -> View =
    row([
        toggle("done", todo.part(fn(todo) => todo.done, fn(todo, f) => f(todo.done.mut))),
        live(fn() => todo.get().title + (if todo.get().done: " (done)" else: "")),
        button("remove", fn() => remove(todo.get().id)),
    ])

export def todoApp(ui: Ui) -> View =
    let todos: State[Vec[Todo]] = ui.state([])
    let draft = ui.state("")
    let last = ui.state(0)
    let only_open = ui.state(false)
    let status = ui.state("ready")
    let timing = ui.state(false)

    # Can be called from several threads
    let append = fn(title: String) =>
        let id = last.change(fn(last) =>
            last = last + 1
            last)
        todos.change(fn(todos) => todos.mut.push({id = id, title = title, done = false}))
    let add = fn() =>
        let title = draft.get().trim()
        if !title.isEmpty():
            append(title)
            draft.set("")
    let remove = fn(id: i32) => todos.change(fn(todos) => todos = todos.filter(fn(todo) => todo.id != id))
    # On another thread. The interface goes on, and shows the result when it is there
    let load = fn() -> () =>
        status.set("loading")
        spawn(fn() =>
            let found = collect(range(1, 4)).map(fn(i) => "loaded " + i.toString())
            for title in found: append(title)
            status.set("loaded " + found.len().toString()))
    let shown = Binding(
        get = fn() => todos.get().filter(fn(todo) => !todo.done || !only_open.get()),
        change = todos.binding().change)

    column([
        live(fn() => "Todos (" + todos.get().filter(fn(todo) => !todo.done).len().toString() + " open), " + status.get()),
        row([field("new", draft.binding()), button("add", add), button("load", load)]),
        toggle("only open ones", only_open.binding()),
        either(fn() => todos.get().isEmpty(),
            fn() => text("Nothing to do"),
            fn() => each(ui, shown, fn(todo) => todo.id.toString(), fn(todo) => todoRow(todo, remove))),
        counter(ui, "Clicks"),
        toggle("stopwatch", timing.binding()),
        when(fn() => timing.get(), fn() => stopwatch(ui)),
    ])
