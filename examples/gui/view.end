# Descriptions of an interface. A view is made once, and its live parts are functions that read states.
from state import Ui, State, Binding

export def type View =
    | Text(() -> String)
    | Button(String, () -> ())
    | Field(String, Binding[String])
    | Toggle(String, Binding[bool])
    | Stack(bool, Vec[View])
    # One of two views, which is made when it is needed
    | Choice(() -> bool, () -> View, () -> View)
    | Rows(() -> Vec[Row])
    # A view with something that is only needed as long as the view is there
    | Keeping(Cleanup, View)

# A row of a list. The key says which one it is, wherever it moves to.
export def type Row = {key: String, make: () -> View}

export def text(value: String) -> View = Text(fn() => value)
export def live(value: () -> String) -> View = Text(value)
export def button(label: String, action: () -> ()) -> View = Button(label, action)
export def field(label: String, value: Binding[String]) -> View = Field(label, value)
export def toggle(label: String, value: Binding[bool]) -> View = Toggle(label, value)
export def column(views: given Vec[View]) -> View = Stack(false, views.give)
export def row(views: given Vec[View]) -> View = Stack(true, views.give)
export def nothing() -> View = Stack(true, [])
export def when(test: () -> bool, then: () -> View) -> View = Choice(test, then, fn() => nothing())
export def either(test: () -> bool, then: () -> View, otherwise: () -> View) -> View = Choice(test, then, otherwise)

# For example, a timer that stops when the view is gone: `keep(every(1.0, fn() => ...), view)`
export def keep(cleanup: Cleanup, view: given View) -> View = Keeping(cleanup, view.give)

# A row for each item. Rows get a binding to their item, and stay the same while the key does. If an item
# changes, only the parts of its row that read it are computed again.
export def each(ui: Ui, items: Binding[Vec[T]], key: (T) -> String, show: (Binding[T]) -> View) -> View for T: Equal =
    let known: Mutex[Map[String, State[T]]] = Mutex.new(Map.new())
    Rows(fn() =>
        let now = items.get()
        known.change(fn(known) =>
            let kept: given Map[String, State[T]] = Map.new()
            let rows = now.map(fn(item) =>
                let name = key(item)
                if kept.contains(name): panic("two rows of a list have the key " + name)
                let state = match known.get(name):
                    | Some(state) => state
                    | None => ui.state(item.share)
                state.set(item.share)
                kept[name] = state
                let change = fn(f: (mut T) -> ()) => items.change(fn(items) =>
                    for item in items.mut:
                        if key(item) == name: f(item.mut))
                Row(key = name, make = fn() => show({get = fn() => state.get(), change = change})))
            known = kept.give
            rows))
