# State that an interface depends on. Reading it while a part of a view is computed is remembered, so that only
# this part is computed again when the state changes.

# What the loop of a program waits for.
export def type Message =
    | Changed
    | Press(i32)
    | Enter(i32, String)
    | Quit

# Knows who reads what. All copies mean the same one.
export def type Ui = {private core: Mutex[Core]}

def type Core = {
    next: i32,
    # The part that is being computed, and what it has read so far
    current: i32,
    reads: Option[Set[i32]],
    # For each state, the parts that have read it
    readers: Map[i32, Set[i32]],
    # The parts that have to be computed again
    outdated: Set[i32],
    # Gets a message when something becomes outdated, possibly from another thread
    inbox: Sender[Message],
}

export def Ui.new(inbox: Sender[Message]) -> Ui =
    {core = Mutex.new(Core(next = 0, current = 0, reads = None, readers = Map.new(), outdated = Set.new(), inbox = inbox))}

export def Ui.newId(self: Ui) -> i32 = self.core.change(fn(core) =>
    core.next = core.next + 1
    core.next)

# A new state, which belongs to whoever has it.
export def Ui.state(self: Ui, initial: T) -> State[T] for T: type =
    {id = self.newId(), ui = self, value = Mutex.new(initial.give)}

# Compute part `reader`, and give what it depends on now. `before` is what it depended on until now.
export def Ui.watch(self: Ui, reader: i32, before: Set[i32], compute: () -> T) -> (T, Set[i32]) for T: type =
    self.core.change(fn(core) =>
        core.current = reader
        core.reads = Some(Set.new()))
    let value = compute()
    let reads = self.core.change(fn(core) => replace(core.reads.mut, None)).or(Set.new())
    self.forget(reader, before, reads)
    (value, reads)

# Part `reader` does not depend on these any more, except for those in `kept`.
export def Ui.forget(self: Ui, reader: i32, before: Set[i32], kept: Set[i32]) -> () =
    self.core.change(fn(core) =>
        for id in before:
            if !kept.contains(id):
                let readers = core.readers.mut.at(id, Set.new())
                readers.mut.remove(reader)
                # The state could be gone as well
                if readers.isEmpty():
                    core.readers.mut.remove(id)
                    ())

# What has to be computed again, oldest first. An outer part comes before those in it.
export def Ui.takeOutdated(self: Ui) -> Vec[i32] =
    let outdated = self.core.change(fn(core) => replace(core.outdated.mut, Set.new()))
    let sorted: given Vec[i32] = []
    for id in outdated: sorted.mut.push(id)
    sorted.mut.sort()
    sorted

export def type State for T: type = {private id: i32, private ui: Ui, private value: Mutex[T]}

export def State[T].get(self: State[T]) -> T for T: type =
    # Before the value is read. If another thread changes it from now on, the reader hears of it
    self.ui.core.change(fn(core) =>
        match core.reads.mut:
        | Some(reads) =>
            reads.mut.add(self.id)
            core.readers.mut.at(self.id, Set.new()).mut.add(core.current)
            ()
        | None => ())
    self.value.get()

# Nothing else can change it in between, also on other threads. Gives what `f` gives.
export def State[T].change(self: State[T], f: mut (mut T) -> U) -> U for T: type, U: type =
    let result = self.value.change(f)
    self.changed()
    result

# Nothing happens if it has this value already.
export def State[T].set(self: State[T], value: T) -> () for T: Equal =
    let is_new = self.value.change(fn(old) =>
        if old == value: false
        else:
            old = value.share
            true)
    if is_new: self.changed()

def State[T].changed(self: State[T]) -> () for T: type =
    self.ui.core.change(fn(core) =>
        let was_empty = core.outdated.isEmpty()
        match core.readers.get(self.id):
        | Some(readers) =>
            for reader in readers: core.outdated.mut.add(reader)
        | None => ()
        # One message is enough until somebody takes care of it
        if was_empty && !core.outdated.isEmpty(): core.inbox.put(Changed))

# Access to a state, or to a part of one, for a view that does not need to know where it is.
export def type Binding for T: type = {get: () -> T, change: ((mut T) -> ()) -> ()}

export def State[T].binding(self: State[T]) -> Binding[T] for T: type =
    {get = fn() => self.get(), change = fn(f) => self.change(f)}

export def Binding[T].part(self: Binding[T], get: (T) -> U, change: (mut T, (mut U) -> ()) -> ()) -> Binding[U]
    for T: type, U: type =
    {get = fn() => get(self.get()), change = fn(f) => self.change(fn(whole) => change(whole.mut, f))}
