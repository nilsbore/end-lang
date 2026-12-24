# The tree of what is on the screen. It stays there, and only what changed is touched. A real one would have a
# window here, and would only draw these parts again.
from state import Ui
from view import View, Row

# What is shown, without any functions
export def type Look =
    | Label(String)
    | Press(String)
    | Input(String, String)
    | Check(String, bool)
    | Group(bool)

# How to find out again what a node shows
def type Live =
    | Fixed
    | LiveText(() -> String)
    | LiveInput(String, () -> String)
    | LiveCheck(String, () -> bool)
    | LiveChoice(() -> bool, () -> View, () -> View)
    | LiveRows(() -> Vec[Row])

def type Node = {
    look: Look,
    live: Live,
    reads: Set[i32],
    children: Vec[i32],
    # What a node shows now: the keys of rows, or which one of two views
    keys: Vec[String],
    action: () -> (),
    enter: (String) -> (),
    # Released when the node is removed
    kept: Option[Cleanup],
}

# How much work there was
export def type Work = {computed: i32, made: i32, changed: i32, moved: i32, removed: i32}
def no_work: Work = {computed = 0, made = 0, changed = 0, moved = 0, removed = 0}
def ToString^Work.toString(self: Work) -> String =
    "computed " + self.computed.toString() + ", made " + self.made.toString() + ", changed " + self.changed.toString()
        + ", moved " + self.moved.toString() + ", removed " + self.removed.toString()

export def type Screen = {private ui: Ui, private nodes: Map[i32, Node], private root: i32, private work: Work}

export def Screen.new(ui: Ui, view: View) -> Screen =
    let screen: given Screen = {ui = ui, nodes = Map.new(), root = 0, work = no_work}
    screen.root = screen.mut.mount(view)
    screen

# The work since the last time.
export def Screen.takeWork(self: mut Screen) -> Work = replace(self.work.mut, no_work)

# Compute what is outdated, until nothing is.
export def Screen.refresh(self: mut Screen) -> () =
    let outdated: given Vec[i32] = self.ui.takeOutdated()
    while !outdated.isEmpty():
        # Something further out could have removed it in the meantime
        for id in outdated:
            if self.nodes.contains(id): self.mut.compute(id)
        outdated = self.ui.takeOutdated()

def Screen.mount(self: mut Screen, view: View) -> i32 =
    let id = self.ui.newId()
    let children: given Vec[i32] = []
    let action: () -> () = fn() => ()
    let enter: (String) -> () = fn(_) => ()
    let kept: Option[Cleanup] = None
    let (look, live): (Look, Live) = match view:
        | Text(value) => (Label(""), LiveText(value))
        | Button(label, pressed) =>
            action = pressed
            (Press(label), Fixed)
        | Field(label, value) =>
            enter = fn(text) => value.change(fn(old) => old = text)
            (Input(label, ""), LiveInput(label, value.get))
        | Toggle(label, value) =>
            action = fn() => value.change(fn(on) => on = !on)
            (Check(label, false), LiveCheck(label, value.get))
        | Stack(is_row, views) =>
            for view in views: children.mut.push(self.mut.mount(view))
            (Group(is_row), Fixed)
        | Choice(test, yes, no) => (Group(false), LiveChoice(test, yes, no))
        | Rows(rows) => (Group(false), LiveRows(rows))
        | Keeping(cleanup, view) =>
            kept = Some(cleanup)
            children.mut.push(self.mut.mount(view))
            (Group(false), Fixed)
    self.nodes[id] = {look = look, live = live, reads = Set.new(), children = children.give, keys = [], action = action, enter = enter, kept = kept}
    self.work.made = self.work.made + 1
    self.mut.compute(id)
    id

def Screen.unmount(self: mut Screen, id: i32) -> () =
    match self.nodes.mut.remove(id):
    | Some(node) =>
        self.ui.forget(id, node.reads, Set.new())
        for child in node.children: self.mut.unmount(child)
        self.work.removed = self.work.removed + 1
    | None => ()

def Screen.compute(self: mut Screen, id: i32) -> () = match self.nodes[id].live:
    | Fixed => ()
    | LiveText(value) => self.mut.look(id, Label(self.mut.watch(id, value)))
    | LiveInput(label, value) => self.mut.look(id, Input(label, self.mut.watch(id, value)))
    | LiveCheck(label, value) => self.mut.look(id, Check(label, self.mut.watch(id, value)))
    | LiveChoice(test, yes, no) =>
        let answer = self.mut.watch(id, test)
        self.mut.rows(id, [Row(key = answer.toString(), make = if answer: yes else: no)])
    | LiveRows(rows) => self.mut.rows(id, self.mut.watch(id, rows))

# Compute a part of a node, and remember what it depends on.
def Screen.watch(self: mut Screen, id: i32, compute: () -> T) -> T for T: type =
    let (value, reads) = self.ui.watch(id, self.nodes[id].reads, compute)
    self.nodes[id].reads = reads.give
    self.work.computed = self.work.computed + 1
    value

def Screen.look(self: mut Screen, id: i32, look: Look) -> () =
    if self.nodes[id].look != look:
        self.nodes[id].look = look
        self.work.changed = self.work.changed + 1

# Rows with a key that was there already keep their nodes, and everything in them.
def Screen.rows(self: mut Screen, id: i32, rows: Vec[Row]) -> () =
    let before = self.nodes[id].children.share
    let old: given Map[String, (i32, i32)] = Map.new()
    for (at, key) in collect(range(0, before.len())).zip(self.nodes[id].keys): old[key] = (at, before[at])
    let children: given Vec[i32] = []
    let kept: given Vec[i32] = []
    for row in rows:
        children.mut.push(match old.mut.remove(row.key):
            | Some((at, child)) =>
                kept.mut.push(at)
                child
            | None => self.mut.mount(row.make()))
    for (_, child) in old.values(): self.mut.unmount(child)
    self.work.moved = self.work.moved + kept.len() - in_order(kept)
    self.nodes[id].children = children.give
    self.nodes[id].keys = rows.map(fn(row) => row.key)

# How many can stay where they are, while the others move around them: the longest part in increasing order.
def in_order(positions: Vec[i32]) -> i32 =
    # The smallest end of such a part, for each length
    let ends: given Vec[i32] = []
    for at in positions:
        let (low, high) = (0, ends.len())
        while low < high:
            let middle = (low + high) / 2
            if ends[middle] < at: low = middle + 1
            else: high = middle
        if low == ends.len(): ends.mut.push(at)
        else: ends[low] = at
    ends.len()

def Equal^Look.equals(a: Look, b: Look) -> bool = match (a, b):
    | (Label(a), Label(b)) => a == b
    | (Press(a), Press(b)) => a == b
    | (Input(a, x), Input(b, y)) => a == b && x == y
    | (Check(a, x), Check(b, y)) => a == b && x == y
    | (Group(a), Group(b)) => a == b
    | _ => false

# What a user does. Everything that can be used has a number, from top to bottom.
export def Screen.press(self: Screen, number: i32) -> () = match self.usable(number):
    | Some(node) => node.action()
    | None => ()

export def Screen.enter(self: Screen, number: i32, text: String) -> () = match self.usable(number):
    | Some(node) => node.enter(text)
    | None => ()

def Screen.usable(self: Screen, number: i32) -> Option[ref[self] Node] =
    let ids: given Vec[i32] = []
    self.list_usable(self.root, ids.mut)
    if number < 1 || number > ids.len(): None
    else: self.nodes.get(ids[number - 1])

def Screen.list_usable(self: Screen, id: i32, found: mut Vec[i32]) -> () =
    match self.nodes[id].look:
    | Label(_) => ()
    | Group(_) => ()
    | _ => found.mut.push(id)
    for child in self.nodes[id].children: self.list_usable(child, found.mut)

def ToString^Screen.toString(self: Screen) -> String =
    let number = 0
    join(self.lines(self.root, number.mut), "\n")

def Screen.lines(self: Screen, id: i32, number: mut i32) -> Vec[String] =
    let node = self.nodes[id]
    match node.look:
    | Label(_) => ()
    | Group(_) => ()
    | _ => number = number + 1
    let tag = "[" + number.toString() + "] "
    match node.look:
    | Label(value) => [value]
    | Press(label) => [tag + "(" + label + ")"]
    | Input(label, value) => [tag + label + ": " + value + "_"]
    | Check(label, on) => [tag + (if on: "[x] " else: "[ ] ") + label]
    | Group(is_row) =>
        let parts = node.children.map(fn(child) => self.lines(child, number.mut))
        if is_row: [join(parts.flatten(), "  ")]
        else: parts.flatten()
