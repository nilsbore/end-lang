# Shows values of End in `gdb` and `lldb` as they look in the program, and stops where a program fails.
#
# `dacapo debug` does that by itself. Otherwise, `dacapo debug --script` says where this file is:
#
#     gdb -x debugger.py --args program
#     lldb -O "command script import debugger.py" -- program
#
# `debug.rs` decides what types look like. Only what the compiler makes has pointers or unions, which tells it apart from types of the program:
#
#     String, Vec[T], ...   a structure with a pointer `inside`, to a `text of ...`, `list of ...`, `box of ...`, `function of ...` or `handle of ...`
#     Option[T], A | B      a union with a `case`, and the values of each
#     a variable of a generator that waits   a union with only `stored`, an `Option`
#     (A, B)                a structure with `_0` and `_1`

import json

MOST_ITEMS = 100
MOST_BYTES = 1000
DEEPEST = 8
NOTHING = "<no value here>"


class Missing(Exception):
    """There is no value, or it cannot be read."""


def is_end(value):
    return value.kind in ("struct", "union", "array")


def show(value, depth=0):
    """A value as End writes it. `value` is a `GdbValue` or an `LldbValue`."""
    try:
        # Only a variable can have no value at all. Looking that up takes long.
        return NOTHING if depth == 0 and value.is_nowhere() else shown(value, depth)
    except Missing:
        return NOTHING


def shown(value, depth):
    if value.is_missing():
        raise Missing()
    if value.kind not in ("struct", "union", "array"):
        return value.plain()
    if depth > DEEPEST:
        return "..."
    if value.kind == "array":
        return listed(value, value.length(), depth)
    names = value.names()
    name = value.type_name()
    if value.kind == "union":
        if names == ["stored"]:
            inside = value.field("stored")
            return shown(inside.field("Some").field("_0"), depth) if inside.field("case").plain() == "Some" else NOTHING
        return shown_case(value, name, depth)
    if names == ["inside"]:
        return shown_inside(value, name, depth)
    return shown_fields(value, name, names, depth)


def shown_case(value, name, depth):
    case = value.field("case").plain()
    if case not in value.names():
        return case
    parts = value.field(case)
    # An `A | B` is one of them, which says itself what it is.
    if is_several(name):
        return shown(parts.field("_0"), depth)
    return case + "(" + ", ".join(show(parts.field(part), depth + 1) for part in parts.names()) + ")"


def is_several(name):
    """Whether a type is an `A | B`, and does not only have one in its brackets."""
    depth = 0
    for index, c in enumerate(name):
        depth += (c in "([") - (c in ")]")
        if depth == 0 and name.startswith(" | ", index):
            return True
    return False


def shown_inside(value, name, depth):
    inside = value.field("inside").target()
    if inside.is_missing():
        raise Missing()
    kind = inside.type_name().split(" ")[0]
    if kind == "text":
        length = inside.field("length").number()
        data = inside.field("bytes").memory(min(length, MOST_BYTES))
        text = json.dumps(data.decode("utf-8", "ignore" if length > MOST_BYTES else "replace"), ensure_ascii=False)
        return text + ("..." if length > MOST_BYTES else "")
    if kind == "list":
        return listed(inside.field("elements"), inside.field("length").number(), depth)
    if kind == "box":
        # What is in there has the same name, with a mark.
        contents = inside.field("value")
        return shown_case(contents, name, depth) if contents.kind == "union" else shown_fields(contents, name, contents.names(), depth)
    return "<" + name + ">"


def listed(items, length, depth):
    if length < 0:
        raise Missing()
    found = [show(items.item(index), depth + 1) for index in range(min(length, MOST_ITEMS))]
    if length > MOST_ITEMS:
        found.append("... %d more" % (length - MOST_ITEMS))
    return "[" + ", ".join(found) + "]"


def elements(value):
    """Those of a `Vec`, and how many there are."""
    inside = value.field("inside").target()
    if inside.is_missing():
        raise Missing()
    return inside.field("elements"), inside.field("length").number()


def shown_fields(value, name, names, depth):
    plain = name.split("[")[0]
    if plain == "Map" and "allKeys" in names and "kept" in names:
        keys, length = elements(value.field("allKeys"))
        values, others = elements(value.field("kept").field("allValues"))
        # There is a moment when a new key has no value yet.
        length = min(length, others)
        pairs = [show(keys.item(index), depth + 1) + ": " + show(values.item(index), depth + 1) for index in range(min(length, MOST_ITEMS))]
        return "{" + ", ".join(pairs + (["... %d more" % (length - MOST_ITEMS)] if length > MOST_ITEMS else [])) + "}"
    if plain == "Set" and names == ["map"]:
        keys, length = elements(value.field("map").field("allKeys"))
        return "{" + listed(keys, length, depth)[1:-1] + "}"
    if plain == "Slice" and "whole" in names:
        items, others = elements(value.field("whole"))
        start = value.field("start").number()
        # While `list[a..b].mut` is in use, the list can be somewhere else for a moment.
        return listed(Later(items, start), min(value.field("length").number(), max(others - start, 0)), depth)
    if name.startswith("fn#"):
        return "<function>"
    # There is nothing in `()`.
    if all(part[:1] == "_" and part[1:].isdigit() for part in names) and name[:1] == "(":
        items = [show(value.field(part), depth + 1) for part in names]
        return "(" + ", ".join(items) + (",)" if len(items) == 1 else ")")
    fields = ", ".join(part + " = " + show(value.field(part), depth + 1) for part in names)
    # A record without a name
    if not (plain[:1].isalpha() or plain[:1] == "_"):
        return "{" + fields + "}"
    # Without the module that it is from
    return plain.split(".")[-1] + "(" + fields + ")"


class Later:
    """Elements that start further behind."""

    def __init__(self, items, start):
        self.items, self.start = items, start

    def item(self, index):
        return self.items.item(self.start + index)


def character(code):
    return "'" + json.dumps(chr(code), ensure_ascii=False)[1:-1].replace('\\"', '"').replace("'", "\\'") + "'" if code < 0x110000 else NOTHING


# For gdb


def for_gdb(gdb):
    kinds = {
        gdb.TYPE_CODE_STRUCT: "struct",
        gdb.TYPE_CODE_UNION: "union",
        gdb.TYPE_CODE_ARRAY: "array",
        gdb.TYPE_CODE_BOOL: "bool",
        gdb.TYPE_CODE_CHAR: "char",
    }

    known = {}

    def nowhere():
        """Where variables are that have no value. It takes long to find, and stays the same while a program runs."""
        process = gdb.selected_inferior().pid
        if process not in known:
            try:
                known[process] = int(gdb.parse_and_eval("(long)&end_nowhere"))
            except gdb.error:
                return 0
        return known[process]

    class GdbValue:
        def __init__(self, value):
            self.value = value
            self.type = value.type.strip_typedefs()
            self.kind = kinds.get(self.type.code, "other")

        def read(self, work):
            try:
                return work()
            except (gdb.error, RuntimeError, ValueError):
                raise Missing()

        def is_missing(self):
            return self.read(lambda: self.value.is_optimized_out or self.value.address is not None and int(self.value.address) == 0)

        def is_nowhere(self):
            return self.read(lambda: self.value.address is not None and int(self.value.address) == nowhere())

        def type_name(self):
            return self.type.name or ""

        def names(self):
            return [field.name for field in self.type.fields()]

        def field(self, name):
            fields = [field for field in self.type.fields() if field.name == name]
            return GdbValue(self.read(lambda: self.value[fields[0]]))

        def target(self):
            return GdbValue(self.read(lambda: self.value.dereference()))

        def length(self):
            return self.type.range()[1] + 1

        def item(self, index):
            element = self.type.target()
            if element.sizeof == 0:
                # Such as a list of `()`, where all of them are at the same place
                return GdbValue(self.read(lambda: self.value.address.cast(element.pointer()).dereference()))
            return GdbValue(self.read(lambda: self.value[index]))

        def number(self):
            return self.read(lambda: int(self.value))

        def memory(self, count):
            return self.read(lambda: bytes(gdb.selected_inferior().read_memory(int(self.value), count)) if count > 0 else b"")

        def plain(self):
            if self.kind == "bool":
                return "true" if self.number() else "false"
            if self.kind == "char" and self.type.sizeof == 4:
                return character(self.number())
            return self.read(lambda: self.value.format_string(symbols=False))

    def is_in_end():
        """Whether the selected function is one of End. Values of C look as always elsewhere."""
        try:
            symtab = gdb.selected_frame().find_sal().symtab
            return symtab is not None and symtab.filename.endswith(".end")
        except gdb.error:
            return False

    class Printer:
        def __init__(self, value):
            self.value = value

        def to_string(self):
            text = show(self.value)
            try:
                text.encode(gdb.host_charset() if hasattr(gdb, "host_charset") else "ascii")
                return text
            except (UnicodeEncodeError, LookupError):
                # This terminal does not know all characters.
                return text.encode("ascii", "backslashreplace").decode()

    def printer(value):
        found = GdbValue(value)
        is_char = found.kind == "char" and found.type.sizeof == 4
        return Printer(found) if (is_end(found) or is_char) and is_in_end() else None

    printer.__name__ = "end"
    gdb.pretty_printers.append(printer)

    class Failure(gdb.Breakpoint):
        """Shows the line of the program that has failed, and not the library that stops it."""

        def __init__(self):
            super().__init__("end_has_failed", internal=True)
            self.silent = True

    failure = Failure()

    def on_stop(event):
        if not isinstance(event, gdb.BreakpointEvent) or failure not in event.breakpoints:
            return
        frame = gdb.selected_frame()
        while frame is not None:
            symtab = frame.find_sal().symtab
            if symtab is not None and symtab.filename.endswith(".end"):
                frame.select()
                gdb.execute("frame")
                return
            frame = frame.older()

    gdb.events.stop.connect(on_stop)
    def on_break(breakpoint):
        # What the system calls has the same name as the `main` of the program.
        if breakpoint.location == "main" and len(getattr(breakpoint, "locations", [])) > 1:
            for location in breakpoint.locations:
                if location.enabled and not (location.fullname or "").endswith(".end"):
                    location.enabled = False

    gdb.events.breakpoint_created.connect(on_break)
    gdb.events.breakpoint_modified.connect(on_break)
    # Arguments that are more than a number are interesting too.
    gdb.execute("set print frame-arguments all")
    gdb.execute("set breakpoint pending on")


# For lldb


def lldb_value(lldb, value):
    kinds = {
        lldb.eTypeClassStruct: "struct",
        lldb.eTypeClassUnion: "union",
        lldb.eTypeClassArray: "array",
    }

    class LldbValue:
        def __init__(self, value):
            # What the program has, and not how this script shows it.
            self.value = value.GetNonSyntheticValue()
            self.type = self.value.GetType().GetCanonicalType()
            self.kind = kinds.get(self.type.GetTypeClass(), "other")

        def is_missing(self):
            return not self.value.IsValid() or self.value.GetLoadAddress() == 0

        def is_nowhere(self):
            target = self.value.GetTarget()
            symbols = [found.GetSymbol().GetStartAddress().GetLoadAddress(target) for found in target.FindSymbols("end_nowhere")]
            return self.value.GetLoadAddress() in symbols

        def type_name(self):
            return (self.type.GetName() or "").removeprefix("struct ").removeprefix("union ")

        def names(self):
            return [self.type.GetFieldAtIndex(index).GetName() for index in range(self.type.GetNumberOfFields())]

        def field(self, name):
            return LldbValue(self.value.GetChildAtIndex(self.names().index(name)))

        def target(self):
            return LldbValue(self.value.Dereference())

        def length(self):
            return self.value.GetNumChildren()

        def item(self, index):
            # There is no number of elements in the type of those in a `Vec`.
            element = self.type.GetArrayElementType()
            return LldbValue(self.value.CreateValueFromAddress("[%d]" % index, self.value.GetLoadAddress() + index * element.GetByteSize(), element))

        def number(self):
            error = lldb.SBError()
            found = self.value.GetValueAsSigned(error)
            if error.Fail():
                raise Missing()
            return found

        def memory(self, count):
            error = lldb.SBError()
            found = self.value.GetProcess().ReadMemory(self.value.GetValueAsUnsigned(), count, error) if count > 0 else b""
            if error.Fail():
                raise Missing()
            return found

        def plain(self):
            if is_lldb_char(self.type):
                return character(self.number())
            found = self.value.GetValue()
            if found is None:
                raise Missing()
            return found

    return LldbValue(value)


def is_lldb_char(found):
    """In C, it has another name."""
    return found.GetName() in ("char", "char32_t") and found.GetByteSize() == 4


def lldb_summary(value, _):
    import lldb

    return show(lldb_value(lldb, value))


def lldb_is_end(found, _):
    import lldb

    found = found.GetCanonicalType()
    if found.GetTypeClass() == lldb.eTypeClassBuiltin:
        return is_lldb_char(found)
    return found.GetTypeClass() in (lldb.eTypeClassStruct, lldb.eTypeClassUnion, lldb.eTypeClassArray)


def lldb_has_parts(found, _):
    """Whether what belongs to a value is somewhere else in there, so that an editor cannot just show its fields."""
    import lldb

    found = found.GetCanonicalType()
    names = [found.GetFieldAtIndex(index).GetName() for index in range(found.GetNumberOfFields())]
    if found.GetTypeClass() == lldb.eTypeClassStruct:
        return names == ["inside"]
    return found.GetTypeClass() == lldb.eTypeClassUnion and names[:1] in (["case"], ["stored"])


class LldbParts:
    """The elements of a list, or the fields and values of what is in a box or an enum. Editors show them in a tree."""

    def __init__(self, value, _):
        self.value = value
        self.update()

    def update(self):
        import lldb

        self.found = []
        self.list, self.count = None, 0
        try:
            value = lldb_value(lldb, self.value)
            if not value.is_missing() and not value.is_nowhere():
                self.look(value)
        except Missing:
            pass
        return False

    def look(self, value):
        names = value.names()
        if value.kind == "union":
            if names == ["stored"]:
                inside = value.field("stored")
                if inside.field("case").plain() == "Some":
                    self.look(inside.field("Some").field("_0"))
                return
            case = value.field("case").plain()
            if case in names:
                parts = value.field(case)
                self.found = [parts.field(name) for name in parts.names()]
            return
        if names != ["inside"]:
            self.found = [value.field(name) for name in names]
            return
        inside = value.field("inside").target()
        kind = inside.type_name().split(" ")[0]
        if inside.is_missing():
            return
        if kind == "list":
            self.list, self.count = inside.field("elements"), max(inside.field("length").number(), 0)
        elif kind == "box":
            self.look(inside.field("value"))

    def num_children(self):
        return self.count if self.list else len(self.found)

    def get_child_index(self, name):
        if name.startswith("["):
            return int(name[1:-1])
        names = [found.value.GetName() for found in self.found]
        return names.index(name) if name in names else -1

    def get_child_at_index(self, index):
        if self.list:
            return self.list.item(index).value if 0 <= index < self.count else None
        return self.found[index].value if 0 <= index < len(self.found) else None

    def has_children(self):
        return self.num_children() > 0


class LldbFailure:
    """Shows the line of the program that has failed, and not the library that stops it."""

    def __init__(self, target, extra_args, _):
        pass

    def handle_stop(self, context, stream):
        import lldb

        thread = context.GetThread()
        first = thread.GetFrameAtIndex(0)
        # What the system calls has the same name as the `main` of the program.
        if first.GetFunctionName() == "main" and not first.GetLineEntry().IsValid() and thread.GetStopReason() == lldb.eStopReasonBreakpoint:
            return False
        if first.GetFunctionName() == "end_has_failed":
            for frame in thread:
                if (frame.GetLineEntry().GetFileSpec().GetFilename() or "").endswith(".end"):
                    thread.SetSelectedFrame(frame.GetFrameID())
                    break
        return True


def __lldb_init_module(debugger, _):
    name = __name__
    for command in (
        "type summary add -w end -F %s.lldb_summary --recognizer-function %s.lldb_is_end" % (name, name),
        "type synthetic add -w end -l %s.LldbParts --recognizer-function %s.lldb_has_parts" % (name, name),
        "type category enable end",
        "breakpoint set --name end_has_failed",
        "target stop-hook add -P %s.LldbFailure" % name,
    ):
        debugger.HandleCommand(command)


try:
    import gdb
except ImportError:
    pass
else:
    if hasattr(gdb, "pretty_printers"):
        for_gdb(gdb)
