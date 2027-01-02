# Goes through a program line by line, also in the library, and looks at all variables at each of them. Memory that was released has something else in it
# (`MALLOC_PERTURB_`), so whatever looks at that fails, or finds a strange length.

import os


def variables(frame):
    block = frame.block()
    while block is not None:
        for symbol in block:
            if symbol.is_variable or symbol.is_argument:
                yield symbol
        if block.function is not None:
            return
        block = block.superblock


def look(printer):
    global seen
    try:
        frame = gdb.selected_frame()
    except gdb.error:
        # It ends right now.
        return
    symtab = frame.find_sal().symtab
    if symtab is None or not symtab.filename.endswith(".end"):
        return
    for symbol in variables(frame):
        value = symbol.value(frame)
        found = printer(value)
        # Numbers, which are always there
        if found is None:
            continue
        seen += 1
        found = found.value
        if found.is_missing() or found.is_nowhere() or found.kind == "union" and found.names() == ["stored"]:
            continue
        text = show(found)
        if NOTHING in text or "\ufffd" in text:
            print("WRONG: `%s` in %s, line %d of %s: %s" % (symbol.name, frame.name(), frame.find_sal().line, symtab.filename, text))


seen = 0
steps = 0
printer = next(found for found in gdb.pretty_printers if getattr(found, "__name__", "") == "end")
gdb.execute("set pagination off")
gdb.execute("set environment MALLOC_PERTURB_ 165")
gdb.execute("break main")
gdb.execute("run > /dev/null 2>&1 < /dev/null")
most = int(os.environ.get("DEBUG_STEPS", "1000"))
while steps < most and gdb.selected_inferior().threads():
    look(printer)
    try:
        gdb.execute("step", to_string=True)
    except gdb.error:
        break
    steps += 1
print("looked at %d values in %d steps" % (seen, steps))
