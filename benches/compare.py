#!/usr/bin/env python3
"""Compares two versions of the compiler: how long they take, and how fast the programs are that they make.

    benches/compare.py OLD NEW [ROUNDS]

OLD and NEW are the paths of `dacapo`. It gives the best of some rounds, which take turns, so that other work on the computer matters less.
"""
import os, subprocess, sys, tempfile, time

old, new = (os.path.abspath(path) for path in sys.argv[1:3])
rounds = int(sys.argv[3]) if len(sys.argv) > 3 else 5
here = os.path.dirname(os.path.abspath(__file__))
os.chdir(os.path.dirname(here))


def best(commands, rounds=rounds):
    """The shortest time of each command, in milliseconds."""
    times = [[] for _ in commands]
    for _ in range(rounds):
        for found, command in zip(times, commands):
            start = time.perf_counter()
            subprocess.run(command, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            found.append((time.perf_counter() - start) * 1000)
    return [min(found) for found in times]


def show(name, pair):
    print(f"{name:34} {pair[0]:9.1f} {pair[1]:9.1f} {(pair[1] / pair[0] - 1) * 100:+7.1f} %")


with tempfile.TemporaryDirectory() as directory:
    programs = [os.path.join(directory, name) for name in ("old", "new")]
    print(f"{'':34} {'old':>9} {'new':>9}")
    print("Run time of programs, with --release (ms)")
    for name in sorted(os.listdir(here)):
        if name.endswith(".end"):
            for compiler, program in zip((old, new), programs):
                subprocess.run([compiler, "build", "--release", "-o", program, f"benches/{name}"], check=True, stdout=subprocess.DEVNULL)
            show("  " + name[:-4], best([[program] for program in programs]))
    examples = ["tests/run/hello.end", "examples/shop.end", "examples/site", "examples/backup"]
    for title, options in [
        ("Compiler without clang (ms)", []),
        ("Everything, unoptimized (ms)", ["--no-cache"]),
        ("Everything, with --release (ms)", ["--no-cache", "--release"]),
    ]:
        print(title)
        for example in examples:
            commands = [[compiler, "build", *options, "-o", program, example] for compiler, program in zip((old, new), programs)]
            # With `clang`, it takes long enough to be measured once.
            show("  " + example, best(commands, 1 if options else rounds))
            if options:
                sizes = [os.path.getsize(program) / 1024 for program in programs]
                print(f"{'    size of the program (KB)':34} {sizes[0]:9.0f} {sizes[1]:9.0f} {(sizes[1] / sizes[0] - 1) * 100:+7.1f} %")
