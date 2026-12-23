# Names that every module can use without importing them.
# A module's own definitions and imports take precedence over these.
# The compiler supplies the bodies that are `builtin`.

export def trait ToString for T: type = {
    toString: (T) -> String,
}

open ToString^bool
def toString(value: bool) -> String = builtin
close ToString^bool

open ToString^char
def toString(value: char) -> String = builtin
close ToString^char

open ToString^String
def toString(value: String) -> String = builtin
close ToString^String

open ToString^i8
def toString(value: i8) -> String = builtin
close ToString^i8

open ToString^i16
def toString(value: i16) -> String = builtin
close ToString^i16

open ToString^i32
def toString(value: i32) -> String = builtin
close ToString^i32

open ToString^i64
def toString(value: i64) -> String = builtin
close ToString^i64

open ToString^u8
def toString(value: u8) -> String = builtin
close ToString^u8

open ToString^u16
def toString(value: u16) -> String = builtin
close ToString^u16

open ToString^u32
def toString(value: u32) -> String = builtin
close ToString^u32

open ToString^u64
def toString(value: u64) -> String = builtin
close ToString^u64

open ToString^f32
def toString(value: f32) -> String = builtin
close ToString^f32

open ToString^f64
def toString(value: f64) -> String = builtin
close ToString^f64

export def print(value: ref T) -> () for T: ToString = printLine(value.toString())

def printLine(line: String) -> () = builtin

export def sqrt(value: f64) -> f64 = builtin

# The numbers from `start` up to, but not including, `end`.
export def type Range = {start: i32, end: i32}

export def range(start: i32, end: i32) -> Range = {start = start, end = end}

# Does nothing.
export def pass: () = ()
