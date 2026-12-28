import Std.Data.HashSet
import Mir

/-- Checks what `dacapo build --emit-mir=DIR` has written. A directory has all modules of a program, and a file is a program of its own.
With `--outside`, it also says which functions are in none of the modules. Those have to keep their promise. -/
def main (args : List String) : IO UInt32 := do
  let mut mistakes := 0
  let mut functions := 0
  let mut outside : Std.HashSet String := {}
  for path in args.filter (· ≠ "--outside") do
    let files ← if ← System.FilePath.isDir path then
        pure ((← System.FilePath.walkDir path).filter (·.extension = some "mir")).toList
      else pure [(path : System.FilePath)]
    let mut modules := []
    for file in files do
      match Mir.Parse.module (← IO.FS.readFile file) with
      | .error message =>
        IO.eprintln s!"{file}: {message}"
        mistakes := mistakes + 1
      | .ok module =>
        functions := functions + module.functions.length
        modules := module :: modules
        for (symbol, message) in module.check do
          IO.eprintln s!"{file}: `{symbol}`: {message}"
          mistakes := mistakes + 1
    for (symbol, message) in Mir.link modules do
      IO.eprintln s!"{path}: `{symbol}`: {message}"
      mistakes := mistakes + 1
    for module in modules do
      for (symbol, _) in module.signatures do
        if (Mir.definer modules symbol).isNone then outside := outside.insert symbol
  if args.contains "--outside" then
    for symbol in outside.toList.mergeSort do IO.println symbol
  IO.println s!"{functions} functions, {mistakes} mistakes"
  pure (if mistakes = 0 then 0 else 1)
