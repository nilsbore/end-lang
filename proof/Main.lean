import Mir

/-- Checks the files that `dacapo build --emit-mir=DIR` has written. -/
def main (args : List String) : IO UInt32 := do
  let mut mistakes := 0
  let mut functions := 0
  let mut proven := 0
  for path in args do
    match Mir.Parse.module (← IO.FS.readFile path) with
    | .error message =>
      IO.eprintln s!"{path}: {message}"
      mistakes := mistakes + 1
    | .ok module =>
      functions := functions + module.functions.length
      proven := proven + (module.functions.filter fun f => (module.context f).isCovered).length
      for (symbol, message) in module.check do
        IO.eprintln s!"{path}: `{symbol}`: {message}"
        mistakes := mistakes + 1
  IO.println s!"{functions} functions, {mistakes} mistakes. {proven} only use the part of the language that the proof is about"
  pure (if mistakes = 0 then 0 else 1)
