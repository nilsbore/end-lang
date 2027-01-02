import Mir.Syntax
import Std.Data.HashMap

/-!
Reads the text that `src/mir/text.rs` writes. Nothing here is proven, but everything that it does not expect is an error.
-/

namespace Mir.Parse

/-- Words are separated by spaces, but there can be spaces in quotes. -/
def words (line : String) : List String :=
  let rec go : List Char → List Char → Bool → List String → List String
    | [], word, _, found => (if word.isEmpty then found else String.ofList word.reverse :: found).reverse
    | '\\' :: c :: rest, word, true, found => go rest (c :: '\\' :: word) true found
    | '"' :: rest, word, quoted, found => go rest ('"' :: word) (!quoted) found
    | ' ' :: rest, word, false, found => go rest [] false (if word.isEmpty then found else String.ofList word.reverse :: found)
    | c :: rest, word, quoted, found => go rest (c :: word) quoted found
  go line.toList [] false []

abbrev Types := Std.HashMap String Nat
abbrev Read := Except String

def type (types : Types) (name : String) : Read Nat :=
  match types[name]? with
  | some id => pure id
  | none => throw s!"there is no type `{name}`"

def nat (word : String) : Read Nat := match word.toNat? with
  | some n => pure n
  | none => throw s!"`{word}` is no number"

/-- `%3_name`, or `%outside`. -/
def digits : List Char → List Char × List Char := List.span (·.isDigit)
def dropName (rest : List Char) : List Char := match rest with
  | '_' :: rest => rest.dropWhile fun c => c.isAlphanum || c = '_' || c.val > 127
  | rest => rest

def number (chars : List Char) : Read (Nat × List Char) := do
  let (found, rest) := digits chars
  if found.isEmpty then throw s!"there is no number in `{String.ofList chars}`"
  pure (← nat (String.ofList found), dropName rest)

/-- Up to the brace that closes. -/
def braces : Nat → List Char → List Char → List Char × List Char
  | 0, rest, found => (found.reverse, rest)
  | _, [], found => (found.reverse, [])
  | depth + 1, '{' :: rest, found => braces (depth + 2) rest ('{' :: found)
  | depth + 1, '}' :: rest, found => if depth = 0 then (found.reverse, rest) else braces depth rest ('}' :: found)
  | depth, c :: rest, found => braces depth rest (c :: found)
termination_by _ rest _ => rest.length

partial def steps (types : Types) (chars : List Char) : Read (List Step) := do
  match chars with
  | [] => pure []
  | '.' :: '*' :: rest => return .inside :: (← steps types rest)
  | '.' :: 'a' :: 's' :: ':' :: '{' :: rest =>
    let (name, rest) := braces 1 rest []
    return .part (← type types (String.ofList name)) :: (← steps types rest)
  | '[' :: '%' :: rest =>
    let (id, rest) ← number rest
    match rest with
    | ']' :: rest => return .element (.var id) :: (← steps types rest)
    | _ => throw "an index does not end"
  | '[' :: rest =>
    let (index, rest) := rest.span (· ≠ ']')
    match (String.ofList index).toInt? with
    | some index => return .element (.const index) :: (← steps types (rest.drop 1))
    | none => throw "this is no index"
  | '.' :: rest =>
    let (n, rest) ← number rest
    match rest with
    | ':' :: rest =>
      let (found, rest) := digits rest
      return .value n (← nat (String.ofList found)) :: (← steps types rest)
    | rest => return .field n :: (← steps types rest)
  | _ => throw s!"this is no place: `{String.ofList chars}`"

def place (types : Types) (word : String) : Read Place := do
  match word.toList with
  | '%' :: 'o' :: _ => pure ⟨none, []⟩
  | '%' :: rest =>
    let (id, rest) ← number rest
    pure ⟨some id, ← steps types rest⟩
  | _ => throw s!"`{word}` is no place"

def var (word : String) : Read Nat := do
  match word.toList with
  | '%' :: rest => return (← number rest).1
  | _ => throw s!"`{word}` is no variable"

def symbol (word : String) : Read String :=
  if word.startsWith "\"" && word.endsWith "\"" then
    let rec go : List Char → List Char
      | '\\' :: c :: rest => c :: go rest
      | c :: rest => c :: go rest
      | [] => []
    pure (String.ofList (go ((word.drop 1).dropEnd 1).toString.toList))
  else throw s!"`{word}` is no symbol"

/-- At each `separator`. -/
def splitAt (separator : String) (words : List String) : List (List String) :=
  if words.isEmpty then [] else
  let (last, all) := words.foldr (init := ([], [])) fun word (now, all) =>
    if word = separator then ([], now :: all) else (word :: now, all)
  last :: all

def param (types : Types) (words : List String) : Read Param := do
  let (kind, rest) ← match words with
    | "owned" :: rest => pure (Kind.owned, rest)
    | "borrowed" :: rest => pure (Kind.borrowed, rest)
    | "pointer" :: rest => pure (Kind.pointer, rest)
    | _ => throw s!"this is no parameter: {words}"
  match rest with
  | ["lent", ty] => return ⟨← type types ty, kind, true⟩
  | [ty] => return ⟨← type types ty, kind, false⟩
  | _ => throw s!"this is no parameter: {words}"

def signature (types : Types) (words : List String) : Read Signature := do
  let "(" :: rest := words | throw s!"this is no signature: {words}"
  let (params, rest) := rest.span (· ≠ ")")
  let params ← (splitAt "," params).mapM (param types)
  match rest with
  | [")", "->", "mut", ty] => return ⟨params, ← type types ty, true⟩
  | [")", "->", ty] => return ⟨params, ← type types ty, false⟩
  | _ => throw s!"this is no signature: {words}"

def fields (types : Types) (words : List String) : Read (List Field) :=
  (splitAt "," words).mapM fun
    | [_, offset, ty] => return ⟨← nat offset, ← type types ty⟩
    | words => throw s!"this is no field: {words}"

def typeLine (types : Types) (words : List String) : Read Ty := do
  let name :: kind :: size :: counted :: rest := words | throw s!"this is no type: {words}"
  let shape ← match kind, rest with
    | "plain", [llvm] => pure (Shape.plain llvm)
    | "text", [] => pure .text
    | "handle", [] => pure .handle
    | "function", rest => return ⟨name, ← nat size, counted = "counted", .func (← signature types rest)⟩
    | "box", [ty] => pure (.box (← type types ty))
    | "vec", [ty] => pure (.vec (← type types ty))
    | "array", [ty, count] => pure (.array (← type types ty) (← nat count))
    | "record", rest => pure (.record (← fields types rest))
    | "enum", tag :: rest =>
      let cases ← ((splitAt "|" rest).drop 1).mapM fun
        | _ :: number :: rest => match number.toInt? with
          | some number => return (⟨number, ← fields types rest⟩ : Case)
          | none => throw "a case has no number"
        | words => throw s!"this is no case: {words}"
      pure (.enum tag cases)
    | _, _ => throw s!"this is no type: {words}"
  pure ⟨name, ← nat size, counted = "counted", shape⟩

def constant (types : Types) (value ty : String) : Read (Constant × Nat) := do
  let kind := match value.toList with
    | '"' :: _ => .text
    | 'f' :: 'a' :: 'l' :: _ | 't' :: _ => .bool
    | 'f' :: _ => .float
    | 'c' :: _ => .char
    | _ => .int
  pure (kind, ← type types ty)

def operand (types : Types) : List String → Read Operand
  | ["copy", from_] => return .copy (← place types from_)
  | ["move", id] => return .move (← var id)
  | ["const", value, ty] => do
    let (kind, ty) ← constant types value ty
    pure (.const kind ty)
  | words => throw s!"this is no operand: {words}"

def input (types : Types) : List String → Read Input
  | ["read", from_] => return .read (← place types from_)
  | ["const", value, ty] => do
    let (kind, ty) ← constant types value ty
    pure (.const kind ty)
  | words => throw s!"this is no input: {words}"

def args (types : Types) (words : List String) : Read (List Arg) :=
  (splitAt "," words).mapM fun
    | "own" :: rest => return .own (← operand types rest)
    | "borrow" :: rest => return .borrow (← input types rest)
    | ["mut", to] => return .mut (← place types to)
    | ["lend", to] => return .lend (← place types to)
    | words => throw s!"this is no argument: {words}"

def value (types : Types) (words : List String) : Read Value := do
  let operands := fun rest => (splitAt "," rest).mapM (operand types)
  match words with
  | ["borrow", from_] => return .borrow (← place types from_)
  | ["address", from_] => return .address (← place types from_)
  | "widen" :: rest => return .widen (← operand types rest)
  | "boxed" :: rest => return .boxed (← operand types rest)
  | "negate" :: rest => return .negate (← input types rest)
  | "not" :: rest => return .not (← input types rest)
  | "convert" :: rest => return .convert (← input types rest)
  | ["length", from_] => return .length (← place types from_)
  | "binary" :: op :: rest =>
    let op ← match op with
      | "add" => pure (.arithmetic true)
      | "sub" | "mul" | "div" | "rem" | "and" | "or" | "xor" | "shl" | "shr"
      | "wrapping_add" | "wrapping_sub" | "wrapping_mul" => pure (.arithmetic false)
      | "eq" | "ne" | "lt" | "le" | "gt" | "ge"
      | "add_overflows" | "sub_overflows" | "mul_overflows" => pure Operator.comparison
      | _ => throw s!"there is no operator `{op}`"
    match splitAt "," rest with
    | [left, right] => return .binary op (← input types left) (← input types right)
    | _ => throw "an operator needs two values"
  | "record" :: rest => return .record (← operands rest)
  | "case" :: n :: rest => return .case (← nat n) (← operands rest)
  | "list" :: rest => return .list (← operands rest)
  | ["function", name] => return .func (← symbol name)
  | "closure" :: name :: rest => return .closure (← symbol name) (← args types rest)
  | "call" :: name :: rest => return .call (.func (← symbol name)) (← args types rest)
  | "panic" :: rest => return .call .panic (← args types rest)
  | "apply" :: rest => return .call .value (← args types rest)
  | words => return .use (← operand types words)

def op (types : Types) (words : List String) : Read Op := do
  match words with
  | "replace" :: to :: rest => return .replace (← place types to) (← operand types rest)
  | ["unique", at_] => return .unique (← place types at_)
  | ["release", id] => return .release (← var id)
  | id :: "=" :: rest => return .assign (← var id) (← value types rest)
  | _ => throw s!"this is no statement: {words}"

def ending (types : Types) : List String → Read (Option End)
  | ["goto", target] => return some (.goto (← nat target))
  | "branch" :: yes :: no :: rest => return some (.branch (← nat yes) (← nat no) (← input types rest))
  | "switch" :: yes :: no :: at_ :: cases =>
    return some (.switch (← nat yes) (← nat no) (← place types at_) (← cases.mapM nat))
  | ["return"] => pure (some .return)
  | ["unreachable"] => pure (some .unreachable)
  | ["stop"] => pure (some .stop)
  | _ => pure none

def fact (types : Types) (s : State) : List String → Read (Option State)
  | "holds" :: ids => return some { s with live := ← ids.mapM var }
  | "stale" :: ids => return some { s with stale := ← ids.mapM var }
  | ["loan", id, kind, from_] => do
    let kind ← match kind with
      | "like" => pure LoanKind.like
      | "at" => pure .at
      | "changes" => pure .changes
      | _ => throw s!"there is no loan `{kind}`"
    return some { s with loans := (← var id, ⟨kind, ← place types from_⟩) :: s.loans }
  | ["alone", at_] => return some { s with alone := (← place types at_) :: s.alone }
  | "case" :: at_ :: cases => return some { s with cases := (← place types at_, ← cases.mapM nat) :: s.cases }
  | _ => pure none

def block (types : Types) (lines : List (List String)) : Read Block := do
  let rec go (entry : State) (found : List Op) : List (List String) → Read Block
    | [] => throw "a block has no end"
    | words :: rest => do
      -- `case` is also the start of a value, but only after a `=`.
      if let some entry ← fact types entry words then go entry found rest
      else if let some last ← ending types words then
        if rest.isEmpty then pure ⟨entry, found.reverse, last⟩ else throw "something follows the end of a block"
      else go entry ((← op types words) :: found) rest
  go {} [] lines

/-- Lines up to the next one that starts with `word`. -/
def sections (word : String) (lines : List (List String)) : List (List (List String)) :=
  let (last, all) := lines.foldr (init := ([], [])) fun line (now, all) =>
    if line.head? = some word then ([], (line :: now) :: all) else (line :: now, all)
  last :: all

def function (types : Types) (lines : List (List String)) : Read Function := do
  let header :: blocks := sections "block" lines | throw "a function is empty"
  let ("function" :: name :: rest) :: header := header | throw "a function has no name"
  let mut captures := []
  let mut locals := []
  let mut found := none
  for line in header do
    match line with
    | "captures" :: ids => captures := ← ids.mapM var
    | "var" :: id :: rest =>
      if (← var id) ≠ locals.length then throw "the variables are not in order"
      let isResult := rest.getLast? = some "result"
      if isResult then found := some locals.length
      locals := locals ++ [← param types (if isResult then rest.dropLast else rest)]
    | _ => throw s!"this is no variable: {line}"
  let some result := found | throw "a function has no result"
  let blocks ← blocks.mapM fun lines => block types (lines.drop 1)
  let signature ← signature types rest
  let expected := signature.params
  if (locals.take expected.length) ≠ expected then throw s!"the parameters of {name} are not its first variables"
  let last := locals.getD result default
  if last.ty ≠ signature.result || (last.kind = .pointer) ≠ signature.givesMut then throw s!"the result of {name} has another type"
  pure ⟨← symbol name, signature, captures, locals, result, blocks⟩

def module (text : String) : Read Module := do
  let lines := (text.splitOn "\n").map words |>.filter (!·.isEmpty)
  let typeLines := lines.filterMap fun | "type" :: rest => some rest | _ => none
  let types : Types := typeLines.zipIdx.foldl (fun types (line, id) => types.insert (line.headD "") id) {}
  let declared ← lines.filterMapM fun
    | "declare" :: name :: rest => do pure (some (← symbol name, ← signature types rest))
    | _ => pure none
  let functions ← ((sections "function" lines).drop 1).mapM fun lines => do
    (function types lines).mapError (s!"{lines.head?.bind (·[1]?)}: " ++ ·)
  -- What is defined here comes first, and a function that is there twice has to be the same.
  pure {
    types := (← typeLines.mapM (typeLine types)).toArray
    functions
    signatures := functions.map (fun f => (f.symbol, f.signature)) ++ declared }

end Mir.Parse
