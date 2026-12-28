import Mir.Theorem
import Mir.Run

/-!
The theorems would also be true if nothing was ever accepted, or if the machine never complained. These examples show that neither is so.
-/

namespace Mir.Examples

/-- `i32`, a `Tree` in a box, and what is in it: a number and another box. -/
def types : Array Ty := #[
  ⟨"i32", 4, false, .plain "i32"⟩,
  ⟨"Tree", 8, true, .box 2⟩,
  ⟨"Tree'", 16, true, .record [⟨0, 1⟩, ⟨8, 0⟩]⟩]

def tree (kind : Kind) : Param := ⟨1, kind, false⟩

/-- Gets a tree of its own, changes the tree in it, and gives it back. `ops` are the statements. -/
def function (ops : List Op) (entry : State := { live := [0] }) : Function where
  symbol := "example"
  signature := ⟨[tree .owned], 1, false⟩
  captures := []
  locals := [tree .owned, tree .owned, tree .borrowed, tree .owned]
  result := 1
  blocks := [⟨entry, ops, .return⟩]

def context (ops : List Op) : Context := ⟨types, fun _ => none, fun _ => none, function ops⟩

def ok (ops : List Op) : Bool := match check (context ops) with
  | .ok () => true
  | .error _ => false

def whole : Place := ⟨some 0, []⟩
def inner : Place := ⟨some 0, [.inside, .field 0]⟩

/-- Another owner of the inner tree goes into the outer one, which is copied first if somebody else has it. -/
def right : List Op := [
  .assign 3 (.use (.copy inner)),
  .unique whole,
  .replace inner (.move 3),
  .assign 1 (.use (.move 0))]

example : ok right = true := by native_decide
example : (context right).isCovered = true := by native_decide

-- Without `unique`, somebody else could see the change.
example : ok [.assign 3 (.use (.copy inner)), .replace inner (.move 3), .assign 1 (.use (.move 0))] = false := by native_decide
-- The copy is never released.
example : ok [.assign 3 (.use (.copy inner)), .assign 1 (.use (.move 0))] = false := by native_decide
-- Released twice.
example : ok [.assign 1 (.use (.copy whole)), .release 0, .release 0] = false := by native_decide
-- What was borrowed is used after its owner is gone.
example : ok [.assign 2 (.borrow inner), .release 0, .assign 1 (.use (.copy ⟨some 2, []⟩))] = false := by native_decide
-- The same in the right order.
example : ok [.assign 2 (.borrow inner), .assign 1 (.use (.copy ⟨some 2, []⟩)), .release 0] = true := by native_decide

/-! The machine really goes wrong with those. -/

/-- Two trees: number 1 is in number 0, which has `owners` owners. -/
def memory (owners : Nat) : Mem where
  loc id := if id = 0 then some (.ref 0) else none
  heap a := if a = 0 then some ⟨owners, .cons (.ref 1) (.cons (.num 7) .nil)⟩ else if a = 1 then some ⟨1, .cons (.num 0) (.cons (.num 3) .nil)⟩ else none
  size := 2
  pending := []

/-- Run statements one after the other, and count everything that is given up at once. -/
def run (c : Context) (m : Mem) : List Op → Run Mem
  | [] => pure m
  | o :: rest => do
    let m ← m.op c (fun _ => 0) o
    let m ← (List.range 20).foldlM (fun m _ => m.settle) m
    run c m rest

def result (owners : Nat) (ops : List Op) : Option Fault := match run (context ops) (memory owners) ops with
  | .ok _ => none
  | .error e => some e

example : result 1 right = none := by native_decide
example : result 2 right = none := by native_decide
-- Changing what has two owners
example : result 2 [.assign 3 (.use (.copy inner)), .replace inner (.move 3), .assign 1 (.use (.move 0))] = some .memory := by native_decide
example : result 1 [.assign 1 (.use (.copy whole)), .release 0, .release 0] = some .memory := by native_decide
example : result 1 [.assign 2 (.borrow inner), .release 0, .assign 1 (.use (.copy ⟨some 2, []⟩))] = some .memory := by native_decide

/-! Values with several cases, and elements. -/

/-- `Some` has a number, and `None` has nothing. `B` is an `Option` that can only be `None`. -/
def more : Array Ty := #[
  ⟨"i32", 4, false, .plain "i32"⟩,
  ⟨"Vec[i32]", 8, true, .vec 0⟩,
  ⟨"Vec[Vec[i32]]", 8, true, .vec 1⟩,
  ⟨"Option", 16, false, .enum "i32" [⟨0, []⟩, ⟨1, [⟨8, 0⟩]⟩]⟩,
  ⟨"B", 16, false, .enum "i32" [⟨0, []⟩]⟩]

def accepts (params : List Param) (result : Nat) (blocks : List Block) : Bool :=
  let f : Function := ⟨"example", ⟨params, result, false⟩, [], params ++ [⟨result, .owned, false⟩], params.length, blocks⟩
  match check ⟨more, fun _ => none, fun _ => none, f⟩ with
  | .ok () => true
  | .error _ => false

def numbers : Place := ⟨some 0, [.element (.var 1)]⟩
def number : Place := ⟨some 0, [.element (.var 1), .element (.var 1)]⟩
def five : Operand := .const .int 0

/-- Changes an element of an element. -/
def element (between : List Op) : Bool := accepts [⟨2, .owned, false⟩, ⟨0, .owned, false⟩] 2
  [⟨{ live := [0, 1] }, [.unique ⟨some 0, []⟩, .unique numbers] ++ between ++ [.replace number five, .assign 2 (.use (.move 0))], .return⟩]

example : element [] = true := by native_decide
-- After that, it is about another element, which others could see.
example : element [.replace ⟨some 1, []⟩ five] = false := by native_decide
example : element [.assign 1 (.use five)] = false := by native_decide

/-- Reads the number of an `Option` that has one, after something else. -/
def someNumber (between : List Op) : Bool := accepts [⟨3, .owned, false⟩, ⟨4, .owned, false⟩] 0 [
  ⟨{ live := [0, 1] }, [], .switch 1 2 ⟨some 0, []⟩ [1]⟩,
  ⟨{ live := [0, 1], cases := [(⟨some 0, []⟩, [1])] }, between ++ [.assign 2 (.use (.copy ⟨some 0, [.value 1 0]⟩))], .return⟩,
  ⟨{ live := [0, 1], cases := [(⟨some 0, []⟩, [0])] }, [.assign 2 (.use five)], .return⟩]

example : someNumber [] = true := by native_decide
-- Now it can be a `None`, whoever looks at it as what.
example : someNumber [.replace ⟨some 0, []⟩ (.copy ⟨some 0, []⟩)] = false := by native_decide
example : someNumber [.replace ⟨some 0, [.part 4]⟩ (.copy ⟨some 1, []⟩)] = false := by native_decide

/-! What functions promise that the proof is not about can be kept. -/

theorem nothing (owns : Nat → Bool) (m : Mem) (hp : m.pending = []) (hf : ∀ a, m.size ≤ a → m.heap a = none) : Promise owns [] [] m m (.num 0) [] :=
  ⟨rfl, hp, hf, fun a => by simp [given, backs, V.occ], fun _ _ h => by simp at h, rfl, rfl, fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ _ h _ => h⟩

/-- One that got something to change it can leave it as it is. -/
theorem unchanged (owns : Nat → Bool) (m : Mem) (hp : m.pending = []) (hf : ∀ a, m.size ≤ a → m.heap a = none) (place : Place) (v : V) (hv : v.whole = true) :
    Promise owns [.mut place] [v] m m (.num 0) [some v] :=
  ⟨rfl, hp, hf, fun a => by simp [given, backs, V.occ], fun i arg h => (by cases i with | zero => cases h; exact ⟨v, rfl, hv⟩ | succ i => simp at h), rfl, rfl, fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ _ h _ => h⟩

/-! Several members of a value can be lent at the same time. -/

/-- `Pair` has two trees. -/
def pairs : Array Ty := types.push ⟨"Pair", 16, true, .record [⟨0, 1⟩, ⟨8, 1⟩]⟩

/-- It gets two trees, and each has the other one afterwards. -/
def swap : Function := ⟨"swap", ⟨[tree .pointer, tree .pointer], 0, false⟩, [], [tree .pointer, tree .pointer, ⟨0, .owned, false⟩, tree .owned], 2, [⟨{ live := [0, 1] }, [
  .assign 3 (.use (.copy ⟨some 0, []⟩)),
  .replace ⟨some 0, []⟩ (.copy ⟨some 1, []⟩),
  .replace ⟨some 1, []⟩ (.move 3),
  .assign 2 (.use five)], .return⟩]⟩

/-- Has a pair, and gives two places of it to `swap`. -/
def swaps (first second : Place) : Context := ⟨pairs, fun name => if name = "swap" then some swap.signature else none, fun _ => some [],
  ⟨"example", ⟨[⟨3, .owned, false⟩], 3, false⟩, [], [⟨3, .owned, false⟩, ⟨3, .owned, false⟩, ⟨0, .owned, false⟩], 1, [⟨{ live := [0] }, [
    .assign 2 (.call (.func "swap") [.mut first, .mut second]),
    .assign 1 (.use (.move 0))], .return⟩]⟩⟩

def left : Place := ⟨some 0, [.field 0]⟩
def right' : Place := ⟨some 0, [.field 1]⟩

def isFine (c : Context) : Bool := (check c).isOk && c.isCovered

example : isFine ⟨pairs, fun _ => none, fun _ => none, swap⟩ = true := by native_decide
example : isFine (swaps left right') = true := by native_decide
-- Both would be the same tree, or one a part of the other.
example : isFine (swaps left left) = false := by native_decide
example : isFine (swaps ⟨some 0, []⟩ left) = false := by native_decide
example : isFine (swaps left ⟨some 0, [.field 0, .inside, .field 0]⟩) = false := by native_decide

/-- A pair of the trees 0 and 1. -/
def pair : Mem where
  loc id := if id = 0 then some (.cons (.ref 0) (.cons (.ref 1) .nil)) else none
  heap a := if a < 2 then some ⟨1, .cons (.num 0) (.cons (.num a) .nil)⟩ else none
  size := 2
  pending := []

def is [BEq α] (r : Except Fault α) (expected : α) : Bool := match r with | .ok x => x == expected | .error _ => false
def isWrong (r : Except Fault α) : Bool := match r with | .error .memory => true | _ => false

/-- What happens if somebody gets both trees, and gives back what `give` makes of them. The trees of the pair after that. -/
def lent (first second : Place) (give : List V → List (Option V)) : Except Fault (Option V) := do
  let c := swaps first second
  let (m, vs, homes) ← pair.pass c (fun _ => 0) [.mut first, .mut second]
  let m ← m.resume c homes (give vs) 2 (.num 0)
  pure (m.loc 0)

example : is (lent left right' (fun vs => (vs.map some).reverse)) (some (.cons (.ref 1) (.cons (.ref 0) .nil))) = true := by native_decide
-- The second is gone already, since it is the first.
example : isWrong (lent left left (·.map some)) = true := by native_decide
-- Something has to come back.
example : isWrong (lent left right' (fun _ => [none, none])) = true := by native_decide

/-- Nobody can look at what is lent. -/
def looks (place : Place) : Except Fault V := do
  let c := swaps left right'
  let (m, _, _) ← pair.pass c (fun _ => 0) [.mut left]
  m.read c place

example : is (looks right') (.ref 1) = true := by native_decide
example : isWrong (looks left) = true := by native_decide
example : isWrong (looks ⟨some 0, []⟩) = true := by native_decide

/-! Functions that change what they have captured. -/

namespace Changing

/-- A number, one on the heap, and a function that gives a number. -/
def types : Array Ty := #[⟨"i32", 4, false, .plain "i32"⟩, ⟨"Box", 8, true, .box 0⟩, ⟨"() -> i32", 8, true, .func ⟨[], 0, false⟩⟩]

def number : Param := ⟨0, .owned, false⟩
def lent : Param := ⟨2, .pointer, true⟩

/-- `fn() => x = y.share`, which changes `x` and has its own `y`. -/
def change : Function := ⟨"change", ⟨[], 0, false⟩, [1, 2], [number, ⟨1, .pointer, false⟩, ⟨1, .borrowed, false⟩], 0,
  [⟨{ live := [1, 2] }, [.replace ⟨some 1, []⟩ (.copy ⟨some 2, []⟩), .assign 0 (.use five)], .return⟩]⟩

def outside : List (Nat × Loan) := [(0, ⟨.changes, none, []⟩)]

/-- Calls a function that it gets. -/
def once : Function := ⟨"once", ⟨[lent], 0, false⟩, [], [lent, number], 1,
  [⟨{ live := [0], loans := outside }, [.assign 1 (.call (.value ⟨some 0, []⟩) [])], .return⟩]⟩

/-- Calls it, and passes it on. -/
def twice : Function := ⟨"twice", ⟨[lent], 0, false⟩, [], [lent, number, number], 2,
  [⟨{ live := [0], loans := outside }, [.assign 1 (.call (.value ⟨some 0, []⟩) []), .assign 2 (.call (.func "once") [.lend ⟨some 0, []⟩])], .return⟩]⟩

/-- Makes two numbers on the heap, and a function that changes the first one. -/
def main (between : List Op) : Function := ⟨"main", ⟨[], 1, false⟩, [], [⟨1, .owned, false⟩, ⟨1, .owned, false⟩, ⟨2, .owned, false⟩, number, number], 0,
  [⟨{}, [.assign 0 (.boxed five), .assign 1 (.boxed five), .assign 2 (.closure "change" [.mut ⟨some 0, []⟩, .own (.copy ⟨some 1, []⟩)])] ++ between ++
    [.release 2, .release 1], .return⟩]⟩

def module (between : List Op) : Module :=
  { types, functions := [main between, once, twice, change],
    signatures := [main between, once, twice, change].map fun f => (f.symbol, f.signature) }

def callTwice : Op := .assign 3 (.call (.func "twice") [.lend ⟨some 2, []⟩])

def isFine (between : List Op) : Bool := (module between).check.isEmpty && (module between).functions.all fun f => ((module between).context f).isCovered

example : isFine [callTwice] = true := by native_decide
example : isFine [callTwice, .assign 4 (.call (.value ⟨some 2, []⟩) [])] = true := by native_decide
-- The function cannot be used any more after somebody else has used what it changes.
example : isFine [callTwice, .replace ⟨some 0, []⟩ (.copy ⟨some 1, []⟩), callTwice] = false := by native_decide
-- Nobody can have a second one.
example : isFine [.assign 0 (.boxed five), callTwice] = false := by native_decide

/-- The first number at the end, and what is left on the heap. -/
def result (between : List Op) : Run (Option V × List (Option Nat)) := do
  let f := main between
  let k ← (module between).program.runs 7 100 ((module between).program.begin f f.blocks.head!)
  pure (k.mem.loc 0, (List.range k.mem.size).map fun a => (k.mem.heap a).map (·.count))

-- It is the second one now, with a single owner, and the first one is gone.
example : is (result [callTwice]) (some (.ref 1), [none, some 1]) = true := by native_decide
-- Without a call, the function has changed nothing.
example : is (result []) (some (.ref 0), [some 1, none]) = true := by native_decide

end Changing

/-! Pointers that are variables. -/

namespace Pointers

def pointer : Param := ⟨1, .pointer, false⟩

/-- `let a = pair.left.mut` and `let b = pair.right.mut`, which are used in turns. `ops` come after that. -/
def function (ops : List Op) : Function := ⟨"example", ⟨[⟨3, .owned, false⟩, tree .borrowed], 3, false⟩, [],
  [⟨3, .owned, false⟩, tree .borrowed, ⟨3, .owned, false⟩, pointer, pointer], 2,
  [⟨{ live := [0, 1] }, [.assign 3 (.address left), .assign 4 (.address right')] ++ ops ++ [.assign 2 (.use (.move 0))], .return⟩]⟩

def module (ops : List Op) : Module := { types := pairs, functions := [function ops], signatures := [("example", (function ops).signature)] }
def isFine (ops : List Op) : Bool := (module ops).check.isEmpty && (module ops).isCovered (function ops)

def first : Place := ⟨some 3, []⟩
def second : Place := ⟨some 4, []⟩
def change (place : Place) : Op := .replace place (.copy ⟨some 1, []⟩)

example : isFine [change first, change second, change first] = true := by native_decide
-- Whoever uses the place in another way ends the pointer.
example : isFine [change first, change left, change first] = false := by native_decide
example : isFine [change first, change left] = true := by native_decide
-- Without names, there are only places.
example : (function [change first]).withoutNames.blocks.map (·.ops.map (·.changed)) = [[[3], [4], [0], [2]]] := by native_decide

end Pointers

/-! And whole programs are accepted, such as one whose `main` calls a function that gives its argument back. -/

def same : Function := ⟨"same", ⟨[⟨0, .owned, false⟩], 0, false⟩, [], [⟨0, .owned, false⟩, ⟨0, .owned, false⟩], 1,
  [⟨{ live := [0] }, [.assign 1 (.use (.move 0))], .return⟩]⟩

def main : Function := ⟨"main", ⟨[], 0, false⟩, [], [⟨0, .owned, false⟩], 0,
  [⟨{}, [.assign 0 (.call (.func "same") [.own five])], .return⟩]⟩

def program : Program where
  types := #[⟨"i32", 4, false, .plain "i32"⟩]
  signatures name := if name = "same" then some same.signature else if name = "main" then some main.signature else none
  captures name := if name = "same" ∨ name = "main" then some [] else none
  functions name := if name = "same" then some same else if name = "main" then some main else none

theorem accepted : program.Accepted := by
  have cases_ : ∀ {name f}, program.functions name = some f → name = "same" ∧ f = same ∨ name = "main" ∧ f = main := by
    intro name f h
    simp only [program] at h
    split at h
    · cases h; exact .inl ⟨by assumption, rfl⟩
    · split at h
      · cases h; exact .inr ⟨by assumption, rfl⟩
      · cases h
  have isOk : ∀ {x : Checked Unit}, x.toOption.isSome = true → x = .ok () := by
    intro x h; cases x with
    | ok u => rfl
    | error e => cases h
  refine ⟨fun name f h => ?_, fun name f h => ?_, fun name f h => ?_, fun name f h => ?_, fun ty h => ?_⟩
  · rcases cases_ h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact isOk (by native_decide)
  · rcases cases_ h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> native_decide
  · rcases cases_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases cases_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · cases ty <;> rfl

end Mir.Examples
