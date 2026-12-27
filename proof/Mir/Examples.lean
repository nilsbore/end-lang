import Mir.Theorem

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
example : (function right).isSimple = true := by native_decide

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
    let m ← m.op c 0 o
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

end Mir.Examples
