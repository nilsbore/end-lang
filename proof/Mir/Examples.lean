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
example : (function right).isCovered = true := by native_decide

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

theorem nothing (owns : Nat → Bool) (m : Mem) (hp : m.pending = []) (hf : ∀ a, m.size ≤ a → m.heap a = none) : Promise owns [] [] m m (.num 0) :=
  ⟨rfl, hp, hf, fun a => by simp [given, V.occ], fun _ _ _ _ h => h, fun _ _ _ _ _ h _ => h⟩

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
