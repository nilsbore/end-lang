import Mir.Threads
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
    let m ← m.op { c with off := 0 } (fun _ => 0) o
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

/-! What functions promise that nobody has checked can be kept: one that leaves everything as it is. -/

theorem unchanged (isRoot : Nat → Bool) (top : Nat) (m : Mem) (hp : m.pending = []) (hf : ∀ a, m.size ≤ a → m.heap a = none)
    (hd : ∀ a o, m.heap a = some o → o.val.isData = true) (place : Place) (v : V) (hg : ∃ others kept, m.loc 0 = some (crowd others kept)) : Promise isRoot top [.mut place] [v] m m false (.num 0) :=
  ⟨fun _ _ _ _ _ => Respects.refl _ _, by obtain ⟨o, l, hg⟩ := hg; exact ⟨o, l, l, hg, hg, .refl _ _⟩, hp, hf, hd, fun a => by simp [Arg.isOwn, V.ofList, V.occ], rfl⟩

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

def isFine (c : Context) : Bool := (check c).isOk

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

/-- The program in which `swaps` calls `swap`, with the pair that is there already. The pair after that. -/
def lent (first second : Place) : Except Fault (Option V) := do
  let c := swaps first second
  let p : Program := { table := fun _ => ⟨pairs, c.signatures, c.captures⟩, functions := fun name => if name = "swap" then some swap else none }
  let b := c.function.blocks.head!
  let k ← p.runs 7 100 { function := c.function, off := 0, ops := b.ops, last := b.end, mem := pair }
  pure (k.mem.loc 1)

-- `swap` works with the addresses of both trees.
example : is (lent left right') (some (.cons (.ref 1) (.cons (.ref 0) .nil))) = true := by native_decide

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

/-- `fn() => f()`, which calls another function that changes something. -/
def nested : Function := ⟨"nested", ⟨[], 0, false⟩, [1], [number, lent], 0,
  [⟨{ live := [1], loans := [(1, ⟨.changes, none, []⟩)] }, [.assign 0 (.call .value [.lend ⟨some 1, []⟩])], .return⟩]⟩

/-- Calls a function that it gets. -/
def once : Function := ⟨"once", ⟨[lent], 0, false⟩, [], [lent, number], 1,
  [⟨{ live := [0], loans := outside }, [.assign 1 (.call .value [.lend ⟨some 0, []⟩])], .return⟩]⟩

/-- Calls it, and passes it on. -/
def twice : Function := ⟨"twice", ⟨[lent], 0, false⟩, [], [lent, number, number], 2,
  [⟨{ live := [0], loans := outside }, [.assign 1 (.call .value [.lend ⟨some 0, []⟩]), .assign 2 (.call (.func "once") [.lend ⟨some 0, []⟩])], .return⟩]⟩

/-- Makes two numbers on the heap, and a function that changes the first one. -/
def main (between : List Op) : Function := ⟨"main", ⟨[], 1, false⟩, [], [⟨1, .owned, false⟩, ⟨1, .owned, false⟩, ⟨2, .owned, false⟩, number, number, ⟨2, .owned, false⟩], 0,
  [⟨{}, [.assign 0 (.boxed five), .assign 1 (.boxed five), .assign 2 (.closure "change" [.mut ⟨some 0, []⟩, .own (.copy ⟨some 1, []⟩)])] ++ between ++
    [.release 2, .release 1], .return⟩]⟩

def module (between : List Op) : Module :=
  { types, functions := [main between, once, twice, change, nested],
    signatures := [main between, once, twice, change, nested].map fun f => (f.symbol, f.signature) }

def callTwice : Op := .assign 3 (.call (.func "twice") [.lend ⟨some 2, []⟩])

def isFine (between : List Op) : Bool := (module between).check.isEmpty

example : isFine [callTwice] = true := by native_decide
example : isFine [callTwice, .assign 4 (.call .value [.lend ⟨some 2, []⟩])] = true := by native_decide
-- The function cannot be used any more after somebody else has used what it changes.
example : isFine [callTwice, .replace ⟨some 0, []⟩ (.copy ⟨some 1, []⟩), callTwice] = false := by native_decide
-- A function can have captured such a function, also when somebody else calls it.
def around : List Op := [.assign 5 (.closure "nested" [.lend ⟨some 2, []⟩]), .assign 3 (.call (.func "twice") [.lend ⟨some 5, []⟩]), .release 5]
example : isFine around = true := by native_decide
example : isFine (around ++ [callTwice]) = true := by native_decide
-- While the outer one is used, the inner one cannot be.
example : isFine [.assign 5 (.closure "nested" [.lend ⟨some 2, []⟩]), callTwice, .assign 3 (.call (.func "twice") [.lend ⟨some 5, []⟩]), .release 5] = false := by native_decide
-- Nobody can have a second one.
example : isFine [.assign 0 (.boxed five), callTwice] = false := by native_decide

/-- `fn() => y.share`, which changes nothing, and has its own `y`. -/
def look : Function := ⟨"look", ⟨[], 0, false⟩, [1], [number, ⟨1, .borrowed, false⟩], 0, [⟨{ live := [1] }, [.assign 0 (.use five)], .return⟩]⟩

/-- A number on the heap, and `look` in variable 2, which is made to be lent. Variable 5 is not. -/
def maker (isLent : Bool) (ops : List Op) : Function := ⟨"maker", ⟨[], 1, false⟩, [], [⟨1, .owned, false⟩, number, ⟨2, .owned, isLent⟩, number, number, ⟨2, .owned, false⟩, ⟨2, .owned, true⟩], 0,
  [⟨{}, [.assign 0 (.boxed five), .assign 2 (.closure "look" [.own (.copy ⟨some 0, []⟩)])] ++ ops, .return⟩]⟩

def makes (isLent : Bool) (ops : List Op) : Module :=
  { types, functions := [maker isLent ops, once, twice, look], signatures := [maker isLent ops, once, twice, look].map fun f => (f.symbol, f.signature) }

def isMade (isLent : Bool) (ops : List Op) : Bool := (makes isLent ops).check.isEmpty

example : isMade true [callTwice, callTwice, .release 2] = true := by native_decide
-- What it has captured is independent.
example : isMade true [callTwice, .unique ⟨some 0, []⟩, .replace ⟨some 0, [.inside]⟩ five, callTwice, .release 2] = true := by native_decide
example : isMade true [callTwice, .release 2, .assign 2 (.closure "look" [.own (.copy ⟨some 0, []⟩)]), callTwice, .release 2] = true := by native_decide
-- It cannot leave its variable, and nobody gets a copy. That is fine for one on the heap.
def kept : List Op := [.assign 5 (.use (.copy ⟨some 2, []⟩)), .release 5, .release 2]
def moved : List Op := [.assign 5 (.use (.move 2)), .release 5]
example : isMade true kept = false ∧ isMade false kept = true := by native_decide
example : isMade true moved = false ∧ isMade false moved = true := by native_decide
-- And no other function gets into such a variable.
example : isMade false [.assign 6 (.use (.move 2)), .release 6] = false := by native_decide
example : isMade true [] = false := by native_decide

/-- A function that is only borrowed, and changes nothing. It can be in a variable of somebody else. -/
def borrowedLent : Param := ⟨2, .borrowed, true⟩

/-- `def both(f: () -> i32, g: () -> i32) -> i32`, which calls them in turns. -/
def both : Function := ⟨"both", ⟨[borrowedLent, borrowedLent], 0, false⟩, [], [borrowedLent, borrowedLent, number, number, number], 4,
  [⟨{ live := [0, 1] }, [.assign 2 (.call .value [.lend ⟨some 0, []⟩]), .assign 3 (.call .value [.lend ⟨some 1, []⟩]), .assign 4 (.call .value [.lend ⟨some 0, []⟩])], .return⟩]⟩

/-- `fn() => f()` for such a function. -/
def again : Function := ⟨"again", ⟨[], 0, false⟩, [0], [borrowedLent, number], 1, [⟨{ live := [0] }, [.assign 1 (.call .value [.lend ⟨some 0, []⟩])], .return⟩]⟩

/-- `def user(f: () -> i32) -> i32`. -/
def user (ops : List Op) : Function := ⟨"user", ⟨[borrowedLent], 0, false⟩, [], [borrowedLent, number, ⟨2, .owned, true⟩, ⟨2, .owned, true⟩, ⟨2, .owned, false⟩, borrowedLent], 1,
  [⟨{ live := [0] }, ops, .return⟩]⟩

def uses (ops : List Op) : Module :=
  { types, functions := [user ops, both, again], signatures := [user ops, both, again].map fun f => (f.symbol, f.signature) }

def isUsed (ops : List Op) : Bool := (uses ops).check.isEmpty
def callBoth (f g : Nat) : Op := .assign 1 (.call (.func "both") [.borrow (.read ⟨some f, []⟩), .borrow (.read ⟨some g, []⟩)])
def wrap (id : Nat) : Op := .assign id (.closure "again" [.borrow (.read ⟨some 0, []⟩)])

-- As it changes nothing, somebody can get it twice, and several others can use it.
example : isUsed [callBoth 0 0] = true := by native_decide
example : isUsed [wrap 2, wrap 3, callBoth 2 3, callBoth 2 0, .release 2, .release 3] = true := by native_decide
example : isUsed [.assign 5 (.borrow ⟨some 0, []⟩), callBoth 5 0] = true := by native_decide
-- Nobody can keep it, and neither can a function on the heap.
example : isUsed [.assign 4 (.use (.copy ⟨some 0, []⟩)), callBoth 4 4, .release 4] = false := by native_decide
example : isUsed [wrap 4, callBoth 4 4, .release 4] = false := by native_decide
-- What a function uses has to stay as long as that.
def whole (ops : List Op) : Module :=
  let f := maker true ([.assign 6 (.closure "again" [.borrow (.read ⟨some 2, []⟩)])] ++ ops)
  { types, functions := [f, both, again, look, once], signatures := [f, both, again, look, once].map fun f => (f.symbol, f.signature) }
def callOnce (id : Nat) : Op := .assign 3 (.call (.func "once") [.lend ⟨some id, []⟩])
example : (whole [callOnce 6, callOnce 2, callOnce 6, .release 6, .release 2]).check.isEmpty = true := by native_decide
example : (whole [.release 2, callOnce 6, .release 6]).check.isEmpty = false := by native_decide

/-- What is on the heap at the end, with the owners. -/
def left (isLent : Bool) (ops : List Op) : Run (List (Option Nat)) := do
  let m := makes isLent ops
  let f := maker isLent ops
  let some main := ((linked [m]).begin f f.blocks.head!).threads.head? | throw .types
  let k ← (linked [m]).runs 7 100 main
  pure ((List.range k.mem.size).map fun a => (k.mem.heap a).map (·.count))

-- There is no object for it, and what it has captured is released with it.
example : is (left true [callTwice, .release 2]) [some 1] = true := by native_decide
example : is (left false [callTwice, .release 2]) [some 1, none] = true := by native_decide

/-- The first number at the end, and what is left on the heap. -/
def result (between : List Op) : Run (Option V × List (Option Nat)) := do
  let f := main between
  let w := (linked [module between]).begin f f.blocks.head!
  let some main := w.threads.head? | throw .types
  let k ← (linked [module between]).runs 7 100 main
  pure (k.mem.loc (1 + k.function.result), (List.range k.mem.size).map fun a => (k.mem.heap a).map (·.count))

-- It is the second one now, with a single owner, and the first one is gone.
example : is (result [callTwice]) (some (.ref 1), [none, some 1]) = true := by native_decide
example : is (result around) (some (.ref 1), [none, some 1]) = true := by native_decide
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
def isFine (ops : List Op) : Bool := (module ops).check.isEmpty

def first : Place := ⟨some 3, []⟩
def second : Place := ⟨some 4, []⟩
def change (place : Place) : Op := .replace place (.copy ⟨some 1, []⟩)

example : isFine [change first, change second, change first] = true := by native_decide
-- Whoever uses the place in another way ends the pointer.
example : isFine [change first, change left, change first] = false := by native_decide
example : isFine [change first, change left] = true := by native_decide

/-- `let a = if b: pair.left.mut else: pair.right.mut`, and then `ops`. -/
def oneOf (ops : List Op) : Function := ⟨"example", ⟨[⟨3, .owned, false⟩, tree .borrowed, ⟨4, .owned, false⟩], 3, false⟩, [],
  [⟨3, .owned, false⟩, tree .borrowed, ⟨4, .owned, false⟩, ⟨3, .owned, false⟩, pointer], 3, [
    ⟨{ live := [0, 1, 2] }, [], .branch 1 2 (.read ⟨some 2, []⟩)⟩,
    ⟨{ live := [0, 1, 2] }, [.assign 4 (.address left)], .goto 3⟩,
    ⟨{ live := [0, 1, 2] }, [.assign 4 (.address right')], .goto 3⟩,
    ⟨{ live := [0, 1, 2, 4], loans := [(4, ⟨.at, left⟩), (4, ⟨.at, right'⟩)] }, ops ++ [.assign 3 (.use (.move 0))], .return⟩]⟩

def withBool : Array Ty := pairs.push ⟨"bool", 1, false, .plain "i1"⟩
def chosen (ops : List Op) : Bool := isEmpty ({ types := withBool, functions := [oneOf ops], signatures := [("example", (oneOf ops).signature)] } : Module)
where isEmpty (m : Module) : Bool := m.check.isEmpty

example : chosen [change second] = true := by native_decide
-- Both can be what it leads to.
example : chosen [change left, change second] = false := by native_decide
example : chosen [change right', change second] = false := by native_decide

/-- Goes down in a tree, and calls itself: `def last(tree: mut Tree) -> mut Tree = if ...: tree.mut else: last(tree.inner.mut)`. -/
def last : Function := ⟨"last", ⟨[pointer, ⟨4, .owned, false⟩], 1, true⟩, [], [pointer, ⟨4, .owned, false⟩, pointer], 2, [
    ⟨{ live := [0, 1] }, [], .branch 1 2 (.read ⟨some 1, []⟩)⟩,
    ⟨{ live := [0, 1] }, [.assign 2 (.address ⟨some 0, []⟩)], .return⟩,
    ⟨{ live := [0, 1] }, [.unique ⟨some 0, []⟩, .assign 2 (.call (.func "last") [.mut ⟨some 0, [.inside, .field 0]⟩, .own (.copy ⟨some 1, []⟩)])], .return⟩]⟩

/-- Its result can only be used while nothing else is done with the tree. -/
def user (ops : List Op) : Function := ⟨"user", ⟨[tree .owned, ⟨4, .owned, false⟩], 1, false⟩, [], [tree .owned, ⟨4, .owned, false⟩, tree .owned, pointer, tree .owned], 2, [
    ⟨{ live := [0, 1] }, [.assign 4 (.use (.copy ⟨some 0, []⟩)), .assign 3 (.call (.func "last") [.mut ⟨some 0, []⟩, .own (.copy ⟨some 1, []⟩)])] ++ ops ++
      [.replace ⟨some 3, []⟩ (.move 4), .assign 2 (.use (.move 0))], .return⟩]⟩

def recursive (ops : List Op) : Bool :=
  chosen.isEmpty { types := withBool, functions := [last, user ops], signatures := [("last", last.signature), ("user", (user ops).signature)] }

example : recursive [] = true := by native_decide
example : recursive [.replace ⟨some 0, []⟩ (.copy ⟨some 4, []⟩)] = false := by native_decide

end Pointers

/-! Two threads that have the same number on the heap, and both change it. -/

namespace Threads

def types : Array Ty := #[⟨"i32", 4, false, .plain "i32"⟩, ⟨"Box", 8, true, .box 0⟩, ⟨"(Box, Box)", 16, true, .record [⟨0, 1⟩, ⟨8, 1⟩]⟩]
def box : Param := ⟨1, .owned, false⟩

/-- Its result has two owners of a number, for the runtime. -/
def main : Function := ⟨"main", ⟨[], 2, false⟩, [], [box, ⟨2, .owned, false⟩], 1, [⟨{}, [.assign 0 (.boxed five), .assign 1 (.record [.copy ⟨some 0, []⟩, .move 0])], .return⟩]⟩

/-- Gets one, changes it, and gives it back. -/
def worker (first : List Op) : Function := ⟨"worker", ⟨[box], 1, false⟩, [], [box, box, ⟨0, .owned, false⟩], 1,
  [⟨{ live := [0] }, first ++ [.replace ⟨some 0, [.inside]⟩ (.const .int 0), .assign 1 (.use (.move 0))], .return⟩]⟩

def unique : List Op := [.assign 2 (.use five), .unique ⟨some 0, []⟩]
def module (first : List Op) : Module :=
  { types, functions := [main, worker first], signatures := [main, worker first].map fun f => (f.symbol, f.signature) }

example : (module unique).check.isEmpty = true := by native_decide
example : (module [.assign 2 (.use five)]).check.isEmpty = false := by native_decide

/-- Starts both, lets them take turns in this order, and says what the runtime has after that, with the owners of each object. -/
def run (first : List Op) (turns : List Nat) : Run (List Nat × List (Option Nat)) := do
  let p := linked [module first]
  let w ← World.whole p 7 0 20 (p.begin main main.blocks.head!)
  let w ← w.finish 0
  let w ← w.start p "worker" [.ref 0]
  let w ← w.start p "worker" [.ref 0]
  let w ← turns.foldlM (fun w i => w.turn p 7 i) w
  let w ← World.whole p 7 0 20 w
  let w ← World.whole p 7 1 20 w
  let w ← w.finish 0
  let w ← w.finish 0
  pure (w.kept, (List.range w.size).map fun a => (w.heap a).map (·.count))

-- Whoever is first makes a copy, and the other one can change the old one.
example : is (run unique []) ([0, 1], [some 1, some 1]) = true := by native_decide
-- If both look before one of them has let go of the old one, both make a copy, and the last one releases it.
example : is (run unique [0, 1, 1, 0]) ([1, 2], [none, some 1, some 1]) = true := by native_decide
-- What the checker does not accept goes wrong.
example : isWrong (run [] []) = true := by native_decide

end Threads

/-! And whole programs are accepted, such as one whose `main` calls a function of another module. There, the same type has another number. -/

def same (ty : Nat) : Function := ⟨"same", ⟨[⟨ty, .owned, false⟩], ty, false⟩, [], [⟨ty, .owned, false⟩, ⟨ty, .owned, false⟩], 1,
  [⟨{ live := [0] }, [.assign 1 (.use (.move 0))], .return⟩]⟩

def main : Function := ⟨"main", ⟨[], 0, false⟩, [], [⟨0, .owned, false⟩], 0,
  [⟨{}, [.assign 0 (.call (.func "same") [.own five])], .return⟩]⟩

def user : Module := { types := #[⟨"i32", 4, false, .plain "i32"⟩], functions := [main], signatures := [("main", main.signature), ("same", (same 0).signature)] }
def other (size : Nat) (kind : Kind) : Module :=
  let f := { same 1 with signature := ⟨[⟨1, kind, false⟩], 1, false⟩ }
  { types := #[⟨"bool", 1, false, .plain "i1"⟩, ⟨"i32", size, false, .plain "i32"⟩], functions := [f], signatures := [("same", f.signature)] }

def isAccepted (modules : List Module) : Bool := modules.all (·.check.isEmpty) && (link modules).isEmpty

example : isAccepted [user, other 4 .owned] = true := by native_decide
-- What modules believe about each other has to be right.
example : (link [user, other 4 .borrowed]).isEmpty = false := by native_decide
example : (link [user, other 8 .owned]).isEmpty = false := by native_decide

theorem accepted {modules : List Module} (h : isAccepted modules = true) : (linked modules).Accepted := by
  simp only [isAccepted, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  exact linked_accepted h.1 h.2

end Mir.Examples
