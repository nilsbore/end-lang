import Mir.Jump

/-!
Whole programs: functions call others, which have variables of their own.
-/

namespace Mir
open V

/-- What the code of a function refers to. Each module has a table of its own, where the same type can have another number. -/
structure Table where
  types : Array Ty := #[]
  signatures : String → Option Signature := fun _ => none
  captures : String → Option (List Param) := fun _ => none

structure Program where
  /-- For the function with this name. -/
  table : String → Table
  /-- The functions that are checked. All others are only known by what they promise, see `Promise`. -/
  functions : String → Option Function

def Table.context (t : Table) (function : Function) : Context := ⟨t.types, t.signatures, t.captures, function⟩
def Program.context (p : Program) (function : Function) : Context := (p.table function.symbol).context function
def Program.site (p : Program) (function : Function) (off : Nat) : Site := { p.context function with off }

/-- What a statement asks others for. -/
inductive Request where
  /-- Nothing. `Mem.op` says what it does. -/
  | none
  | call (target : Nat) (symbol : String) (args : List Arg)
  /-- To call a function that is a value. -/
  | apply (target : Nat) (place : Place) (args : List Arg)
  /-- The value of a constant, which is computed when somebody needs it for the first time. -/
  | constant (target : Nat)
  /-- The program ends with a message. -/
  | panic (args : List Arg)

def Op.request : Op → Request
  | .assign target (.call (.func symbol) args) => .call target symbol args
  | .assign target (.call (.value place) args) => .apply target place args
  | .assign _ (.call .panic args) => .panic args
  | .assign target (.constant _) => .constant target
  | _ => .none

/-- What is passed for a request. A function that is a value is one more argument for itself. -/
def Request.args : Request → List Arg
  | .call _ _ args | .panic args => args
  | .apply _ place args => .lend place :: args
  | _ => []

namespace Mem

/-- The variables of a function that is called. `captured` is what it has captured, if it has no name. -/
def enter (c : Site) (m : Mem) (vs captured : List V) : Mem :=
  { m with loc := fun i =>
      if c.off ≤ i ∧ i < c.top then
        let id := i - c.off
        if id < vs.length then vs[id]? else if id ∈ c.function.captures then (captured[c.function.captures.idxOf id]?).map (·.seen)
          else if (c.type (c.var id).ty).size = 0 ∧ (c.var id).kind = .owned then some .nil else none
      else m.loc i }

/-- They are gone when it returns. -/
def leave (c : Site) (m : Mem) : Mem := { m with loc := fun i => if c.off ≤ i then none else m.loc i }

/-- What a value stands for if it is called: the name of a function, and what that has captured. -/
def code (m : Mem) : V → Run (String × List V)
  | .code symbol => pure (symbol, [])
  | .ref a => match m.heap a with
    | some ⟨_, .cons (.code symbol) captured⟩ => pure (symbol, captured.toList)
    | some _ => throw .types
    | none => throw .memory
  -- One that changes something.
  | .cons (.code symbol) captured => pure (symbol, captured.toList)
  | _ => throw .types

end Mem

/-! ## Types

These do not say anything about memory, so the proof is not about programs where they are wrong. -/

/-- Whether a function can be called like that. The type of a value says so for the functions that it stands for. -/
def Signature.fits (signature : Signature) (args : List Arg) (isPointer : Bool) : Bool :=
  signature.givesMut = isPointer && signature.params.length = args.length && (signature.params.zip args).all fun
    | (param, .own _) => param.kind = .owned
    | (param, .borrow _) => param.kind = .borrowed
    | (param, .mut _) => param.kind = .pointer && !param.isLent
    | (param, .lend _) => param.kind = .pointer && param.isLent

/-- Whether these are the values that a function has captured. -/
def Function.holds (f : Function) (captured : List V) : Bool :=
  f.captures.length = captured.length && (f.captures.zip captured).all fun (id, v) =>
    let param := f.locals.getD id default
    match v with
    | .addr _ _ _ => param.kind = .pointer && !param.isLent
    | .view _ => param.kind = .pointer && param.isLent
    | v => param.kind = .borrowed && v.isData

/-- What nobody counts has no pointers. -/
def Typed (c : Site) (m : Mem) : Prop := ∀ id v, id < c.width → c.isPointer id = false → c.counted (c.var id).ty = false → m.loc (c.slot id) = some v → v.isBits = true

/-! ## Others

Other threads own something too, and so does the runtime, such as the messages in a channel. All of that is in variable 0, which no function has. So it counts, and
nobody can get to it. -/

/-- Objects as a value that owns them. -/
def bag (as : List Nat) : V := .ofList (as.map .ref)

/-- What is in variable 0: what other threads own, and what the runtime keeps. -/
def crowd (others kept : List Nat) : V := .cons (bag others) (bag kept)

/-- Nothing has changed for somebody who owns these objects: whatever they lead to is still there, and has no other owners if it had none. -/
structure Unseen (as : List Nat) (m m' : Mem) : Prop where
  still : ∀ a ∈ as, ∀ p v, Holds m ⟨.obj a, []⟩ p v → Holds m' ⟨.obj a, []⟩ p v
  alone : ∀ a ∈ as, m.count a = 1 → m'.count a = 1 ∧
    ∀ p b, (∀ q r d, p = q ++ .inside :: r → Holds m ⟨.obj a, []⟩ q (.ref d) → m.count d = 1) → Holds m ⟨.obj a, []⟩ p (.ref b) → m.count b = 1 → m'.count b = 1

/-! ## Functions that nobody has checked -/

/-- How many owners an object has in variables and on the heap. -/
def ownersOf (isRoot : Nat → Bool) (top : Nat) (m : Mem) (a : Nat) : Nat :=
  sum top (fun i => if isRoot i then ((m.loc i).map (occ a)).getD 0 else 0) + sum m.size (ownersAt m a) + m.pending.count a

/-- How many owners are somewhere else. -/
def outside (m : Mem) (a : Nat) : Nat := ((m.loc 0).map (occ a)).getD 0

/-- What a function promises that nobody has checked, such as one in C: it gets `m` and `vs`, and leaves `m'` and `v`. -/
structure Promise (isRoot : Nat → Bool) (top : Nat) (args : List Arg) (vs : List V) (m m' : Mem) (isPointer : Bool) (v : V) : Prop where
  /-- It leaves alone whatever anybody relies on, as long as nobody relies on what it got the address of, and on being the only owner of what it sees. -/
  respects : ∀ I : Interest, I.On (isRoot · = true) → ¬ I.isVar 0 → (∀ w a, a ∈ vs.flatMap (·.addrs) → isRoot w.root = true → m.follow true (home w.root) w.path = .ok ⟨a.1, a.2.1⟩ →
      I.Free w ∧ (I.bits w.root → a.2.2 = true)) →
    (∀ u ∈ allSeen false args vs, u.refs = [] ∨ ∃ w : Way, isRoot w.root = true ∧ Holds m (home w.root) w.path u ∧ (∀ a, I.alone a → ¬ w.le a) ∧ ∀ a, I.way a → a.le w ∨ Sep w a) →
    Respects I m m'
  /-- The runtime can keep something, or let go of it. What other threads have stays as it is. -/
  others : ∃ others kept kept', m.loc 0 = some (crowd others kept) ∧ m'.loc 0 = some (crowd others kept') ∧ Unseen others m m'
  /-- It has counted everything that it gave up. -/
  pending : m'.pending = []
  fresh : ∀ a, m'.size ≤ a → m'.heap a = none
  /-- Nobody can put an address into something on the heap. -/
  data : ∀ a o, m'.heap a = some o → o.val.isData = true
  /-- Every object still counts its owners. The function has used up those among the arguments, and the result is one. -/
  counts : ∀ a, m'.count a + ownersOf isRoot top m a + outside m a + occ a (ofList (List.zipWith (fun arg v => if arg.isOwn then v else .nil) args vs)) =
    m.count a + ownersOf isRoot top m' a + outside m' a + if isPointer then 0 else occ a v
  /-- A result that is an address leads into what it got the address of. -/
  result : if isPointer then ∃ base path isBits, v = .addr base path isBits ∧ ∃ (w o : Way) (a : Address), a ∈ (List.zipWith (fun arg v => match arg with | .mut _ => v | _ => .nil) args vs).flatMap (·.addrs) ∧
      isRoot o.root = true ∧ m.follow true (home o.root) o.path = .ok ⟨a.1, a.2.1⟩ ∧ o.le w ∧ m'.follow true (home w.root) w.path = .ok ⟨base, path⟩ ∧ isBits = a.2.2 ∧
      ∃ u, m'.at? ⟨base, path⟩ = .ok u ∧ u.isData = true ∧ NoTag u
    else v.isData = true

/-! ## Steps -/

/-- A function that is waiting for another one, and where it goes on. -/
structure Frame where
  function : Function
  off : Nat
  target : Nat
  ops : List Op
  last : End

/-- A program while it runs. -/
structure Config where
  function : Function
  /-- Where its variables start. -/
  off : Nat
  ops : List Op
  last : End
  mem : Mem
  /-- Who has called this function, the last one first. -/
  callers : List Frame := []
  /-- After the first function has returned. -/
  isDone : Bool := false

/-- Whether a variable owns its value, among all that there are. -/
def Config.owns (k : Config) (i : Nat) : Bool := ((k.function, k.off) :: k.callers.map fun f => (f.function, f.off)).any fun (f, off) =>
  off ≤ i && i < off + f.locals.length && (f.locals.getD (i - off) default).kind = .owned

section
variable (p : Program)

abbrev Config.site (k : Config) : Site := p.site k.function k.off

/-- Where a block can go on. -/
inductive Leads (k : Config) (target : Nat) : Prop where
  | goto : k.last = .goto target → Leads k target
  | branch (other v) : k.last = .branch target other v ∨ k.last = .branch other target v → k.mem.input (k.site p) v = .ok () → Leads k target
  | switch (yes no place cases found) : k.last = .switch yes no place cases → k.mem.caseAt (k.site p) place = .ok found →
      target = (if cases.contains found then yes else no) → Leads k target

/-- Who is called: a function by its name, or a value with what it has captured. -/
inductive Calls (m : Mem) (vs : List V) : Request → Nat → String → List V → List V → Prop where
  | func {target symbol args} : Calls m vs (.call target symbol args) target symbol vs []
  | value {target place args v vs' symbol captured} : vs = v :: vs' → m.code v = .ok (symbol, captured) → Calls m vs (.apply target place args) target symbol vs' captured

/-- What can happen next. Numbers and conditions can be anything, so there can be several. -/
inductive Next : Config → Config → Prop where
  | settle {k m'} : k.mem.pending ≠ [] → k.mem.settle = .ok m' → Next k { k with mem := m' }
  | op {k first rest n m'} : k.mem.pending = [] → k.ops = first :: rest → first.request = .none →
      k.mem.op (k.site p) n first = .ok m' → Next k { k with ops := rest, mem := m' }
  | jump {k target} {b : Block} : k.mem.pending = [] → k.ops = [] → k.isDone = false → Leads p k target →
      k.function.blocks[target]? = some b → Next k { k with ops := b.ops, last := b.end }
  /-- A function is called. -/
  | call {k first rest n m vs target symbol vs' captured f} {b : Block} {bs} : k.mem.pending = [] → k.ops = first :: rest →
      k.mem.pass (k.site p) n false first.request.args = .ok (m, vs) → Calls m vs first.request target symbol vs' captured →
      p.functions symbol = some f → f.blocks = b :: bs →
      (∀ place args, first.request = .apply target place args → f.signature.fits args ((k.site p).isPointer target) = true) → f.holds captured = true →
      Typed (p.site f (k.site p).top) (m.enter (p.site f (k.site p).top) vs' captured) →
      Next k { function := f, off := (k.site p).top, ops := b.ops, last := b.end, mem := m.enter (p.site f (k.site p).top) vs' captured,
               callers := ⟨k.function, k.off, target, rest, k.last⟩ :: k.callers }
  /-- One that nobody has checked. -/
  | promise {k first rest n m vs target symbol vs' captured m' v m''} : k.mem.pending = [] → k.ops = first :: rest →
      k.mem.pass (k.site p) n false first.request.args = .ok (m, vs) → Calls m vs first.request target symbol vs' captured → p.functions symbol = none →
      Promise k.owns (k.site p).top first.request.args vs m m' ((k.site p).isPointer target) v → m'.store (k.site p) target v = .ok m'' →
      Next k { k with ops := rest, mem := m'' }
  | constant {k first rest target m' v m''} : k.mem.pending = [] → k.ops = first :: rest → first.request = .constant target →
      Promise k.owns (k.site p).top [] [] k.mem m' false v → m'.store (k.site p) target v = .ok m'' → Next k { k with ops := rest, mem := m'' }
  /-- It returns to its caller. -/
  | back {k f fs v m'} : k.mem.pending = [] → k.ops = [] → k.last = .return → k.callers = f :: fs →
      k.mem.loc ((k.site p).slot k.function.result) = some v → (k.mem.leave (k.site p)).store (p.site f.function f.off) f.target v = .ok m' →
      Next k { function := f.function, off := f.off, ops := f.ops, last := f.last, mem := m', callers := fs }
  | done {k} : k.mem.pending = [] → k.ops = [] → k.last = .return → k.callers = [] → Next k { k with isDone := true }

/-- Something goes wrong with memory in the next step. After a `panic`, there is none. -/
inductive GoesWrong : Config → Prop where
  | settle {k} : k.mem.settle = .error .memory → GoesWrong k
  | op {k first rest n} : k.mem.pending = [] → k.ops = first :: rest → first.request = .none →
      k.mem.op (k.site p) n first = .error .memory → GoesWrong k
  | condition {k yes no v} : k.mem.pending = [] → k.ops = [] → k.last = .branch yes no v → k.mem.input (k.site p) v = .error .memory → GoesWrong k
  | switch {k yes no place cases} : k.mem.pending = [] → k.ops = [] → k.last = .switch yes no place cases →
      k.mem.caseAt (k.site p) place = .error .memory → GoesWrong k
  /-- LLVM believes that this never happens, so anything could. -/
  | unreachable {k} : k.ops = [] → k.last = .unreachable → GoesWrong k
  | args {k first rest n} : k.mem.pending = [] → k.ops = first :: rest → k.mem.pass (k.site p) n false first.request.args = .error .memory → GoesWrong k
  | code {k first rest n m v vs target place args} : k.mem.pending = [] → k.ops = first :: rest → first.request = .apply target place args →
      k.mem.pass (k.site p) n false first.request.args = .ok (m, v :: vs) → m.code v = .error .memory → GoesWrong k
  /-- Nobody knows what the function has captured. -/
  | unknown {k first rest target symbol args f} : k.ops = first :: rest → first.request = .call target symbol args → p.functions symbol = some f →
      f.captures ≠ [] → GoesWrong k
  /-- There is a value where a result belongs, which nobody would release any more. -/
  | promise {k first rest n m vs target symbol vs' captured m' v} : k.mem.pending = [] → k.ops = first :: rest →
      k.mem.pass (k.site p) n false first.request.args = .ok (m, vs) → Calls m vs first.request target symbol vs' captured → p.functions symbol = none →
      Promise k.owns (k.site p).top first.request.args vs m m' ((k.site p).isPointer target) v → m'.store (k.site p) target v = .error .memory → GoesWrong k
  | constant {k first rest target m' v} : k.mem.pending = [] → k.ops = first :: rest → first.request = .constant target →
      Promise k.owns (k.site p).top [] [] k.mem m' false v → m'.store (k.site p) target v = .error .memory → GoesWrong k
  | back {k f fs v} : k.mem.pending = [] → k.ops = [] → k.last = .return → k.callers = f :: fs →
      k.mem.loc ((k.site p).slot k.function.result) = some v → (k.mem.leave (k.site p)).store (p.site f.function f.off) f.target v = .error .memory → GoesWrong k
  | noResult {k} : k.ops = [] → k.last = .return → k.mem.loc ((k.site p).slot k.function.result) = none → GoesWrong k
  /-- A function returns, and has not released everything. -/
  | leak {k id v} : k.ops = [] → k.last = .return → id < k.function.locals.length → (k.site p).isOwner id = true →
      id ≠ k.function.result → k.mem.loc ((k.site p).slot id) = some v → GoesWrong k

/-! ## Threads -/

/-- Everything that a thread owns. -/
def Config.refs (k : Config) : List Nat :=
  ((List.range (k.off + k.function.locals.length)).flatMap fun i => if i ≠ 0 ∧ k.owns i = true then ((k.mem.loc i).map (·.refs)).getD [] else []) ++ k.mem.pending

/-- A program while it runs, on any number of threads. They have variables of their own, and one heap. -/
structure World where
  heap : Nat → Option Obj
  size : Nat
  threads : List Config
  /-- What the runtime owns: messages in channels, the results of tasks, and functions that nobody has started yet. -/
  kept : List Nat

namespace World

/-- What all threads but this one own. -/
def others (w : World) (i : Nat) : List Nat := (w.threads.eraseIdx i).flatMap Config.refs

/-- The heap, with the variables of a thread. -/
def mem (w : World) (i : Nat) (k : Config) : Mem where
  loc id := if id = 0 then some (crowd (w.others i) w.kept) else k.mem.loc id
  heap := w.heap
  size := w.size
  pending := k.mem.pending

def see (w : World) (i : Nat) (k : Config) : Config := { k with mem := w.mem i k }

/-- Without anybody's variables. -/
def bare (w : World) : Mem := ⟨fun _ => none, w.heap, w.size, []⟩

end World

/-- A thread before its first statement. It starts with a function whose parameters are all owned. -/
def Program.thread (function : Function) (first : Block) (mem : Mem) (vs : List V) : Config where
  function
  off := 1
  ops := first.ops
  last := first.end
  mem := mem.enter (p.site function 1) vs []

/-- What a program can do next. Threads take turns after every statement, in any order. -/
inductive Goes : World → World → Prop where
  | thread {w : World} {i k k' kept} : w.threads[i]? = some k → Next p (w.see i k) k' → k'.mem.loc 0 = some (crowd (w.others i) kept) →
      Goes w { heap := k'.mem.heap, size := k'.mem.size, threads := w.threads.set i k', kept }
  /-- The runtime starts another thread, and gives it something that it has kept. -/
  | start {w : World} {symbol f first rest vs kept} : p.functions symbol = some f → f.blocks = first :: rest → f.captures = [] → (∀ param ∈ f.signature.params, param.kind = .owned) →
      vs.length = f.signature.params.length → (∀ v ∈ vs, v.isData = true) → (∀ a, w.kept.count a = kept.count a + occ a (ofList vs)) → Typed (p.site f 1) (w.bare.enter (p.site f 1) vs []) →
      Goes w { w with threads := w.threads ++ [p.thread f first w.bare vs], kept }
  /-- A thread ends, and the runtime keeps its result until somebody asks for it. -/
  | finish {w : World} {i} {k : Config} {v} : w.threads[i]? = some k → k.isDone = true → k.mem.pending = [] → (k.function.locals.getD k.function.result default).kind = .owned →
      k.mem.loc (k.off + k.function.result) = some v → Goes w { w with threads := w.threads.eraseIdx i, kept := v.refs ++ w.kept }
  /-- The runtime does something on its own, such as to throw away a message that nobody can receive any more. -/
  | runtime {w w' : World} : w'.threads = w.threads → (∀ k ∈ w.threads, Unseen k.refs w.bare w'.bare) → (∀ a, w'.size ≤ a → w'.heap a = none) → (∀ a o, w'.heap a = some o → o.val.isData = true) →
      (∀ a, w'.bare.count a + sum w.size (ownersAt w.bare a) + w.kept.count a = w.bare.count a + sum w'.size (ownersAt w'.bare a) + w'.kept.count a) → Goes w w'

inductive Steps : World → World → Prop where
  | refl {w} : Steps w w
  | step {a b d} : Steps a b → Goes p b d → Steps a d

/-- Something goes wrong with memory in the next step of a thread. -/
def World.GoesWrong (w : World) : Prop := ∃ (i : Nat) (k : Config), w.threads[i]? = some k ∧ Mir.GoesWrong p (w.see i k)

/-- A statement is about to change something in this place. `m'` is the memory at that moment. -/
inductive Writes (c : Site) (m : Mem) : Op → Mem → Place → Prop where
  | replace {n m' new place v} : m.operand c n v = .ok (m', new) → Writes c m (.replace place v) m' place
  | unique {place} : Writes c m (.unique place) m place

/-- Somebody who owns these objects can get to this one. -/
def Reaches (m : Mem) (as : List Nat) (b : Nat) : Prop := ∃ a ∈ as, a = b ∨ ∃ q, Holds m ⟨.obj a, []⟩ q (.ref b)

/-- A program starts with one thread. -/
def Program.begin (main : Function) (first : Block) : World where
  heap := fun _ => none
  size := 0
  threads := [p.thread main first ⟨fun _ => none, fun _ => none, 0, []⟩ []]
  kept := []

end

/-- What `Module.check` and `link` make sure of, for all functions of a program. `g` is one that calls `f`. -/
structure Program.Accepted (p : Program) : Prop where
  check : ∀ symbol f, p.functions symbol = some f → Mir.check (p.context f) = .ok ()
  /-- What a caller believes about it is right. -/
  known : ∀ name g symbol f signature, p.functions name = some g → p.functions symbol = some f → (p.table g.symbol).signatures symbol = some signature →
    signature.agrees f.signature = true ∧ ((((p.table g.symbol).captures symbol).getD []).isEmpty = true → f.captures = [])
  /-- What has no size has nothing that is counted. -/
  empty : ∀ name g ty, p.functions name = some g → ((p.table g.symbol).types.getD ty default).size = 0 → ((p.table g.symbol).types.getD ty default).counted = false

end Mir
