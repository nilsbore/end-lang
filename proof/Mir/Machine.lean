import Mir.Check

/-!
What a program does to memory: a heap whose objects count their owners, and variables that hold values.

A statement that touches memory which was released, releases something twice, uses a variable without a value or changes what others can
see is a `Fault.memory`. `Sound.lean` proves that this never happens in a function that the checker accepts. A `Fault.types` means that a
value has another shape than its type says. This is not about that.
-/

namespace Mir

/-- A record is a list of its fields. So its parts are always at the same place, whatever is next to them. -/
inductive V where
  | num (n : Int)
  | ref (a : Nat)
  | nil
  | cons (head tail : V)
  deriving DecidableEq, Repr

structure Obj where
  count : Nat
  val : V

inductive Fault where
  | memory | types
  deriving DecidableEq

abbrev Run := Except Fault

structure Mem where
  /-- The values of the variables. -/
  loc : Nat → Option V
  heap : Nat → Option Obj
  /-- Addresses from here on were never used. -/
  size : Nat
  /-- Owners that have been given up, but not counted yet. That can free other objects, so it happens one after the other. -/
  pending : List Nat

/-! ## Values -/

namespace V

/-- How often a value points at an object. -/
def occ (a : Nat) : V → Nat
  | num _ => 0
  | ref b => if a = b then 1 else 0
  | nil => 0
  | cons h t => occ a h + occ a t

def refs : V → List Nat
  | num _ => []
  | ref b => [b]
  | nil => []
  | cons h t => refs h ++ refs t

def field : V → Nat → Option V
  | cons h _, 0 => some h
  | cons _ t, n + 1 => field t n
  | _, _ => none

def setField : V → Nat → V → V
  | cons _ t, 0, new => cons new t
  | cons h t, n + 1, new => cons h (setField t n new)
  | v, _, _ => v

/-- A part of a value, without following any pointer. -/
def get (v : V) : List Nat → Option V
  | [] => some v
  | n :: path => (v.field n).bind (·.get path)

def set (v : V) : List Nat → V → V
  | [], new => new
  | n :: path, new => match v.field n with
    | some part => v.setField n (part.set path new)
    | none => v

def ofList : List V → V
  | [] => nil
  | v :: vs => cons v (ofList vs)

end V

/-! ## Places -/

inductive Base where
  | var (id : Nat)
  | obj (a : Nat)
  deriving DecidableEq

/-- Where something is: in a variable or an object, and which part of that. -/
structure Loc where
  base : Base
  path : List Nat

namespace Mem

def content (m : Mem) : Base → Option V
  | .var id => m.loc id
  | .obj a => (m.heap a).map (·.val)

def at? (m : Mem) (loc : Loc) : Run V :=
  match m.content loc.base with
  | none => throw .memory
  | some v => match v.get loc.path with
    | some v => pure v
    | none => throw .types

def count (m : Mem) (a : Nat) : Nat := match m.heap a with
  | some o => o.count
  | none => 0

/-- Follow a path. With `alone`, nobody else may have what is on the way. -/
def follow (m : Mem) (alone : Bool) (loc : Loc) : List Step → Run Loc
  | [] => pure loc
  | .field n :: path => follow m alone ⟨loc.base, loc.path ++ [n]⟩ path
  | .inside :: path => do
    match ← m.at? loc with
    | .ref a => if alone && m.count a ≠ 1 then throw .memory else follow m alone ⟨.obj a, []⟩ path
    | _ => throw .types
  | _ :: _ => throw .types

def locate (m : Mem) (alone : Bool) (place : Place) : Run Loc :=
  match place.root with
  | some id => m.follow alone ⟨.var id, []⟩ place.path
  | none => throw .types

def read (m : Mem) (place : Place) : Run V := do m.at? (← m.locate false place)

def setLoc (m : Mem) (id : Nat) (v : Option V) : Mem := { m with loc := fun other => if other = id then v else m.loc other }

def setObj (m : Mem) (a : Nat) (o : Option Obj) : Mem := { m with heap := fun other => if other = a then o else m.heap other }

def setPending (m : Mem) (pending : List Nat) : Mem := ⟨m.loc, m.heap, m.size, pending⟩

def put (m : Mem) (loc : Loc) (new : V) : Run Mem :=
  match loc.base with
  | .var id => match m.loc id with
    | some v => pure (m.setLoc id (some (v.set loc.path new)))
    | none => throw .memory
  | .obj a => match m.heap a with
    | some o => pure (m.setObj a (some { o with val := o.val.set loc.path new }))
    | none => throw .memory

/-- Add an owner to each of these. -/
def retain (m : Mem) : List Nat → Run Mem
  | [] => pure m
  | a :: rest => match m.heap a with
    | some o => retain (m.setObj a (some { o with count := o.count + 1 })) rest
    | none => throw .memory

def alloc (m : Mem) (v : V) : Mem × Nat :=
  (⟨m.loc, (m.setObj m.size (some ⟨1, v⟩)).heap, m.size + 1, m.pending⟩, m.size)

/-- Count one of the owners that have been given up. The last one frees the object, and gives up what is in it. -/
def settle (m : Mem) : Run Mem :=
  match m.pending with
  | [] => pure m
  | a :: rest => match m.heap a with
    | none => throw .memory
    | some o =>
      if o.count ≤ 1 then pure ((m.setObj a none).setPending (o.val.refs ++ rest))
      else pure ((m.setObj a (some { o with count := o.count - 1 })).setPending rest)

end Mem

/-! ## Statements -/

/-- The part of the language that the proof is about. -/
def Place.isSimple (place : Place) : Bool := place.root.isSome && place.path.all fun
  | .inside | .field _ => true
  | _ => false

def Operand.isSimple : Operand → Bool
  | .copy place => place.isSimple
  | .move _ => true
  | .const k _ => k ≠ .text

def Input.isSimple : Input → Bool
  | .read place => place.isSimple
  | .const _ _ => true

def Value.isSimple : Value → Bool
  | .use v => v.isSimple
  | .borrow place => place.isSimple
  | .record items => items.all (·.isSimple)
  | .boxed v => v.isSimple
  | .negate v | .not v | .convert v => v.isSimple
  | .binary op a b => op ≠ .arithmetic true && a.isSimple && b.isSimple
  | _ => false

def Op.isSimple : Op → Bool
  | .assign _ v => v.isSimple
  | .replace place v => place.isSimple && v.isSimple
  | .unique place => place.isSimple
  | .release _ => true

def End.isSimple : End → Bool
  | .goto _ | .return | .stop => true
  | .branch _ _ v => v.isSimple
  | _ => false

def Function.isSimple (f : Function) : Bool :=
  f.captures.isEmpty && !f.signature.givesMut
    && f.locals.all (fun local_ => local_.kind ≠ .pointer && !local_.isLent)
    && f.blocks.all fun b => b.ops.all (·.isSimple) && b.end.isSimple

section
variable (c : Context)

/-- Bits that nobody counts must not point at anything. -/
def bitsOnly (v : V) : Run Unit := if v.refs.isEmpty then pure () else throw .types

/-- For these places, it does not depend on what is known. -/
def placeType (place : Place) : Option Nat := match place.root with
  | some id => (walk c {} id place.path.reverse).toOption.map (·.1)
  | none => none

namespace Mem

/-- The value of an operand, which has an owner then. `n` is the number that a constant stands for. -/
def operand (m : Mem) (n : Int) : Operand → Run (Mem × V)
  | .copy place => do
    let v ← m.read place
    -- Copying what is not counted does not count anything.
    if ((placeType c place).map c.counted).getD true then pure (← m.retain v.refs, v)
    else do bitsOnly v; pure (m, v)
  | .move id => match m.loc id with
    | some v => pure (m.setLoc id none, v)
    | none => throw .memory
  | .const _ _ => pure (m, .num n)

def operands (m : Mem) (n : Int) : List Operand → Run (Mem × List V)
  | [] => pure (m, [])
  | item :: items => do
    let (m, v) ← m.operand c n item
    let (m, vs) ← m.operands n items
    pure (m, v :: vs)

def input (m : Mem) : Input → Run Unit
  | .read place => do let _ ← m.read place
  | .const _ _ => pure ()

/-- Give a variable a new value. The one that it had is lost, so an owner must not have any. -/
def store (m : Mem) (id : Nat) (v : V) : Run Mem :=
  if c.isOwner id then
    if (m.loc id).isSome then throw .memory else pure (m.setLoc id (some v))
  else if (c.var id).kind = .owned || !c.counted (c.var id).ty then do
    bitsOnly v
    pure (m.setLoc id (some v))
  else pure (m.setLoc id (some v))

/-- Something new on the heap, if the type of the variable is a box. -/
def build (m : Mem) (id : Nat) (v : V) : Mem × V :=
  match c.shape (c.var id).ty with
  | .box _ => let (m, a) := m.alloc v; (m, .ref a)
  | _ => (m, v)

/-- `n` is the number that comes out of a computation. It can be any. -/
def value (m : Mem) (n : Int) (id : Nat) : Value → Run (Mem × V)
  | .use v => m.operand c n v
  | .borrow place => do pure (m, ← m.read place)
  | .record items => do
    let (m, vs) ← m.operands c n items
    pure (m.build c id (.ofList vs))
  | .boxed v => do
    let (m, v) ← m.operand c n v
    pure (let (m, a) := m.alloc v; (m, .ref a))
  | .negate v | .not v | .convert v => do m.input v; pure (m, .num n)
  | .binary _ a b => do m.input a; m.input b; pure (m, .num n)
  | _ => throw .types

def op (m : Mem) (n : Int) : Op → Run Mem
  | .assign id v => do
    let (m, v) ← m.value c n id v
    m.store c id v
  | .replace place v => do
    let (m, new) ← m.operand c n v
    let loc ← m.locate true place
    let old ← m.at? loc
    -- Bits that nobody counts stay like that.
    if !(place.root.any fun id => c.counted (c.var id).ty) then bitsOnly new
    let m ← m.put loc new
    pure (m.setPending (old.refs ++ m.pending))
  | .unique place => do
    let loc ← m.locate true place
    match ← m.at? loc with
    | .ref a => match m.heap a with
      | none => throw .memory
      | some o =>
        if o.count = 1 then pure m
        else do
          -- A copy has its own owners of what is in it, and the old one loses this owner.
          let m ← m.retain o.val.refs
          let (m, new) := m.alloc o.val
          let m ← m.put loc (.ref new)
          pure (m.setPending (a :: m.pending))
    | _ => throw .types
  | .release id => match m.loc id with
    | some v => pure ((m.setLoc id none).setPending (v.refs ++ m.pending))
    | none => throw .memory

end Mem

/-- A function while it runs: what is left of a block, and the memory. -/
structure Config where
  ops : List Op
  last : End
  mem : Mem
  /-- Only after a `return`. -/
  isDone : Bool := false

/-- What can happen next. Numbers and conditions can be anything, so there can be several. -/
inductive Next : Config → Config → Prop where
  | settle {k m'} : k.mem.pending ≠ [] → k.mem.settle = .ok m' → Next k { k with mem := m' }
  | op {k first rest n m'} : k.mem.pending = [] → k.ops = first :: rest → k.mem.op c n first = .ok m' →
      Next k { k with ops := rest, mem := m' }
  | jump {k target} {b : Block} : k.mem.pending = [] → k.ops = [] → k.isDone = false →
      (k.last = .goto target ∨ (∃ other v, (k.last = .branch target other v ∨ k.last = .branch other target v) ∧ k.mem.input v = .ok ())) →
      c.function.blocks[target]? = some b → Next k { k with ops := b.ops, last := b.end }
  | done {k} : k.mem.pending = [] → k.ops = [] → k.last = .return → Next k { k with isDone := true }

/-- Something goes wrong with memory in the next step. -/
inductive GoesWrong : Config → Prop where
  | settle {k} : k.mem.settle = .error .memory → GoesWrong k
  | op {k first rest n} : k.mem.pending = [] → k.ops = first :: rest → k.mem.op c n first = .error .memory → GoesWrong k
  | condition {k yes no v} : k.mem.pending = [] → k.ops = [] → k.last = .branch yes no v → k.mem.input v = .error .memory → GoesWrong k

inductive Steps : Config → Config → Prop where
  | refl {k} : Steps k k
  | step {a b d} : Steps a b → Next c b d → Steps a d

end

end Mir
