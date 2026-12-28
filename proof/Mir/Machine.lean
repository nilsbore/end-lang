import Mir.Check

/-!
What a program does to memory: a heap whose objects count their owners, and variables that hold values.

A statement that reads a value of another case than the one that is there, touches memory which was released, releases something twice, uses a variable without a value or changes what others can
see is a `Fault.memory`. `Theorem.lean` proves that this never happens in a program that the checker accepts. A `Fault.types` means that a
value has another shape than its type says. This is not about that. With a `Fault.stop`, the program ends with a message.
-/

namespace Mir

/-- A record is a list of its fields. So its parts are always at the same place, whatever is next to them. -/
inductive V where
  | num (n : Int)
  /-- Which case a value has. That is no number that a program can change on its own. -/
  | tag (n : Int)
  /-- A function. -/
  | code (symbol : String)
  | ref (a : Nat)
  | nil
  | cons (head tail : V)
  deriving DecidableEq, Repr

structure Obj where
  count : Nat
  val : V

inductive Fault where
  | memory | types | stop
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
  | num _ | tag _ | code _ => 0
  | ref b => if a = b then 1 else 0
  | nil => 0
  | cons h t => occ a h + occ a t

def refs : V → List Nat
  | num _ | tag _ | code _ => []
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

def toList : V → List V
  | cons v vs => v :: vs.toList
  | _ => []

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
def Place.isSimple (place : Place) : Bool := place.root.isSome

def Operand.isSimple : Operand → Bool
  | .copy place => place.isSimple
  | .move _ => true
  | .const _ _ => true

/-- The operand that an argument gives away. -/
def Arg.own? : Arg → Option Operand
  | .own v => some v
  | _ => none

def Input.isSimple : Input → Bool
  | .read place => place.isSimple
  | .const _ _ => true

def Value.isSimple : Value → Bool
  | .use v => v.isSimple
  | .borrow place => place.isSimple
  | .record items | .case _ items | .list items => items.all (·.isSimple)
  | .boxed v | .widen v => v.isSimple
  | .length place => place.isSimple
  | .func _ => true
  -- Those that change what they have captured are not covered.
  | .closure _ args => args.all fun arg => arg.own?.any (·.isSimple)
  | .negate v | .not v | .convert v => v.isSimple
  | .binary _ a b => a.isSimple && b.isSimple
  | _ => false

def Op.isSimple : Op → Bool
  | .assign _ v => v.isSimple
  | .replace place v => place.isSimple && v.isSimple
  | .unique place => place.isSimple
  | .release _ => true

def End.isSimple : End → Bool
  | .goto _ | .return | .stop | .unreachable => true
  | .branch _ _ v => v.isSimple
  | .switch _ _ place _ => place.isSimple

section
variable (c : Context)

/-- Bits that nobody counts must not point at anything. -/
def bitsOnly (v : V) : Run Unit := if v.refs.isEmpty then pure () else throw .types

/-! ## Types -/

/-- The type of a part. -/
def stepType (ty : Nat) (step : Step) : Option Nat :=
  match step, c.shape ty with
  | .inside, .box contents => some contents
  | .field n, .record fields => fields[n]?.map (·.ty)
  | .element _, .vec element | .element _, .array element _ => some element
  | .value case n, .enum _ cases => (cases[case]?.bind (·.values[n]?)).map (·.ty)
  | .part ty, .enum _ _ => some ty
  | _, _ => none

def typeAt (ty : Nat) : List Step → Option Nat
  | [] => some ty
  | step :: path => (stepType c ty step).bind fun ty => typeAt ty path

def placeType (place : Place) : Option Nat := place.root.bind fun id => typeAt c (c.var id).ty place.path

/-- Which case a value has, by the number that it starts with. -/
def caseOf (ty : Nat) (tag : Int) : Option Nat := match c.shape ty with
  | .enum _ cases => cases.findIdx? (·.number = tag)
  | _ => none

/-- The type of what is made, which can be put into a box right away. -/
def builtShape (ty : Nat) : Shape := match c.shape ty with
  | .box contents => c.shape contents
  | shape => shape

/-! ## Places

The value of an enum is a record with its number, and then the values of its case. A `Vec` is a pointer to a record with all elements, and an
`Array` is that record itself. -/

def Loc.down (loc : Loc) (n : Nat) : Loc := ⟨loc.base, loc.path ++ [n]⟩

namespace Mem

/-- The number of an element. -/
def index (m : Mem) : Index → Run Nat
  | .const n => if n < 0 then throw .stop else pure n.toNat
  | .var id => match m.loc id with
    | some (.num n) => if n < 0 then throw .stop else pure n.toNat
    | some _ => throw .types
    | none => throw .memory

/-- What a pointer leads to. With `alone`, nobody else may have it. -/
def deref (m : Mem) (alone : Bool) (loc : Loc) : Run Loc := do
  match ← m.at? loc with
  | .ref a => if alone && m.count a ≠ 1 then throw .memory else pure ⟨.obj a, []⟩
  | _ => throw .types

/-- The case of a value, whose type is `ty`. -/
def tag (m : Mem) (ty : Nat) (loc : Loc) : Run Nat := do
  match ← m.at? (loc.down 0) with
  | .tag n => match caseOf c ty n with
    | some found => pure found
    | none => throw .types
  | _ => throw .types

def element (m : Mem) (loc : Loc) (n : Nat) : Run Loc := match m.at? (loc.down n) with
  | .ok _ => pure (loc.down n)
  | .error .memory => throw .memory
  | .error _ => throw .stop

/-- One step on the way to a place, from something of type `ty`. -/
def step (m : Mem) (alone : Bool) (loc : Loc) (ty : Nat) : Step → Run Loc
  | .inside => m.deref alone loc
  | .field n => pure (loc.down n)
  | .value case n => do if (← m.tag c ty loc) = case then pure (loc.down (n + 1)) else throw .memory
  -- It really has to be one of these types.
  | .part part => do
    let _ ← m.tag c ty loc
    match ← m.at? (loc.down 0) with
    | .tag n => if (caseOf c part n).isSome then pure loc else throw .memory
    | _ => throw .types
  | .element index => do
    let n ← m.index index
    match c.shape ty with
    | .vec _ => do m.element (← m.deref alone loc) n
    | _ => m.element loc n

def go (m : Mem) (alone : Bool) (loc : Loc) (ty : Nat) : List Step → Run Loc
  | [] => pure loc
  | step :: path => match stepType c ty step with
    | none => throw .types
    | some next => do go m alone (← m.step c alone loc ty step) next path

def locate (m : Mem) (alone : Bool) (place : Place) : Run Loc :=
  match place.root with
  | some id => m.go c alone ⟨.var id, []⟩ (c.var id).ty place.path
  | none => throw .types

def read (m : Mem) (place : Place) : Run V := do m.at? (← m.locate c false place)

/-- The case of the value at a place. -/
def caseAt (m : Mem) (place : Place) : Run Nat := do
  let loc ← m.locate c false place
  match placeType c place with
  | some ty => m.tag c ty loc
  | none => throw .types

end Mem

namespace Mem

/-- The value of an operand, which has an owner then. `n` is the number that a constant stands for. That can also be the address of a text, which is
always there, and which nobody counts. -/
def operand (m : Mem) (n : Int) : Operand → Run (Mem × V)
  | .copy place => do
    let v ← m.read c place
    -- Copying what is not counted does not count anything.
    if ((placeType c place).map c.counted).getD true then pure (← m.retain v.refs, v)
    else do bitsOnly v; pure (m, v)
  | .move id => match m.loc id with
    | some v => pure (m.setLoc id none, v)
    | none => throw .memory
  | .const _ _ => pure (m, .num n)

/-- Every constant can be another number. -/
def operands (m : Mem) (n : Nat → Int) : List Operand → Run (Mem × List V)
  | [] => pure (m, [])
  | item :: items => do
    let (m, v) ← m.operand c (n 0) item
    let (m, vs) ← m.operands (fun i => n (i + 1)) items
    pure (m, v :: vs)

def input (m : Mem) : Input → Run Unit
  | .read place => do let _ ← m.read c place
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

/-- The elements of a `Vec` are on the heap. -/
def buildList (m : Mem) (id : Nat) (v : V) : Mem × V :=
  match c.shape (c.var id).ty with
  | .vec _ => let (m, a) := m.alloc v; (m, .ref a)
  | _ => (m, v)

/-- `n 0` is the number that comes out of a computation. It can be any. -/
def value (m : Mem) (n : Nat → Int) (id : Nat) : Value → Run (Mem × V)
  | .use v => m.operand c (n 0) v
  | .borrow place => do pure (m, ← m.read c place)
  | .record items => do
    let (m, vs) ← m.operands c n items
    pure (m.build c id (.ofList vs))
  | .case case items => do
    let (m, vs) ← m.operands c n items
    match builtShape c (c.var id).ty with
    | .enum _ cases => match cases[case]? with
      | some case => pure (m.build c id (.cons (.tag case.number) (.ofList vs)))
      | none => throw .types
    | _ => throw .types
  | .list items => do
    let (m, vs) ← m.operands c n items
    pure (m.buildList c id (.ofList vs))
  | .widen v => m.operand c (n 0) v
  | .func symbol => pure (m, .code symbol)
  -- The function, and then everything that it has captured.
  | .closure symbol args => do
    let (m, vs) ← m.operands c n (args.filterMap (·.own?))
    pure (let (m, a) := m.alloc (.cons (.code symbol) (.ofList vs)); (m, .ref a))
  | .length place => do let _ ← m.read c place; pure (m, .num (n 0))
  | .boxed v => do
    let (m, v) ← m.operand c (n 0) v
    pure (let (m, a) := m.alloc v; (m, .ref a))
  | .negate v | .not v | .convert v => do m.input c v; pure (m, .num (n 0))
  | .binary _ a b => do
    m.input c a
    m.input c b
    match c.shape (c.var id).ty with
    -- The characters are something without pointers.
    | .text => pure (let (m, a) := m.alloc (.num (n 0)); (m, .ref a))
    | _ => pure (m, .num (n 0))
  | _ => throw .types

def op (m : Mem) (n : Nat → Int) : Op → Run Mem
  | .assign id v => do
    let (m, v) ← m.value c n id v
    m.store c id v
  | .replace place v => do
    let (m, new) ← m.operand c (n 0) v
    let loc ← m.locate c true place
    let old ← m.at? loc
    if let .tag _ := old then throw .types
    -- Bits that nobody counts stay like that.
    if !(place.root.any fun id => c.counted (c.var id).ty) then bitsOnly new
    let m ← m.put loc new
    pure (m.setPending (old.refs ++ m.pending))
  | .unique place => do
    let loc ← m.locate c true place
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

end

end Mir
