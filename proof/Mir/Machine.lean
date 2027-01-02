import Mir.Check

/-!
What a program does to memory: a heap whose objects count their owners, and variables that hold values.

A statement that reads a value of another case than the one that is there, touches memory which was released, releases something twice, uses a variable without a value or changes what others can
see is a `Fault.memory`. `Theorem.lean` proves that this never happens in a program that the checker accepts. A `Fault.types` means that a
value has another shape than its type says. This is not about that. With a `Fault.stop`, the program ends with a message.
-/

namespace Mir

inductive Base where
  /-- The variables of all functions that run are numbered. Those of a function that is called come after the ones of its caller. -/
  | var (id : Nat)
  | obj (a : Nat)
  deriving DecidableEq, Repr

/-- A record is a list of its fields. So its parts are always at the same place, whatever is next to them. -/
inductive V where
  | num (n : Int)
  /-- Which case a value has. That is no number that a program can change on its own. -/
  | tag (n : Int)
  /-- A function. -/
  | code (symbol : String)
  /-- The address of something that can be changed there. It says if there are only bits that nobody counts. -/
  | addr (base : Base) (path : List Nat) (isBits : Bool)
  /-- A function that somebody else has, and that is only called. -/
  | view (v : V)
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
  | num _ | tag _ | code _ | addr _ _ _ | view _ => 0
  | ref b => if a = b then 1 else 0
  | nil => 0
  | cons h t => occ a h + occ a t

def refs : V → List Nat
  | num _ | tag _ | code _ | addr _ _ _ | view _ => []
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

/-- The addresses that whoever has a value can use. -/
def addrs : V → List (Base × List Nat × Bool)
  | addr base path isBits => [(base, path, isBits)]
  | view v => addrs v
  | cons h t => addrs h ++ addrs t
  | _ => []

/-- The functions of others in it. -/
def views : V → List V
  | view v => v :: views v
  | cons h t => views h ++ views t
  | _ => []

/-- Whether there is neither of them in it. -/
def isData : V → Bool
  | addr _ _ _ | view _ => false
  | cons h t => h.isData && t.isData
  | _ => true

/-- Whether nobody has to count anything in it. -/
def isBits (v : V) : Bool := v.refs.isEmpty && v.isData

/-- Whether it is the number of a case, which is no value of its own. -/
def isTag : V → Bool
  | tag _ => true
  | _ => false

/-- What a function has got from another one. -/
def seen : V → V
  | view v => v
  | v => v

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

/-- A function that runs: where its variables start. -/
structure Site extends Context where
  off : Nat

instance : Coe Site Context := ⟨Site.toContext⟩

/-- The number of a variable among those of all functions. -/
def Site.slot (c : Site) (id : Nat) : Nat := c.off + id

section
variable (c : Context)

/-- Bits that nobody counts must not point at anything. -/
def bitsOnly (v : V) : Run Unit := if v.isBits then pure () else throw .types
def fits (isBits : Bool) (v : V) : Run Unit := if isBits then bitsOnly v else pure ()
def need (ok : Bool) (fault : Fault) : Run Unit := if ok then pure () else throw fault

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

/-- Whether an argument is given away. -/
def Arg.isOwn : Arg → Bool
  | .own _ => true
  | _ => false

def Loc.down (loc : Loc) (n : Nat) : Loc := ⟨loc.base, loc.path ++ [n]⟩

end

section
variable (c : Site)

namespace Mem

/-- The number of an element. -/
def index (m : Mem) : Index → Run Nat
  | .const n => if n < 0 then throw .stop else pure n.toNat
  | .var id => match m.loc (c.slot id) with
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
  match (← m.at? loc).field 0 with
  | some (.tag n) => match caseOf c ty n with
    | some found => pure found
    | none => throw .types
  | _ => throw .types

def element (m : Mem) (loc : Loc) (n : Nat) : Run Loc := do
  if ((← m.at? loc).field n).isSome then pure (loc.down n) else throw .stop

/-- One step on the way to a place, from something of type `ty`. -/
def step (m : Mem) (alone : Bool) (loc : Loc) (ty : Nat) : Step → Run Loc
  | .inside => m.deref alone loc
  | .field n => pure (loc.down n)
  | .value case n => do if (← m.tag c ty loc) = case then pure (loc.down (n + 1)) else throw .memory
  -- It really has to be one of these types.
  | .part part => do
    let _ ← m.tag c ty loc
    match (← m.at? loc).field 0 with
    | some (.tag n) => if (caseOf c part n).isSome then pure loc else throw .memory
    | _ => throw .types
  | .element index => do
    let n ← m.index c index
    match c.shape ty with
    | .vec _ => do m.element (← m.deref alone loc) n
    | _ => m.element loc n

def go (m : Mem) (alone : Bool) (loc : Loc) (ty : Nat) : List Step → Run Loc
  | [] => pure loc
  | step :: path => match stepType c ty step with
    | none => throw .types
    | some next => do go m alone (← m.step c alone loc ty step) next path

/-- Where the value of a variable is, or what a pointer points at. -/
def start (m : Mem) (id : Nat) : Run Loc :=
  if c.isPointer id then match m.loc (c.slot id) with
    | some (.addr base path _) => pure ⟨base, path⟩
    | some _ => throw .types
    | none => throw .memory
  else pure ⟨.var (c.slot id), []⟩

def locate (m : Mem) (alone : Bool) (place : Place) : Run Loc :=
  match place.root with
  | some id => do m.go c alone (← m.start c id) (c.var id).ty place.path
  | none => throw .types

/-- Whether nothing in a place can be counted, whatever its type says: the variable that it is a part of is never released. -/
def isBitsAt (m : Mem) (place : Place) : Bool := place.root.any fun id =>
  if c.isPointer id then match m.loc (c.slot id) with
    | some (.addr _ _ isBits) => isBits
    | _ => true
  else !c.counted (c.var id).ty

def read (m : Mem) (place : Place) : Run V := do
  let v ← m.at? (← m.locate c false place)
  fits ((placeType c place).any (!c.counted ·)) v
  pure v

/-- The address of a place. -/
def address (m : Mem) (place : Place) : Run V := do
  let loc ← m.locate c true place
  need (!(← m.at? loc).isTag) .types
  pure (.addr loc.base loc.path (m.isBitsAt c place))

/-- The case of the value at a place. -/
def caseAt (m : Mem) (place : Place) : Run Nat := do
  let loc ← m.locate c false place
  match placeType c place with
  | some ty => m.tag c ty loc
  | none => throw .types

/-- The value of an operand, which has an owner then. `n` is the number that a constant stands for. That can also be the address of a text, which is
always there, and which nobody counts. -/
def operand (m : Mem) (n : Int) : Operand → Run (Mem × V)
  | .copy place => do
    let v ← m.read c place
    -- Nobody may have two functions that change the same.
    if v.isData then pure (← m.retain v.refs, v) else throw .memory
  | .move id => match m.loc (c.slot id) with
    | some v => pure (m.setLoc (c.slot id) none, v)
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
def store (m : Mem) (id : Nat) (v : V) : Run Mem := do
  fits (!c.isPointer id && !c.counted (c.var id).ty) v
  need (!(c.isOwner id && (m.loc (c.slot id)).isSome)) .memory
  pure (m.setLoc (c.slot id) (some v))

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

/-- What is given away in a call, one after the other. The others are only looked at when all of that is done. -/
def owns (m : Mem) (n : Nat → Int) : List Arg → Run (Mem × List V)
  | [] => pure (m, [])
  | arg :: args => do
    let (m, v) ← match arg with
      | .own v => m.operand c (n 0) v
      | _ => pure (m, .num (n 0))
    let (m, vs) ← m.owns (fun i => n (i + 1)) args
    pure (m, v :: vs)

/-- The value of an argument. `v` is what is given away. -/
def look (m : Mem) (isCaptured : Bool) (v : V) : Arg → Run V
  | .own _ | .borrow (.const _ _) => pure v
  | .borrow (.read place) => do let v ← m.read c place; pure (if isCaptured then .view v else v)
  | .mut place => m.address c place
  -- A program has the address of the function. It stays there and does not change, so this is the same.
  | .lend place => do let v ← m.read c place; pure (if isCaptured then .view v else v)

def looks (m : Mem) (isCaptured : Bool) : List Arg → List V → Run (List V)
  | arg :: args, v :: vs => do
    let v ← m.look c isCaptured v arg
    let vs ← m.looks isCaptured args vs
    pure (v :: vs)
  | _, _ => pure []

/-- Everything that somebody gets who is called, or a function that is made. -/
def pass (m : Mem) (n : Nat → Int) (isCaptured : Bool) (args : List Arg) : Run (Mem × List V) := do
  let (m, vs) ← m.owns c n args
  pure (m, ← m.looks c isCaptured args vs)

/-- `n 0` is the number that comes out of a computation. It can be any. -/
def value (m : Mem) (n : Nat → Int) (id : Nat) : Value → Run (Mem × V)
  | .use v | .widen v => m.operand c (n 0) v
  | .borrow place => do pure (m, ← m.read c place)
  | .address place => do pure (m, ← m.address c place)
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
  | .func symbol => pure (m, .code symbol)
  -- The function, and then everything that it has captured.
  | .closure symbol args => do
    let (m, vs) ← m.pass c n true args
    -- One that changes something cannot be copied, and neither can one that is made to be lent. So nobody counts their owners.
    if args.all (·.isOwn) && !(c.var id).isLent then pure (let (m, a) := m.alloc (.cons (.code symbol) (.ofList vs)); (m, .ref a))
    else pure (m, .cons (.code symbol) (.ofList vs))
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
  -- See `Request`.
  | .call _ _ => throw .types

def op (m : Mem) (n : Nat → Int) : Op → Run Mem
  | .assign id v => do
    let (m, v) ← m.value c n id v
    m.store c id v
  | .replace place v => do
    let (m, new) ← m.operand c (n 0) v
    let loc ← m.locate c true place
    let old ← m.at? loc
    need (!new.isTag && !old.isTag) .types
    -- Bits that nobody counts stay like that.
    fits (m.isBitsAt c place) new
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
  | .release id => match m.loc (c.slot id) with
    | some v => pure ((m.setLoc (c.slot id) none).setPending (v.refs ++ m.pending))
    | none => throw .memory

end Mem

end

end Mir
