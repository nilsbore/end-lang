import Mir.Syntax

/-!
Checks that a function cannot use memory wrongly. These are the rules of `src/mir/check.rs`, written down a second time.

`check` relies on the states at the starts of the blocks, which the compiler has found. It does not have to search for anything, so it goes
through every block once.
-/

namespace Mir

abbrev Checked := Except String

def forAll {α : Type} (check : α → Checked Unit) : List α → Checked Unit
  | [] => pure ()
  | a :: rest => do check a; forAll check rest

def unless' (ok : Bool) (message : String) : Checked Unit := if ok then pure () else throw message

/-! ## Paths -/

/-- How two paths from the same variable are related. If that is not clear, one can be a part of the other in both ways. -/
inductive Relation where
  | contains | isPart | disjoint | unclear
  deriving DecidableEq, Repr

def relation : List Step → List Step → Relation
  | [], _ => .contains
  | _ :: _, [] => .isPart
  | a :: as, b :: bs =>
    match a, b with
    | .field m, .field n => if m = n then relation as bs else .disjoint
    | .value c m, .value d n => if c = d then (if m = n then relation as bs else .disjoint) else .unclear
    -- Nobody knows if they are the same element.
    | .element _, .element _ => relation as bs
    | a, b => if a = b then relation as bs else .unclear

/-- An `A | B | C` that is seen as an `A | B` is still in the same place. -/
def bare (path : List Step) : List Step := path.filter fun | .part _ => false | _ => true

/-- Whether a variable is the position of an element on the way to a place. -/
def Place.isIndexedBy (place : Place) (id : Nat) : Bool := place.path.contains (.element (.var id))

def Place.overlaps (a b : Place) : Bool := a.root = b.root && relation (bare a.path) (bare b.path) ≠ .disjoint

/-- Whether `b` can be `a`, or a part of it. -/
def Place.contains (a b : Place) : Bool :=
  a.root = b.root && (relation (bare a.path) (bare b.path) = .contains || relation (bare a.path) (bare b.path) = .unclear)

def Place.mentions (place : Place) (id : Nat) : Bool :=
  place.root = some id || place.isIndexedBy id

def Place.vars (place : Place) : List Nat :=
  place.root.toList ++ place.path.filterMap fun | .element (.var id) => some id | _ => none

/-! ## Types -/

structure Context where
  types : Array Ty
  signatures : String → Option Signature
  /-- What the function values of functions without a name capture. -/
  captures : String → Option (List Param)
  function : Function

namespace Context

variable (c : Context)

def type (ty : Nat) : Ty := c.types.getD ty default
def shape (ty : Nat) : Shape := (c.type ty).shape
def counted (ty : Nat) : Bool := (c.type ty).counted

mutual
/-- Whether values of two types look the same. A type that contains itself is the same if everything else in it is. -/
def alike (fuel : Nat) (assumed : List (Nat × Nat)) (a b : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if a = b || assumed.contains (a, b) then true
    else if (c.type a).size ≠ (c.type b).size || c.counted a ≠ c.counted b then false
    else
      let assumed := (a, b) :: assumed
      match c.shape a, c.shape b with
      | .plain m, .plain n => m = n
      | .text, .text => true
      | .handle, .handle => true
      | .box a, .box b => alike fuel assumed a b
      | .vec a, .vec b => alike fuel assumed a b
      | .array a m, .array b n => m = n && alike fuel assumed a b
      | .record a, .record b => alikeFields fuel assumed a b
      | .enum s a, .enum t b => s = t && alikeCases fuel assumed a b
      | .func a, .func b => a.givesMut = b.givesMut && alikeParams fuel assumed a.params b.params && alike fuel assumed a.result b.result
      | _, _ => false

def alikeFields (fuel : Nat) (assumed : List (Nat × Nat)) (a b : List Field) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match a, b with
    | [], [] => true
    | a :: as, b :: bs => a.offset = b.offset && alike fuel assumed a.ty b.ty && alikeFields fuel assumed as bs
    | _, _ => false

def alikeCases (fuel : Nat) (assumed : List (Nat × Nat)) (a b : List Case) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match a, b with
    | [], [] => true
    | a :: as, b :: bs => a.number = b.number && alikeFields fuel assumed a.values b.values && alikeCases fuel assumed as bs
    | _, _ => false

def alikeParams (fuel : Nat) (assumed : List (Nat × Nat)) (a b : List Param) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match a, b with
    | [], [] => true
    | a :: as, b :: bs =>
      a.kind = b.kind && a.isLent = b.isLent && alike fuel assumed a.ty b.ty && alikeParams fuel assumed as bs
    | _, _ => false
end

def same (a b : Nat) : Bool := a = b || c.alike 10000 [] a b
def sameFields (a b : List Field) : Bool := c.alikeFields 10000 [] a b

def sameSignature (a b : Signature) : Bool :=
  a.givesMut = b.givesMut && c.alikeParams 10000 [] a.params b.params && c.same a.result b.result

def expect (found expected : Nat) : Checked Unit :=
  if c.same found expected then pure () else throw s!"a `{(c.type found).name}` is not a `{(c.type expected).name}`"

def var (id : Nat) : Param := c.function.locals.getD id default

/-- Whether somebody has to release the value of this variable. -/
def isOwner (id : Nat) : Bool := (c.var id).kind = .owned && c.counted (c.var id).ty

/-- Whether the variable has the address of something that it can change. Others that are lent are functions. -/
def isPointer (id : Nat) : Bool := (c.var id).kind = .pointer && !(c.var id).isLent

/-- Whether the value of a variable belongs to somebody else, who does not want it to change. That includes functions that are lent, which are only called. -/
def onlyReads (id : Nat) : Bool := (c.var id).kind = .borrowed || (c.var id).isLent

/-- Whether this is a function that may be in a variable, and not on the heap. So nobody gets a copy, but everybody can call it, as long as it changes nothing. -/
def isLent (place : Place) : Bool := place.root.any fun id => (c.var id).isLent

/-- Whether the variable has a value from the start. -/
def isGiven (id : Nat) : Bool := id < c.function.signature.params.length || c.function.captures.contains id

end Context

/-! ## What is known about places -/

namespace State

/-- Whether a place is in a case that its value cannot have. `before` is the path up to here. -/
def excluded (s : State) (root : Option Nat) (before : List Step) : List Step → Bool
  | [] => false
  | step :: rest =>
    (match step with
      | .value case _ => (s.cases.lookup ⟨root, before⟩).any fun possible => !possible.contains case
      | _ => false)
    || s.excluded root (before ++ [step]) rest

def isExcluded (s : State) (place : Place) : Bool := s.excluded place.root [] place.path

/-- Whether the value of a variable is a function that can change variables. Nobody may have a copy of it. -/
def carries (s : State) (place : Place) : Bool := s.loans.any fun (id, loan) => place.root = some id && loan.kind = .changes

/-- What was known about a variable, and about elements at its position. -/
def forget (s : State) (id : Nat) : State :=
  { s with alone := s.alone.filter (!·.mentions id), cases := s.cases.filter (!·.1.mentions id) }

/-- There can be other owners of what is in this place from now on. -/
def shared (s : State) (place : Place) : State := { s with alone := s.alone.filter (!place.contains ·) }

/-- The variable of a place can be the position of an element. -/
def unindexed (s : State) (place : Place) : State :=
  { s with alone := s.alone.filter (!place.root.any ·.isIndexedBy), cases := s.cases.filter (!place.root.any ·.1.isIndexedBy) }

/-- Something else can be in this place from now on. -/
def changed (s : State) (place : Place) : State :=
  -- It can also be the position of an element.
  let isStill := fun (known : Place) => !place.contains known && !place.root.any known.isIndexedBy
  { s with alone := s.alone.filter isStill, cases := s.cases.filter (isStill ·.1) }

end State

section
variable (c : Context)

/-- The cases of a place, if something is known. `step` leads there from a place of type `whole`, about which `known` is known. -/
def possible (s : State) (place : Place) (step : Option Step) (whole : Nat) (known : Option (List Nat)) : Option (List Nat) :=
  if s.isExcluded place then some []
  else match s.cases.lookup place, step with
    | some found, _ => some found
    | none, some (.part ty) => match c.shape ty, c.shape whole, known with
      | .enum _ parts, .enum _ cases, some known =>
        let numbers := known.filterMap fun case => cases[case]?.map (·.number)
        some <| (List.range parts.length).filter fun part => (parts[part]?.map (·.number)).any numbers.contains
      | _, _, _ => none
    | none, _ => none

/-- Whether something can be the position of an element. -/
def isPosition (s : State) : Index → Bool
  | .const _ => true
  | .var id =>
    let isNumber := match c.shape (c.var id).ty with
      | .plain llvm => llvm.startsWith "i" && llvm ≠ "i1"
      | _ => false
    s.live.contains id && !s.stale.contains id && isNumber && (c.var id).kind ≠ .pointer

/-- The type after a step from a place of type `ty`, where `known` are the cases that its value can have. -/
def next (s : State) (ty : Nat) (known : Option (List Nat)) (step : Step) : Checked Nat :=
  match step, c.shape ty with
  | .inside, .box contents => pure contents
  | .field n, .record fields => match fields[n]? with
    | some field => pure field.ty
    | none => throw "there is no such field"
  | .element index, .vec element | .element index, .array element _ => do
    unless' (isPosition c s index) "this is no position of an element"
    pure element
  | .value case n, .enum _ cases => match cases[case]?.bind (·.values[n]?) with
    | some field =>
      let isRight := match known with
        | some known => known.all (· = case)
        | none => cases.length = 1
      if isRight then pure field.ty else throw s!"a value can have another case than {case}"
    | none => throw "there is no such case"
  | .part ty, .enum _ cases => match c.shape ty with
    | .enum _ parts =>
      let fits := fun case => (cases[case]?).any fun case =>
        parts.any fun part => part.number = case.number && c.sameFields part.values case.values
      if (known.getD (List.range cases.length)).all fits then pure ty else throw "a value can be something else"
    | _ => throw "this is no part"
  | _, _ => throw s!"a `{(c.type ty).name}` has no such part"

/-- The type of a place that can be read, and the cases that its value can have. The path is reversed, so that the last step comes first. -/
def walk (s : State) (id : Nat) : List Step → Checked (Nat × Option (List Nat))
  | [] => pure ((c.var id).ty, possible c s ⟨some id, []⟩ none 0 none)
  | step :: before => do
    let (whole, known) ← walk s id before
    let ty ← next c s whole known step
    pure (ty, possible c s ⟨some id, (step :: before).reverse⟩ step whole known)

/-- The type of a place that can be read. -/
def read (s : State) (place : Place) : Checked Nat :=
  match place.root with
  | none => throw "this belongs to the caller"
  | some id =>
    if !s.live.contains id then throw s!"variable {id} has no value, or it is not valid any more"
    else if s.stale.contains id then throw s!"something else has used what the function in variable {id} changes"
    else if !place.path.isEmpty && (s.carries place || (c.var id).isLent) then throw "a function has no parts"
    else return (← walk c s id place.path.reverse).1

/-- Whether nobody else can see what is on the way to a place. `before` is the path up to here. -/
def aloneOnTheWay (s : State) (id : Nat) (before : List Step) : List Step → Bool
  | [] => true
  | step :: rest =>
    (match step with
      | .inside => s.alone.contains ⟨some id, before⟩
      -- The elements of an `Array` are where it is.
      | .element _ => match walk c s id before.reverse with
        | .ok (ty, _) => match c.shape ty with
          | .array _ _ => true
          | _ => s.alone.contains ⟨some id, before⟩
        | .error _ => false
      | _ => true)
    && aloneOnTheWay s id (before ++ [step]) rest

/-- The type of a place that can be changed. -/
def write (s : State) (place : Place) : Checked Nat :=
  match place.root with
  | none => throw "this belongs to the caller"
  | some id =>
    if c.onlyReads id then throw s!"variable {id} is only borrowed"
    else do
      let ty ← read c s place
      if !aloneOnTheWay c s id [] place.path then throw s!"others can see a change in variable {id}" else pure ty

/-! ## What happens to other variables -/

inductive Use where
  | read | write
  /-- What is on the heap is replaced by a copy. -/
  | alone
  deriving DecidableEq

def Loan.conflicts (loan : Loan) (place : Place) (use : Use) : Bool :=
  match use, loan.kind with
  | .read, .like => false
  | .alone, .like => loan.place.contains place
  -- Positions of elements are read, whatever happens to those.
  | _, kind => loan.place.overlaps place || kind ≠ .like && loan.place.root.any place.isIndexedBy

/-- These variables cannot be used any more, and neither can what comes from them. -/
def invalidate (s : State) : (fuel : Nat) → List Nat → State
  | _, [] => s
  -- That is always enough. If not, nothing can be used any more, except for what has to be released.
  | 0, _ => { live := s.live.filter fun id => (c.var id).kind = .owned, stale := s.live }
  | fuel + 1, id :: rest =>
    if !s.live.contains id || s.stale.contains id then invalidate s fuel rest
    else
      let derived := (s.loans.filter fun (_, loan) => loan.place.root = some id).map (·.1)
      let ended :=
        -- An owner still has to be released.
        if (c.var id).kind = .owned then { s with stale := id :: s.stale }
        else { s with live := s.live.filter (· ≠ id), loans := s.loans.filter (·.1 ≠ id) }
      invalidate (ended.forget id) fuel (derived ++ rest)

/-- Enough for every variable, and all that comes from it. -/
def fuel (s : State) : Nat := (s.live.length + 1) * (s.loans.length + 2)

def touch (s : State) (place : Place) (use : Use) : State :=
  invalidate c s (fuel s) ((s.loans.filter fun (_, loan) => loan.conflicts place use).map (·.1))

/-- Whether all variables of a place can be used. -/
def valid (s : State) (place : Place) : Bool := place.vars.all fun id => s.live.contains id && !s.stale.contains id

/-- To use a place, if that does not end what it comes from. -/
def use (s : State) (place : Place) (use : Use) : Checked State := do
  let s := touch c s place use
  unless' (valid s place) "it comes from itself"
  pure s

/-- Somebody else gets what is in a place, or uses a function that changes something. -/
def look (s : State) (place : Place) : Checked State := return (← use c s place (if s.carries place then .write else .read)).shared place

/-- A place gets another value. -/
def change (s : State) (place : Place) : Checked State := return (← use c s place .write).changed place

def endLoans (s : State) (id : Nat) : State :=
  invalidate c s (fuel s) ((s.loans.filter fun (_, loan) => loan.place.root = some id).map (·.1))

/-- An owned variable has no value any more. -/
def gone (s : State) (id : Nat) : State :=
  let s := (touch c s ⟨some id, []⟩ .write).forget id
  { s with live := s.live.filter (· ≠ id), stale := s.stale.filter (· ≠ id), loans := s.loans.filter (·.1 ≠ id) }

/-! ## Values -/

def constant (k : Constant) (ty : Nat) : Checked Nat :=
  let fits := match k, c.shape ty with
    | .text, .text => true
    | .bool, .plain llvm => llvm = "i1"
    | .float, .plain llvm => llvm = "float" || llvm = "double"
    | .int, .plain llvm | .char, .plain llvm => llvm.startsWith "i" && llvm ≠ "i1"
    | _, _ => false
  if fits then pure ty else throw "this constant has another type"

abbrev Loans := List Loan

/-- The type of what is given away, and the loans that go with it. -/
def operand (s : State) : Operand → Checked (State × Nat × Loans)
  | .const k ty => do pure (s, ← constant c k ty, [])
  | .copy place => do
    let ty ← read c s place
    if !c.counted ty then pure (← use c s place .read, ty, [])
    else if s.carries place || c.isLent place then throw "a function that is only lent cannot be copied"
    else pure (← look c s place, ty, [])
  | .move id => do
    let ty ← read c s ⟨some id, []⟩
    if (c.var id).kind ≠ .owned then throw s!"variable {id} does not own its value"
    unless' (!(c.var id).isLent) s!"the function in variable {id} cannot leave it"
    let s ← use c s ⟨some id, []⟩ .write
    pure (gone c s id, ty, (s.loans.filter (·.1 = id)).map (·.2))

def input (s : State) : Input → Checked (State × Nat)
  | .const k ty => do pure (s, ← constant c k ty)
  | .read place => do
    let ty ← read c s place
    pure (← use c s place .read, ty)

def plain (s : State) (value : Input) : Checked (State × String) := do
  let (s, ty) ← input c s value
  match c.shape ty with
  | .plain llvm => pure (s, llvm)
  | _ => throw "this is no number"

/-- Something that becomes a part of another value, or belongs to another function. That is no place for a function that changes variables. -/
def whole (s : State) (o : Operand) (expected : Nat) : Checked State := do
  let (s, found, loans) ← operand c s o
  c.expect found expected
  if !loans.isEmpty then throw "a function that changes variables can only be lent"
  pure s

def operands (s : State) : List Operand → List Nat → Checked State
  | [], [] => pure s
  | item :: items, ty :: types => do operands (← whole c s item ty) items types
  | _, _ => throw "it has other parts"

/-- Whether nothing in the first list has to do with something else. -/
def pairs : List Place → List Place → Bool
  | [], _ => true
  | place :: rest, read => (rest ++ read).all (!place.overlaps ·) && pairs rest read

/-- While a function runs, nothing that it can change may be used by another argument. -/
def apart (s : State) (changed read : List Place) : Checked Unit := do
  unless' (pairs changed read) "something is changed, but also used by another argument"
  unless' ((changed ++ read).all fun place => (Mir.read c s place).isOk) "an argument comes from what another argument uses"
  -- Another argument can also have got a copy of what is around it.
  unless' (changed.all fun place => (write c s place).isOk || place.root.any c.onlyReads) "another argument can see a change"

/-- What somebody gets who is called, or a function without a name that is made. The places that it can change, and those that it only sees. -/
def pass (isCaptured : Bool) (s : State) : List Arg → List Param → Checked (State × List Place × List Place)
  | [], [] => pure (s, [], [])
  | arg :: args, param :: params => do
    match arg with
    | .own value => do
      unless' (param.kind = if isCaptured then .borrowed else .owned) "this is passed in the wrong way"
      pass isCaptured (← whole c s value param.ty) args params
    | .borrow (.const k ty) => do
      unless' (param.kind = .borrowed && !isCaptured) "this is passed in the wrong way"
      c.expect (← constant c k ty) param.ty
      pass isCaptured s args params
    -- Only functions that are lent themselves can capture something that others have.
    | .borrow (.read place) => do
      unless' (param.kind = .borrowed && (!isCaptured || param.isLent)) "this is passed in the wrong way"
      c.expect (← read c s place) param.ty
      unless' (!s.carries place && (param.isLent || !c.isLent place)) "this function can only be lent"
      let (s, changed, read) ← pass isCaptured (← look c s place) args params
      pure (s, changed, place :: read)
    | .mut place => do
      unless' (param.kind = .pointer && !param.isLent) "this is passed in the wrong way"
      c.expect (← write c s place) param.ty
      unless' (!s.carries place) "a function that changes variables can only be lent"
      let (s, changed, read) ← pass isCaptured (← change c s place) args params
      pure (s, place :: changed, read)
    -- A function that is lent is only called, and never replaced. So this also works if it is only borrowed here.
    | .lend place => do
      unless' (param.kind = .pointer && param.isLent) "this is passed in the wrong way"
      c.expect (← read c s place) param.ty
      -- Two others cannot have the same one, since the first could call it while it changes something itself.
      if s.carries place then do
        let (s, changed, read) ← pass isCaptured (← change c s place) args params
        pure (s, place :: changed, read)
      else do
        let (s, changed, read) ← pass isCaptured (← look c s place) args params
        pure (s, changed, place :: read)
  | _, _ => throw "this needs another number of values"

/-- What a function can change that has captured these. -/
def Arg.loan? : Arg → Option Loan
  | .mut place | .lend place => some ⟨.changes, place⟩
  | _ => none

/-- The place that is only read, by a function that has captured it. -/
def Arg.seen? : Arg → Option Loan
  | .borrow (.read place) => some ⟨.like, place⟩
  | _ => none

/-- The loans of a new function without a name. -/
def captured (args : List Arg) : Loans := args.filterMap (·.loan?) ++ args.filterMap (·.seen?)

def Value.isClosure : Value → Bool
  | .closure _ _ => true
  | _ => false

/-- What can be made in place, on the heap. -/
def built (ty : Nat) : Shape := match c.shape ty with
  | .box contents => c.shape contents
  | shape => shape

def isNumber (ty : Nat) (llvm : String) : Bool := match c.shape ty with
  | .plain other => other = llvm
  | _ => false

/-- The loans of a variable that borrows from a place. -/
def borrowed (s : State) (place : Place) : Loans := match place.root with
  | some id =>
    -- Whoever calls one of the two, it is the same function.
    if s.carries place then [⟨.changes, place⟩]
    else if c.isLent place then [⟨.like, place⟩]
    -- The bits are those of what a borrowed variable came from itself.
    else if (c.var id).kind = .borrowed then (s.loans.filter (·.1 = id)).map fun (_, loan) =>
      if loan.kind = .like then { loan with place := ⟨loan.place.root, loan.place.path ++ place.path⟩ } else loan
    else [⟨.like, place⟩]
  | none => []

/-- The signature of what is called. What a function has captured comes with its value, so it is not called by its name. A function that is a value is lent to itself, as its first
argument. -/
def signatureOf (s : State) (args : List Arg) : Callee → Checked Signature
  | .func symbol => match c.signatures symbol with
    | some found => do
      unless' ((c.captures symbol).getD []).isEmpty "a function that has captured something is called by its name"
      pure found
    | none => throw s!"there is no function `{symbol}`"
  | .panic => match c.signatures "-prelude:panic" with
    | some found => pure found
    -- Its only parameter is a text.
    | none => pure ⟨[⟨c.types.toList.findIdx fun ty => (match ty.shape with | .text => true | _ => false), .borrowed, false⟩], 0, false⟩
  | .value => match args with
    | .lend place :: _ => do
      let ty ← read c s place
      match c.shape ty with
      | .func found => pure { found with params := ⟨ty, .pointer, true⟩ :: found.params }
      | _ => throw "this is no function"
    | _ => throw "there is no function to call"

/-- To pass values to somebody, so that nothing which one of them can change has to do with another one. -/
def give (isCaptured : Bool) (s : State) (args : List Arg) (params : List Param) : Checked State := do
  let (s, changed, read) ← pass c isCaptured s args params
  apart c s changed read
  pure s

/-- What happens when a new value is made for a variable, and the loans that it has. -/
def value (s : State) (target : Nat) (v : Value) : Checked (State × Loans) := do
  let ty := (c.var target).ty
  let kind := (c.var target).kind
  let isMine := kind = .owned || kind = .borrowed && !c.counted ty
  match v with
  | .borrow place =>
    unless' (kind = .borrowed) s!"variable {target} cannot borrow"
    c.expect (← read c s place) ty
    unless' ((c.var target).isLent || !c.isLent place) "this function can only be lent"
    pure (← look c s place, borrowed c s place)
  | .address place =>
    unless' (kind = .pointer) s!"variable {target} is no pointer"
    c.expect (← write c s place) ty
    unless' (!s.carries place) "a function that changes variables can only be lent"
    pure (← change c s place, [⟨.at, place⟩])
  | .call callee args =>
    let signature ← signatureOf c s args callee
    let s ← give c false s args signature.params
    unless' (match callee with | .panic => true | _ => c.same signature.result ty) "the result has another type"
    unless' (signature.givesMut = (kind = .pointer) && kind ≠ .borrowed) "this is the wrong kind of result"
    unless' (!signature.givesMut || args.any (·.mut?.isSome)) "the pointer comes from nowhere"
    pure (s, if signature.givesMut then (args.filterMap (·.mut?)).map (⟨.at, ·⟩) else [])
  | .use (.const k found) =>
    unless' (kind ≠ .pointer) s!"variable {target} cannot have such a value"
    c.expect (← constant c k found) ty
    pure (s, [])
  | .use value =>
    unless' isMine s!"variable {target} cannot have such a value"
    let (s, found, loans) ← operand c s value
    c.expect found ty
    pure (s, loans)
  | .boxed value =>
    unless' isMine s!"variable {target} cannot have such a value"
    match c.shape ty with
    | .box contents => pure (← whole c s value contents, [])
    | _ => throw "this is no box"
  | .widen value =>
    unless' isMine s!"variable {target} cannot have such a value"
    let (s, found, loans) ← operand c s value
    match c.shape found, c.shape ty with
    | .enum _ «from», .enum _ to => do
      unless' («from».all fun case => to.any fun other => other.number = case.number && c.sameFields other.values case.values)
        "not all of the types are there"
      unless' loans.isEmpty "a function that changes variables can only be lent"
      pure (s, [])
    | _, _ => throw "only an `A | B` can be used as one of more types"
  | .record items =>
    unless' isMine s!"variable {target} cannot have such a value"
    match built c ty with
    | .record fields => pure (← operands c s items (fields.map (·.ty)), [])
    | _ => throw "this has no fields"
  | .case n items =>
    unless' isMine s!"variable {target} cannot have such a value"
    match built c ty with
    | .enum _ cases => match cases[n]? with
      | some case => pure (← operands c s items (case.values.map (·.ty)), [])
      | none => throw "there is no such case"
    | _ => throw "this has no cases"
  | .list items =>
    unless' isMine s!"variable {target} cannot have such a value"
    match c.shape ty with
    | .vec element => pure (← operands c s items (items.map fun _ => element), [])
    | .array element count => do
      unless' (count = items.length) "this has another number of elements"
      pure (← operands c s items (items.map fun _ => element), [])
    | _ => throw "this has no elements"
  | .negate value =>
    unless' isMine s!"variable {target} cannot have such a value"
    let (s, llvm) ← plain c s value
    unless' (isNumber c ty llvm) "the result has another type"
    pure (s, [])
  | .not value =>
    unless' isMine s!"variable {target} cannot have such a value"
    let (s, _) ← plain c s value
    unless' (isNumber c ty "i1") "the result has another type"
    pure (s, [])
  | .convert value =>
    unless' isMine s!"variable {target} cannot have such a value"
    let (s, _) ← plain c s value
    unless' (match c.shape ty with | .plain _ => true | _ => false) "this is no number"
    pure (s, [])
  | .binary op left right =>
    unless' isMine s!"variable {target} cannot have such a value"
    let (s, a) ← input c s left
    let (s, b) ← input c s right
    c.expect a b
    unless' (match c.shape a, op with
      | .plain _, .comparison | .text, .comparison => isNumber c ty "i1"
      | .plain llvm, .arithmetic _ => isNumber c ty llvm
      | .text, .arithmetic true => c.same a ty
      | _, _ => false) "there is no such operator"
    pure (s, [])
  | .length place =>
    unless' isMine s!"variable {target} cannot have such a value"
    let found ← read c s place
    unless' (match c.shape found with | .vec _ => true | _ => false) "only a `Vec` has a length"
    unless' (isNumber c ty "i32") "the result has another type"
    pure (← use c s place .read, [])
  | .func symbol =>
    unless' isMine s!"variable {target} cannot have such a value"
    match c.shape ty, c.signatures symbol with
    | .func expected, some found => do
      unless' (c.sameSignature found expected) s!"`{symbol}` has another type"
      pure (s, [])
    | _, _ => throw s!"there is no function `{symbol}`"
  | .closure symbol args =>
    unless' isMine s!"variable {target} cannot have such a value"
    match c.shape ty, c.signatures symbol, c.captures symbol with
    | .func expected, some found, some params => do
      unless' (c.sameSignature found expected) s!"`{symbol}` has another type"
      unless' ((c.var target).isLent || args.all (·.seen?.isNone)) "only a function that is lent can use what others have"
      pure (← give c true s args params, captured args)
    | _, _, _ => throw s!"there is no function `{symbol}`"

/-! ## Statements and blocks -/

def op (s : State) : Op → Checked State
  | .assign target v => do
    unless' (target < c.function.locals.length) s!"there is no variable {target}"
    unless' (!(c.var target).isLent || v.isClosure || (c.var target).kind = .borrowed) s!"variable {target} is only for a function that is made there"
    let (s, loans) ← value c s target v
    if c.isOwner target && s.live.contains target then throw s!"nobody releases the old value of variable {target}"
    if (c.isGiven target && (c.var target).kind ≠ .owned) || ((c.var target).isLent && (c.var target).kind = .pointer) then throw s!"variable {target} belongs to the caller"
    if loans.any (·.place.root = some target) then throw s!"variable {target} comes from itself"
    let s := (endLoans c s target).forget target
    -- That can also be over another variable, which has just ended.
    unless' (loans.all fun loan => loan.place.root.all fun id => s.live.contains id && !s.stale.contains id) s!"variable {target} comes from itself"
    pure { s with
      live := target :: s.live.filter (· ≠ target)
      stale := s.stale.filter (· ≠ target)
      loans := loans.eraseDups.map (target, ·) ++ s.loans.filter (·.1 ≠ target) }
  | .replace place v => do
    let (s, new, loans) ← operand c s v
    c.expect new (← write c s place)
    if !loans.isEmpty then throw "a function that changes variables can only be lent"
    if s.carries place then throw "a function that changes variables cannot be replaced"
    change c s place
  | .unique place => do
    let ty ← write c s place
    unless' (match c.shape ty with | .box _ | .vec _ => true | _ => false) "this is not on the heap"
    -- If it has no other owners, nothing happens.
    if s.alone.contains place then pure s
    else
      -- The copy adds owners to everything in it.
      let s := ((← use c s place .alone).shared place).unindexed place
      pure { s with alone := place :: s.alone }
  | .release id => do
    if (c.var id).kind ≠ .owned || !s.live.contains id then throw s!"variable {id} has nothing to release"
    -- Nobody passes a function in this way.
    unless' (!(c.var id).isLent || !c.isGiven id) s!"the function in variable {id} was not made there"
    pure (gone c s id)

/-- Know nothing about a variable any more. What came from it comes from what that points at, or was borrowed from. -/
def leaveOut (s : State) (id : Nat) : State :=
  let own := (s.loans.filter (·.1 = id)).map (·.2)
  let others := s.loans.filter (·.1 ≠ id)
  let loans := if (c.var id).kind = .owned then others else others.flatMap fun (other, loan) =>
    if loan.place.root = some id then
      if loan.kind ≠ .changes then own.map fun found => (other, { found with kind := .at })
      -- It still changes something, which nobody here can use any more.
      else if own.isEmpty then [(other, ⟨.changes, none, []⟩)]
      else own.map fun found => (other, { found with kind := .changes })
    else [(other, loan)]
  { (s.forget id) with live := s.live.filter (· ≠ id), loans }

/-- Whether everything in `needed` holds if `known` does. -/
def enough (known needed : State) : Checked Unit := do
  let known := (known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id).foldl (leaveOut c) known
  forAll (fun id => unless' (known.live.contains id) s!"variable {id} has no value on this way") needed.live
  forAll (fun id => unless' (!known.stale.contains id || needed.stale.contains id) s!"function {id} cannot be used on this way") needed.live
  forAll (fun (id, loan) => unless' (loan.place.root.all fun root =>
      !needed.live.contains id || needed.stale.contains id || needed.live.contains root && !needed.stale.contains root)
    s!"variable {id} comes from a variable about which nothing is known") needed.loans
  forAll (fun (id, loan) => unless' (!needed.live.contains id || needed.loans.contains (id, loan))
    s!"variable {id} can also come from {repr loan.place}") known.loans
  forAll (fun id => unless' (needed.live.contains id || !c.isOwner id) s!"nobody releases variable {id}") known.live
  forAll (fun place => unless' (known.alone.contains place) "something can have other owners") needed.alone
  forAll (fun (place : Place) => unless' (place.vars.all fun id => needed.live.contains id && !needed.stale.contains id)
    "something is known about a place that nobody can use") (needed.alone ++ needed.cases.map (·.1))
  forAll (fun (place, cases) => unless' ((known.cases.lookup place).any (·.all cases.contains) || known.isExcluded place)
    "something can have another case") needed.cases

/-- Whether a pointer can only lead to what the caller has. -/
def comesFromCaller (s : State) : (fuel : Nat) → Nat → Bool
  | 0, _ => false
  | fuel + 1, id =>
    c.isPointer id && s.loans.all fun (other, loan) =>
      other ≠ id || match loan.place.root with
        | some root => comesFromCaller s fuel root
        | none => true

/-- Where control goes from here, and what holds then. -/
def ending (s : State) (last : Option Op) : End → Checked (List (Nat × State))
  | .goto target => pure [(target, s)]
  | .branch yes no condition => do
    let (s, llvm) ← plain c s condition
    unless' (llvm = "i1") "the condition is not a `bool`"
    pure [(yes, s), (no, s)]
  | .switch yes no place cases => do
    let ty ← read c s place
    let .enum _ all := c.shape ty | throw "this has no cases"
    let known := (← walk c s (place.root.getD 0) place.path.reverse).2.getD (List.range all.length)
    -- Whoever can change it could make another case of it.
    let s ← use c s place .read
    let with' := fun possible => { s with cases := (place, possible) :: s.cases.filter (·.1 ≠ place) }
    pure [(yes, with' (known.filter cases.contains)), (no, with' (known.filter (!cases.contains ·)))]
  | .return => do
    let result := c.function.result
    unless' (s.live.contains result && !s.stale.contains result) "there is no result"
    if c.function.signature.givesMut then
      unless' (comesFromCaller c s (s.live.length + 2) result) "the result can point at what ends here"
    else
      unless' (!s.carries ⟨some result, []⟩ && !(c.var result).isLent) "the result can use variables of this function"
    forAll (fun id => unless' (id = result || !c.isOwner id) s!"nobody releases variable {id}") s.live
    pure []
  | .unreachable => do
    let stops := match last with
      | some (.assign _ (.call .panic _)) => true
      | _ => false
    let isContradiction := s.cases.any fun (place, cases) => cases.isEmpty && (read c s place).isOk
    unless' (stops || isContradiction) "control can get here"
    pure []
  | .stop => pure []

def start : State :=
  let ids := List.range c.function.locals.length
  { live := ids.filter fun id => c.isGiven id || ((c.type (c.var id).ty).size = 0 && (c.var id).kind = .owned)
    loans := (ids.filter fun id => c.isGiven id && (c.var id).isLent && (c.var id).kind = .pointer).map (·, ⟨.changes, none, []⟩) }

def ops (s : State) : List Op → Checked State
  | [] => pure s
  | first :: rest => do ops (← op c s first) rest

def block (b : Block) : Checked Unit := do
  let s ← ops c b.entry b.ops
  forAll (fun (target, s) => match c.function.blocks[target]? with
    | some next => (enough c s next.entry).mapError (s!"to block {target}: " ++ ·)
    | none => throw s!"there is no block {target}") (← ending c s b.ops.getLast? b.end)

/-- Whether the variables are those that the signature promises. The parameters come first. -/
def _root_.Mir.Function.fits (f : Function) : Bool :=
  f.locals.take f.signature.params.length = f.signature.params && f.result < f.locals.length
    && f.captures.Nodup && f.captures.all (fun id => f.signature.params.length ≤ id && id < f.locals.length && (f.locals.getD id default).kind ≠ .owned)
    && (if f.signature.givesMut
      -- Whoever calls it only knows about the arguments.
      then f.captures.all fun id => (f.locals.getD id default).kind ≠ .pointer
      else (f.locals.getD f.result default).kind = .owned)

def check : Checked Unit :=
  match c.function.blocks with
  | [] => throw "there is no code"
  | first :: _ => do
    unless' c.function.fits "the parameters or the result are other variables than the signature says"
    (enough c (start c) first.entry).mapError ("at the start: " ++ ·)
    forAll (fun (b, n) => (block c b).mapError (s!"block {n}: " ++ ·)) c.function.blocks.zipIdx

end

/-- What the checker knows about a function of a module. -/
def Module.context (m : Module) (function : Function) : Context where
  types := m.types
  signatures := (m.signatures.lookup ·)
  captures := fun symbol => (m.functions.find? (·.symbol = symbol)).map fun f => f.captures.map (f.locals.getD · default)
  function

def Module.checkFunction (m : Module) (f : Function) : Checked Unit := do
  unless' (m.signatures.lookup f.symbol = some f.signature) "it is called with another signature"
  Mir.check (m.context f)

/-! ## Several modules

Each module is checked on its own. What it believes about functions and types of others has to be right too. -/

/-- Whether arguments are passed in the same way. -/
def Signature.agrees (a b : Signature) : Bool := a.givesMut = b.givesMut && a.params.map (fun p => (p.kind, p.isLent)) = b.params.map (fun p => (p.kind, p.isLent))

def Module.nameOf (m : Module) (ty : Nat) : String := (m.types.getD ty default).name

/-- With the names of types, which are the same in all modules, and not their numbers. -/
def Module.signatureText (m : Module) (s : Signature) : String :=
  s!"{s.params.map fun p => (repr p.kind, p.isLent, m.nameOf p.ty)} {m.nameOf s.result} {s.givesMut}"

def Module.typeText (m : Module) (ty : Ty) : String :=
  let fields := fun (fields : List Field) => s!"{fields.map fun f => (f.offset, m.nameOf f.ty)}"
  s!"{ty.size} {ty.counted} " ++ match ty.shape with
    | .plain llvm => llvm
    | .text => "text"
    | .handle => "handle"
    | .func signature => m.signatureText signature
    | .box contents => s!"box {m.nameOf contents}"
    | .vec element => s!"vec {m.nameOf element}"
    | .array element count => s!"array {count} {m.nameOf element}"
    | .record found => fields found
    | .enum tag cases => s!"{tag} {cases.map fun case => (case.number, fields case.values)}"

/-- The first module with this function. A generic function can be in several ones, and the linker takes any of them. -/
def definer (modules : List Module) (symbol : String) : Option (Module × Function) :=
  modules.findSome? fun m => (m.functions.find? (·.symbol = symbol)).map (m, ·)

/-- What a module knows about the variables that a function has captured. -/
def Module.capturesOf (m : Module) (symbol : String) : Option (List Param) :=
  (m.functions.find? (·.symbol = symbol)).map fun f => f.captures.map (f.locals.getD · default)

/-- What modules believe about each other that is wrong. -/
def link (modules : List Module) : List (String × String) :=
  modules.flatMap fun m =>
    (m.signatures.filterMap fun (symbol, signature) => match definer modules symbol with
      | none => none
      | some (other, f) =>
        if !(signature.agrees f.signature && m.signatureText signature = other.signatureText f.signature) then some (symbol, "it has another signature in another module")
        else if ((m.capturesOf symbol).getD []).map (fun p => (p.kind, p.isLent)) ≠ (f.captures.map (f.locals.getD · default)).map (fun p => (p.kind, p.isLent)) then
          some (symbol, "it has captured something else in another module")
        else none) ++
    m.types.toList.filterMap fun ty => match modules.findSome? fun other => (other.types.find? (·.name = ty.name)).map (other, ·) with
      | some (other, found) => if m.typeText ty = other.typeText found then none else some (ty.name, "this type is another one in another module")
      | none => none

/-- The mistakes in a module, with the names of the functions. -/
def Module.check (m : Module) : List (String × String) :=
  -- What has no size cannot have anything that is counted.
  (m.types.toList.filter fun ty => ty.size = 0 && ty.counted).map (fun ty => (ty.name, "this type has no size, but something to release")) ++
  m.functions.filterMap fun f => match m.checkFunction f with
    | .ok () => none
    | .error message => some (f.symbol, message)

end Mir
