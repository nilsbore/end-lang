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

/-- Whether the value of a variable is or has a function that can change variables. -/
def carries (s : State) : (fuel : Nat) → Nat → Bool
  | 0, _ => true
  | fuel + 1, id => s.loans.any fun (other, loan) =>
    other = id && (loan.kind = .changes || match loan.place.root with
      | some root => s.carries fuel root
      | none => true)

/-- What was known about a variable, and about elements at its position. -/
def forget (s : State) (id : Nat) : State :=
  { s with alone := s.alone.filter (!·.mentions id), cases := s.cases.filter (!·.1.mentions id) }

/-- There can be other owners of what is in this place from now on. -/
def shared (s : State) (place : Place) : State := { s with alone := s.alone.filter (!place.contains ·) }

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
    if (c.var id).kind = .borrowed then throw s!"variable {id} is only borrowed"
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

def endLoans (s : State) (id : Nat) : State :=
  invalidate c s (fuel s) ((s.loans.filter fun (_, loan) => loan.place.root = some id).map (·.1))

/-- An owned variable has no value any more. -/
def gone (s : State) (id : Nat) : State :=
  let s := (touch c s ⟨some id, []⟩ .write).forget id
  { s with live := s.live.filter (· ≠ id), stale := s.stale.filter (· ≠ id), loans := s.loans.filter (·.1 ≠ id) }

def carries (s : State) (place : Place) : Bool :=
  match place.root with
  | some id => s.carries (s.live.length + 2) id
  | none => true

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
    let s := touch c s place .read
    if !c.counted ty then pure (s, ty, [])
    else if carries s place then throw "a function that changes variables cannot be copied"
    else pure (s.shared place, ty, [])
  | .move id => do
    let ty ← read c s ⟨some id, []⟩
    if (c.var id).kind ≠ .owned then throw s!"variable {id} does not own its value"
    let loans := (s.loans.filter (·.1 = id)).map (·.2)
    pure (gone c s id, ty, loans)

def input (s : State) : Input → Checked (State × Nat)
  | .const k ty => do pure (s, ← constant c k ty)
  | .read place => do
    let ty ← read c s place
    pure (touch c s place .read, ty)

def plain (s : State) (value : Input) : Checked (State × String) := do
  let (s, ty) ← input c s value
  match c.shape ty with
  | .plain llvm => pure (s, llvm)
  | _ => throw "this is no number"

def operands (s : State) : List Operand → List Nat → Checked (State × Loans)
  | [], [] => pure (s, [])
  | item :: items, ty :: types => do
    let (s, found, loans) ← operand c s item
    c.expect found ty
    let (s, more) ← operands s items types
    pure (s, loans ++ more)
  | _, _ => throw "it has other parts"

/-- Give somebody the address of a place, who can change it. -/
def lend (s : State) (place : Place) (param : Param) : Checked State := do
  -- A function that is lent is only called, and never replaced.
  let ty ← if param.isLent then read c s place else write c s place
  c.expect ty param.ty
  if carries s place && !param.isLent then throw "a function that changes variables can only be lent"
  pure ((touch c s place .write).changed place)

/-- While a function runs, nothing that it can change may be used by another argument. -/
def apart (s : State) (changed read : List Place) : Checked Unit := do
  let rec pairs : List Place → Bool
    | [] => true
    | place :: rest => (rest ++ read).all (!place.overlaps ·) && pairs rest
  if !pairs changed then throw "something is changed, but also used by another argument"
  let isValid := fun (place : Place) => place.root.any fun id => s.live.contains id && !s.stale.contains id
  if !(changed ++ read).all isValid then throw "an argument comes from what another argument uses"
  -- Another argument can also have got a copy of what is around it.
  if !changed.all fun place => (write c s place).isOk || place.root.any fun id => (c.var id).kind = .borrowed then
    throw "another argument can see a change"

/-- The arguments of a call: what they are called with, and the places that are changed and read. -/
def arguments (s : State) : List Arg → List Param → Checked (State × List Place × List Place)
  | [], [] => pure (s, [], [])
  | arg :: args, param :: params => do
    match arg, param.kind with
    | .own value, .owned =>
      let (s, found, loans) ← operand c s value
      c.expect found param.ty
      if !loans.isEmpty then throw "a function that changes variables can only be lent"
      arguments s args params
    | .borrow value, .borrowed =>
      let (s, found) ← input c s value
      c.expect found param.ty
      match value with
      | .const _ _ => arguments s args params
      | .read place =>
        if carries s place && c.counted found then throw "a function that changes variables can only be lent"
        let (s, changed, read) ← arguments (s.shared place) args params
        pure (s, changed, place :: read)
    | .mut place, .pointer =>
      if param.isLent then throw "a function is lent in another way"
      let (s, changed, read) ← arguments (← lend c s place param) args params
      pure (s, place :: changed, read)
    | .lend place, .pointer => do
      if !param.isLent then throw "only functions are lent"
      -- Two others cannot have the same one, since the first could call it while it changes something itself.
      if carries s place then
        let (s, changed, read) ← arguments (← lend c s place param) args params
        pure (s, place :: changed, read)
      else
        c.expect (← read c s place) param.ty
        let (s, changed, read) ← arguments ((touch c s place .read).shared place) args params
        pure (s, changed, place :: read)
    | _, _ => throw "an argument is passed in the wrong way"
  | _, _ => throw "the function has another number of parameters"

/-- The same for the variables that a function without a name captures. -/
def captured (s : State) : List Arg → List Param → Checked (State × List Place × Loans)
  | [], [] => pure (s, [], [])
  | arg :: args, param :: params => do
    match arg, param.kind with
    | .own value, .borrowed =>
      let (s, found, loans) ← operand c s value
      c.expect found param.ty
      let (s, changed, more) ← captured s args params
      pure (s, changed, loans ++ more)
    | .lend place, .pointer => do
      if !param.isLent then throw "only functions are lent"
      let (s, changed, more) ← captured (← lend c s place param) args params
      pure (s, place :: changed, ⟨.changes, place⟩ :: more)
    | .mut place, .pointer => do
      if param.isLent then throw "a function is lent in another way"
      let (s, changed, more) ← captured (← lend c s place param) args params
      pure (s, place :: changed, ⟨.changes, place⟩ :: more)
    | _, _ => throw "this is captured in the wrong way"
  | _, _ => throw "not all variables are captured"

/-- What happens when a new value is made for a variable, and the loans that it has. -/
def value (s : State) (target : Nat) (v : Value) : Checked (State × Loans) := do
  let ty := (c.var target).ty
  let kind := (c.var target).kind
  -- What can be made in place, on the heap.
  let built := match c.shape ty with
    | .box contents => c.shape contents
    | shape => shape
  let result := fun (llvm : String) => unless' (match c.shape ty with | .plain other => other = llvm | _ => false) "the result has another type"
  match v, kind with
  | .borrow place, .borrowed =>
    c.expect (← read c s place) ty
    let after := (touch c s place .read).shared place
    let loans := match place.root with
      -- The bits are those of what a borrowed variable came from itself.
      | some id =>
        if (c.var id).kind = .borrowed then
          (s.loans.filter (·.1 = id)).map fun (_, loan) =>
            if loan.kind = .like then { loan with place := ⟨loan.place.root, loan.place.path ++ place.path⟩ } else loan
        else [⟨.like, place⟩]
      | none => []
    return (after, loans)
  | .use (.const k found), .borrowed =>
    let _ ← constant c k found
    c.expect found ty
    return (s, [])
  | .address place, .pointer =>
    c.expect (← write c s place) ty
    return ((touch c s place .write).changed place, [⟨.at, place⟩])
  | .call callee args, _ =>
    -- What a function has captured comes with its value.
    unless' (match callee with | .func symbol => ((c.captures symbol).getD []).isEmpty | _ => true) "a function that has captured something is called by its name"
    let signature ← match callee with
      | .func symbol => match c.signatures symbol with
        | some found => pure found
        | none => throw s!"there is no function `{symbol}`"
      | .panic => match c.signatures "-prelude:panic" with
        | some found => pure found
        -- Its only parameter is a text.
        | none => pure ⟨[⟨c.types.toList.findIdx fun ty => (match ty.shape with | .text => true | _ => false), .borrowed, false⟩], ty, false⟩
      | .value place => match c.shape (← read c s place) with
        | .func found => pure found
        | _ => throw "this is no function"
    let first := match callee with | .value place => [place] | _ => []
    let s := first.foldl (fun s place => (touch c s place .read).shared place) s
    let (s, changed, read) ← arguments c s args signature.params
    apart c s changed (first ++ read)
    c.expect signature.result ty
    unless' (signature.givesMut = (kind = .pointer) && kind ≠ .borrowed) "this is the wrong kind of result"
    unless' (!signature.givesMut || args.any (·.mut?.isSome)) "the pointer comes from nowhere"
    return (s, if signature.givesMut then (args.filterMap (·.mut?)).map (⟨.at, ·⟩) else [])
  | _, _ =>
  unless' (kind = .owned || kind = .borrowed && !c.counted ty) s!"variable {target} cannot have such a value"
  match v with
  | .use value =>
    let (s, found, loans) ← operand c s value
    c.expect found ty
    pure (s, loans)
  | .boxed value =>
    let (s, found, loans) ← operand c s value
    match c.shape ty with
    | .box contents => c.expect found contents
    | _ => throw "this is no box"
    pure (s, loans)
  | .widen value =>
    let (s, found, loans) ← operand c s value
    match c.shape found, c.shape ty with
    | .enum _ «from», .enum _ to =>
      unless' («from».all fun case => to.any fun other => other.number = case.number && c.sameFields other.values case.values)
        "not all of the types are there"
    | _, _ => throw "only an `A | B` can be used as one of more types"
    pure (s, loans)
  | .record items => match built with
    | .record fields => operands c s items (fields.map (·.ty))
    | _ => throw "this has no fields"
  | .case n items => match built with
    | .enum _ cases => match cases[n]? with
      | some case => operands c s items (case.values.map (·.ty))
      | none => throw "there is no such case"
    | _ => throw "this has no cases"
  | .list items => match c.shape ty with
    | .vec element => operands c s items (items.map fun _ => element)
    | .array element count =>
      unless' (count = items.length) "this has another number of elements"
      operands c s items (items.map fun _ => element)
    | _ => throw "this has no elements"
  | .negate value => do
    let (s, llvm) ← plain c s value
    result llvm
    pure (s, [])
  | .not value => do
    let (s, _) ← plain c s value
    result "i1"
    pure (s, [])
  | .convert value => do
    let (s, _) ← plain c s value
    unless' (match c.shape ty with | .plain _ => true | _ => false) "this is no number"
    pure (s, [])
  | .binary op left right => do
    let (s, a) ← input c s left
    let (s, b) ← input c s right
    c.expect a b
    match c.shape a, op with
    | .plain _, .comparison | .text, .comparison => result "i1"
    | .plain llvm, .arithmetic _ => result llvm
    | .text, .arithmetic true => c.expect a ty
    | _, _ => throw "there is no such operator"
    pure (s, [])
  | .length place => do
    let found ← read c s place
    unless' (match c.shape found with | .vec _ => true | _ => false) "only a `Vec` has a length"
    result "i32"
    pure (touch c s place .read, [])
  | .func symbol => match c.shape ty, c.signatures symbol with
    | .func expected, some found => do
      unless' (c.sameSignature found expected) s!"`{symbol}` has another type"
      pure (s, [])
    | _, _ => throw s!"there is no function `{symbol}`"
  | .closure symbol args => match c.shape ty, c.signatures symbol, c.captures symbol with
    | .func expected, some found, some params => do
      unless' (c.sameSignature found expected) s!"`{symbol}` has another type"
      let (s, changed, loans) ← captured c s args params
      apart c s changed []
      pure (s, loans)
    | _, _, _ => throw s!"there is no function `{symbol}`"
  | .constant symbol => match c.signatures symbol with
    | some found => do
      unless' (found.params.isEmpty && !found.givesMut) s!"`{symbol}` is no constant"
      c.expect found.result ty
      pure (s, [])
    | none => throw s!"there is no constant `{symbol}`"
  | .borrow _ | .address _ | .call _ _ => throw s!"variable {target} cannot have such a value"

/-! ## Statements and blocks -/

def op (s : State) : Op → Checked State
  | .assign target v => do
    unless' (target < c.function.locals.length) s!"there is no variable {target}"
    let (s, loans) ← value c s target v
    if c.isOwner target && s.live.contains target then throw s!"nobody releases the old value of variable {target}"
    if c.isGiven target && (c.var target).kind ≠ .owned then throw s!"variable {target} belongs to the caller"
    if loans.any (·.place.root = some target) then throw s!"variable {target} comes from itself"
    let s := (endLoans c s target).forget target
    pure { s with
      live := target :: s.live.filter (· ≠ target)
      stale := s.stale.filter (· ≠ target)
      loans := loans.eraseDups.map (target, ·) ++ s.loans.filter (·.1 ≠ target) }
  | .replace place v => do
    let (s, new, loans) ← operand c s v
    c.expect new (← write c s place)
    if !loans.isEmpty || carries s place then throw "a function that changes variables cannot be stored"
    pure ((touch c s place .write).changed place)
  | .unique place => do
    let ty ← write c s place
    unless' (match c.shape ty with | .box _ | .vec _ => true | _ => false) "this is not on the heap"
    -- If it has no other owners, nothing happens.
    if s.alone.contains place then pure s
    else
      -- The copy adds owners to everything in it.
      let s := (touch c s place .alone).shared place
      unless' (place.root.all s.live.contains) "it comes from what is copied"
      pure { s with alone := place :: s.alone }
  | .release id => do
    if (c.var id).kind ≠ .owned || !s.live.contains id then throw s!"variable {id} has nothing to release"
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
      !needed.live.contains id || (c.var root).kind = .owned || needed.live.contains root)
    s!"variable {id} comes from a variable about which nothing is known") needed.loans
  forAll (fun (id, loan) => unless' (!needed.live.contains id || needed.loans.contains (id, loan))
    s!"variable {id} can also come from {repr loan.place}") known.loans
  forAll (fun id => unless' (needed.live.contains id || !c.isOwner id) s!"nobody releases variable {id}") known.live
  forAll (fun place => unless' (known.alone.contains place) "something can have other owners") needed.alone
  forAll (fun (place, cases) => unless' ((known.cases.lookup place).any (·.all cases.contains) || known.isExcluded place)
    "something can have another case") needed.cases

/-- Whether a pointer can only lead to what the caller has. -/
def comesFromCaller (s : State) : (fuel : Nat) → Nat → Bool
  | 0, _ => false
  | fuel + 1, id =>
    (c.var id).kind = .pointer && (c.isGiven id || s.loans.all fun (other, loan) =>
      other ≠ id || match loan.place.root with
        | some root => comesFromCaller s fuel root
        | none => true)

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
    let with' := fun possible => { s with cases := (place, possible) :: s.cases.filter (·.1 ≠ place) }
    pure [(yes, with' (known.filter cases.contains)), (no, with' (known.filter (!cases.contains ·)))]
  | .return => do
    let result := c.function.result
    unless' (s.live.contains result) "there is no result"
    if c.function.signature.givesMut then
      unless' (comesFromCaller c s (s.live.length + 2) result) "the result can point at what ends here"
    else
      unless' (!s.stale.contains result && !carries s ⟨some result, []⟩) "the result can change variables of this function"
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
    loans := (ids.filter fun id => c.isGiven id && (c.var id).isLent).map (·, ⟨.changes, none, []⟩) }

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
    && (f.signature.givesMut || (f.locals.getD f.result default).kind = .owned)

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

/-- The mistakes in a module, with the names of the functions. -/
def Module.check (m : Module) : List (String × String) :=
  -- What has no size cannot have anything that is counted.
  (m.types.toList.filter fun ty => ty.size = 0 && ty.counted).map (fun ty => (ty.name, "this type has no size, but something to release")) ++
  m.functions.filterMap fun f => match m.checkFunction f with
    | .ok () => none
    | .error message => some (f.symbol, message)

end Mir
