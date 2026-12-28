import Mir.Machine

/-!
What the proof is about. For functions that change variables, that also depends on what the checker knows when they are used.
-/

namespace Mir

section
variable (c : Context)

/-- A parameter or captured variable that is a function which may change something. -/
def Context.isLentVar (id : Nat) : Bool := (c.var id).kind = .pointer && (c.var id).isLent

/-- Such a place is the same one for as long as the function runs. -/
def Place.isFixed (place : Place) : Bool := place.root.isSome && place.path.all fun step => match step with
  | .element (.var _) => false
  | _ => true

/-- What the function in a variable can change. -/
def State.changing (s : State) (id : Nat) : List Place := (s.loans.filter fun l => l.1 = id && l.2.kind = .changes).map (·.2.place)

/-- Whether nothing that is known, and nothing that is borrowed, has to do with a place. -/
def isShut (s : State) (place : Place) : Bool :=
  s.alone.all (fun q => !place.contains q && !place.root.any q.isIndexedBy) && s.cases.all (fun f => !place.contains f.1 && !place.root.any f.1.isIndexedBy) &&
    s.loans.all fun l => l.2.kind ≠ .like || !s.live.contains l.1 || s.stale.contains l.1 || !l.2.conflicts place .write

/-- Whether something is a variable, whose function can be used. -/
def isWhole (s : State) (place : Place) : Bool := match place.root with
  | some id => !carries s place && !c.isLentVar id || carries s place && place.path.isEmpty && (c.isLentVar id || (c.var id).kind = .owned)
  | none => false

/-- Whether this is a function that takes something along, and what that can be. -/
def mayTake (s : State) (place : Place) : Bool := place.path.isEmpty && place.root.any fun id => c.isLentVar id || !(s.changing id).isEmpty

def taken (s : State) (place : Place) : List Place :=
  if mayTake c s place then place :: (place.root.map fun id => if c.isLentVar id then [] else s.changing id).getD [] else []

def apartFrom (places others : List Place) : Bool := places.all fun place => others.all (!place.overlaps ·)

def Arg.lend? : Arg → Option Place
  | .lend place => some place
  | _ => none

/-- All places that somebody can change in a call. -/
def Arg.taken (s : State) : Arg → List Place
  | .mut place => [place]
  | .lend place => Mir.taken c s place
  | _ => []

def groups : List (List Place) → Bool
  | [] => true
  | first :: rest => rest.all (apartFrom first) && (match first with | [] => true | place :: others => apartFrom [place] others) && groups rest

/-- Whether functions that are used in a call can change what they want to. -/
def isReady (s : State) (callee : Option Place) (args : List Arg) (params : List Param) : Bool :=
  let first := callee.elim s fun place => (touch c s place .read).shared place
  match arguments c first args params with
  | .error _ => false
  | .ok (after, _, read) =>
    let all := (callee.elim [] (taken c after)) :: args.map (·.taken c after)
    let read := read ++ callee.toList.filter (!mayTake c after ·)
    (callee.toList ++ args.filterMap (·.lend?)).all (fun place => isWhole c s place && (Mir.read c after place).isOk) && groups all
      && all.flatten.all fun place => (write c after place).isOk && isShut after place && apartFrom [place] read

/-- The variables that a statement looks at, or gives away. None of them can be a function that changes something. -/
def Operand.looks : Operand → List Nat
  | .copy place => place.root.toList
  | .move id => [id]
  | .const _ _ => []

def Input.looks : Input → List Nat
  | .read place => place.root.toList
  | .const _ _ => []

def Arg.looks : Arg → List Nat
  | .own v => v.looks
  | .borrow v => v.looks
  | .mut place => place.root.toList
  | .lend _ => []

def Value.looks : Value → List Nat
  -- It is a function in another variable after that.
  | .use (.move _) => []
  | .use v | .widen v | .boxed v => v.looks
  | .borrow place | .address place | .length place => place.root.toList
  | .negate v | .not v | .convert v => v.looks
  | .binary _ a b => a.looks ++ b.looks
  | .record items | .case _ items | .list items => items.flatMap (·.looks)
  | .func _ | .constant _ => []
  | .closure _ args | .call _ args => args.flatMap (·.looks)

def Op.looks : Op → List Nat
  | .assign _ v => v.looks
  | .replace place v => place.root.toList ++ v.looks
  | .unique place => place.root.toList
  | .release _ => []

/-- What a function without a name can change: something in a fixed place, or a function that this one has got itself. -/
def Arg.isCapture : Arg → Bool
  | .own v => v.isSimple
  | .borrow _ => false
  | .mut place => place.isFixed
  | .lend place => place.path.isEmpty && place.root.any c.isLentVar

def Arg.isPlain : Arg → Bool
  | .own _ | .borrow _ => true
  | _ => false

def Op.isClear (s : State) (o : Op) : Bool :=
  o.looks.all (fun id => s.live.contains id && !s.stale.contains id && !carries s ⟨some id, []⟩) && match o with
  | .assign target (.closure _ args) => args.all (·.isCapture c) && (args.all (·.own?.isSome) || (c.var target).kind = .owned)
  | .assign target (.use (.move id)) => (c.var target).kind = .owned || !carries s ⟨some id, []⟩
  | .assign _ (.call .panic args) => args.all (·.isPlain)
  | .assign _ (.call (.func symbol) args) => (c.signatures symbol).elim true fun signature => isReady c s none args signature.params
  | .assign _ (.call (.value place) args) => match read c s place with
    | .ok ty => match c.shape ty with
      | .func signature => isReady c s (some place) args signature.params
      | _ => true
    | .error _ => true
  | _ => true

/-- The same for everything that is known at the start of the next block: whoever still uses a function needs what that changes. -/
def isKept (known needed : State) : Bool := known.loans.all fun l =>
  l.2.kind ≠ .changes || !needed.live.contains l.1 || l.2.place.root.all fun id => (c.var id).kind = .owned || needed.live.contains id

/-- Whether all statements of a block are like that. -/
def isClearFrom (s : State) (last : Option Op) (e : End) : List Op → Bool
  | [] => match ending c s last e with
    | .ok next => next.all fun (target, s) => (c.function.blocks[target]?).any fun b => isKept c s b.entry
    | .error _ => false
  | o :: rest => o.isClear c s && match op c s o with
    | .ok s => isClearFrom s last e rest
    | .error _ => false

end

end Mir
