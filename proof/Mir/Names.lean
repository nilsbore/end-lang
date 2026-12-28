import Mir.Program

/-!
Pointers that are variables, as in `let a = pair.left.mut`.

A program has the address of a place in such a variable. Here, the variable is another name for that place, which is the same as long as nothing on the way there
changes. That is so if the variable gets its value at one point only, and so do the variables on the way that say which element it is. The
checker knows the rest, since using the place in another way ends the pointer.
-/

namespace Mir

/-- All places that a statement or the end of a block names. -/
def Operand.map (g : Place → Place) : Operand → Operand
  | .copy place => .copy (g place)
  | o => o

def Input.map (g : Place → Place) : Input → Input
  | .read place => .read (g place)
  | i => i

def Arg.map (g : Place → Place) : Arg → Arg
  | .own v => .own (v.map g)
  | .borrow v => .borrow (v.map g)
  | .mut place => .mut (g place)
  | .lend place => .lend (g place)

def Value.map (g : Place → Place) : Value → Value
  | .use v => .use (v.map g)
  | .borrow place => .borrow (g place)
  | .address place => .address (g place)
  | .widen v => .widen (v.map g)
  | .boxed v => .boxed (v.map g)
  | .negate v => .negate (v.map g)
  | .not v => .not (v.map g)
  | .binary op a b => .binary op (a.map g) (b.map g)
  | .convert v => .convert (v.map g)
  | .length place => .length (g place)
  | .record items => .record (items.map (·.map g))
  | .case n items => .case n (items.map (·.map g))
  | .list items => .list (items.map (·.map g))
  | .func symbol => .func symbol
  | .closure symbol args => .closure symbol (args.map (·.map g))
  | .constant symbol => .constant symbol
  | .call callee args => .call (match callee with | .value place => .value (g place) | other => other) (args.map (·.map g))

def Op.map (g : Place → Place) : Op → Op
  | .assign target v => .assign target (v.map g)
  | .replace place v => .replace (g place) (v.map g)
  | .unique place => .unique (g place)
  | .release id => .release id

def End.map (g : Place → Place) : End → End
  | .branch yes no v => .branch yes no (v.map g)
  | .switch yes no place cases => .switch yes no (g place) cases
  | e => e

namespace Function
variable (f : Function)

def isGiven (id : Nat) : Bool := id < f.signature.params.length || f.captures.contains id

/-- The variables that a statement gives another value, or that somebody can change after it. -/
def _root_.Mir.Op.changed : Op → List Nat
  | .assign target v => target :: match v with
    | .address place => place.root.toList
    | .closure _ args | .call _ args => args.flatMap fun | .mut place | .lend place => place.root.toList | _ => []
    | _ => []
  | .replace place _ => place.root.toList
  | _ => []

/-- How often a variable gets a value. -/
def assigned (id : Nat) : Nat := (f.blocks.map fun b => b.ops.countP fun | .assign target _ => target = id | _ => false).sum

/-- Whether a variable has the same value for as long as it has one. -/
def isConstant (id : Nat) : Bool := (f.blocks.map fun b => (b.ops.flatMap (·.changed)).count id).sum + (if f.isGiven id then 1 else 0) ≤ 1

/-- The variables that say which element it is on the way to a place. -/
def _root_.Mir.Place.indices (place : Place) : List Nat := place.path.filterMap fun | .element (.var id) => some id | _ => none

/-- The pointers of a block that are only names. They get a place once, and so do the variables on the way there. Before a pointer has its place, those have
their values. So whenever one of them can get its value once more, in a loop, nobody can use the pointer before that gets its place again. -/
def namesIn (ops : List Op) : List (Nat × Place) := ops.filterMap fun
  | .assign target (.address place) =>
    if f.assigned target = 1 && !f.isGiven target && target ≠ f.result && place.indices.all f.isConstant then some (target, place) else none
  | _ => none

def names : List (Nat × Place) := f.blocks.flatMap fun b => f.namesIn b.ops

/-- What a place is called without names. One can be a part of what another one stands for. -/
def called (names : List (Nat × Place)) : (fuel : Nat) → Place → Place
  | 0, place => place
  | fuel + 1, place => match place.root.bind (List.lookup · names) with
    | some whole => called names fuel ⟨whole.root, whole.path ++ place.path⟩
    | none => place

/-- The function without such pointers. -/
def withoutNames : Function :=
  let names := f.names
  if names.isEmpty then f else
  let isName := fun id => names.any (·.1 = id)
  let g := called names names.length
  { f with
    -- They still look at the place at first, since that can stop the program.
    locals := f.locals.zipIdx.map fun (local_, id) => if isName id then { local_ with kind := .borrowed } else local_
    blocks := f.blocks.map fun b =>
      { entry := {
          live := b.entry.live.filter (!isName ·)
          stale := b.entry.stale
          loans := (b.entry.loans.filter (!isName ·.1)).map fun (id, loan) => (id, { loan with place := g loan.place })
          alone := b.entry.alone.map g
          cases := b.entry.cases.map fun (place, cases) => (g place, cases) }
        ops := b.ops.map fun
          | .assign target (.address place) => if isName target then .assign target (.borrow (g place)) else .assign target (.address (g place))
          | o => o.map g
        «end» := b.end.map g } }

end Function

/-- Whether the proof is about a function, once it has no names for places. -/
def Module.isCovered (m : Module) (f : Function) : Bool :=
  let g := f.withoutNames
  (m.context g).isCovered && (Mir.check (m.context g)).isOk && g.signature = f.signature && g.captures.map (g.locals.getD · default) = f.captures.map (f.locals.getD · default)

end Mir
