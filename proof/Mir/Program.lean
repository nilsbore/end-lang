import Mir.Effects
import Mir.Covered

/-!
Whole programs: functions call others, which have variables of their own.
-/

namespace Mir
open V

structure Program where
  types : Array Ty
  signatures : String → Option Signature
  captures : String → Option (List Param)
  /-- The functions that the proof is about. All others are only known by what they promise, see `Promise`. -/
  functions : String → Option Function

def Program.context (p : Program) (function : Function) : Context := { p with function }

def Arg.isSimple : Arg → Bool
  | .own v => v.isSimple
  | .borrow v => v.isSimple
  | .mut place | .lend place => place.isSimple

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

/-- What the proof is about: `isSimple`, and requests. -/
def Op.isCovered (o : Op) : Bool := match o.request with
  | .none => o.isSimple
  | .call _ _ args | .panic args => args.all (·.isSimple)
  | .apply _ place args => place.isSimple && args.all (·.isSimple)
  | .constant _ => true

/-- Whether a statement leaves pointers where they point. Only their parameters have some. -/
def Op.keepsPointers (f : Function) : Op → Bool
  | .assign target _ => (f.locals.getD target default).kind ≠ .pointer
  | _ => true

/-- The functions that the proof is about. -/
def Context.isCovered (c : Context) : Bool :=
  !c.function.signature.givesMut
    -- Only parameters and captured variables are pointers.
    && (List.range c.function.locals.length).all (fun id => (c.var id).kind ≠ .pointer || c.isGiven id)
    && c.function.blocks.all fun b => b.ops.all (fun o => o.isCovered && o.keepsPointers c.function) && b.end.isSimple && isClearFrom c b.entry b.ops.getLast? b.end b.ops

/-- What the functions in variables can change: which of their captured variables that is, and where it belongs. A function that gets such a value finds everything
in it, so this is only about those that were made here. -/
abbrev Made := Nat → List (Nat × Place)

def Made.set (made : Made) (id : Nat) (places : List (Nat × Place)) : Made := fun other => if other = id then places else made other

def captures : Nat → List Arg → List (Nat × Place)
  | _, [] => []
  | k, .mut place :: args | k, .lend place :: args => (k, place) :: captures (k + 1) args
  | k, _ :: args => captures (k + 1) args

/-- The same after a statement. -/
def Made.after (made : Made) : Op → Made
  | .assign target (.closure _ args) => made.set target (captures 0 args)
  | .assign target (.use (.move id)) => (made.set id []).set target (made id)
  | .assign target _ => made.set target []
  | .release id => made.set id []
  | _ => made

/-- Where something belongs that was lent: a path from a variable. -/
structure Home where
  root : Nat
  path : List Step

namespace Mem

/-- The arguments of a call. Who is called owns what is given away, and only looks at the others. -/
def args (c : Context) (m : Mem) (n : Nat → Int) : List Arg → Run (Mem × List V)
  | [] => pure (m, [])
  | arg :: rest => do
    let (m, v) ← match arg with
      | .own v => m.operand c (n 0) v
      | .borrow (.read place) => do pure (m, ← m.read c place)
      | .borrow (.const _ _) => pure (m, .num (n 0))
      -- See `lend`.
      | .mut _ | .lend _ => pure (m, .num 0)
    let (m, vs) ← m.args c (fun i => n (i + 1)) rest
    pure (m, v :: vs)

/-- The value of a place, where nothing is left. -/
def takeOut (m : Mem) (loc : Loc) (home : Home) : Run (Mem × V × Home) := do
  let v ← m.use loc
  if let .tag _ := v then throw .types
  let m ← m.put loc .lent
  pure (m, v, home)

/-- Nothing is left at a place. The value is with somebody else, who can change it. -/
def lendOne (c : Context) (m : Mem) (place : Place) : Run (Mem × V × Home) :=
  match place.root with
  | none => throw .types
  | some root => match c.isLentVar root, place.path with
    -- Something that a function has got itself, which can change it. Types do not tell what a function has captured.
    | true, [.value 0 k] => m.takeOut ⟨.var root, [k + 1]⟩ ⟨root, [.field (k + 1)]⟩
    | _, _ => do
      let loc ← m.locate c true place
      let path ← m.trail c ⟨.var root, []⟩ (c.var root).ty place.path
      m.takeOut loc ⟨root, path⟩

/-- After all arguments are there, those for `mut` parameters are lent. Several parts of the same value can be lent at the same time. -/
def lend (c : Context) (m : Mem) : List Arg → List V → Run (Mem × List V × List (Option Home))
  | .mut place :: args, _ :: vs => do
    let (m, v, home) ← m.lendOne c place
    let (m, vs, homes) ← m.lend c args vs
    pure (m, v :: vs, some home :: homes)
  | _ :: args, v :: vs => do
    let (m, vs, homes) ← m.lend c args vs
    pure (m, v :: vs, none :: homes)
  | _, _ => pure (m, [], [])

/-- Somebody gives back what was lent. That can be another value now. -/
def fillOne (c : Context) (m : Mem) (home : Home) (v : V) : Run Mem := do
  if !v.whole then throw .memory
  let loc ← m.follow true ⟨.var home.root, []⟩ home.path
  match ← m.at? loc with
  | .lent =>
    if !c.counted (c.var home.root).ty then bitsOnly v
    m.put loc v
  | _ => throw .memory

def fill (c : Context) (m : Mem) : List (Option Home) → List (Option V) → Run Mem
  | some home :: homes, some v :: vs => do fill c (← m.fillOne c home v) homes vs
  | some _ :: _, _ => throw .memory
  | none :: homes, _ :: vs => fill c m homes vs
  | none :: homes, [] => fill c m homes []
  | [], _ => pure m

/-- Everything that happens before somebody is called. -/
def pass (c : Context) (m : Mem) (n : Nat → Int) (args : List Arg) : Run (Mem × List V × List (Option Home)) := do
  let (m, vs) ← m.args c n args
  m.lend c args vs

/-- What comes back, but belongs nowhere. -/
def dropped (homes : List (Option Home)) (back : List (Option V)) : List Nat :=
  (List.zipWith (fun home v => match home, v with | none, some v => v.refs | _, _ => []) homes back).flatten

/-- Everything that happens after that: what was lent comes back, and the result becomes the value of a variable. -/
def resume (c : Context) (m : Mem) (homes : List (Option Home)) (back : List (Option V)) (target : Nat) (v : V) : Run Mem := do
  let m ← m.fill c homes back
  (m.setPending (dropped homes back ++ m.pending)).store c target v

/-- The variables of a function that is called come before all others. `captured` is what it has captured, if it has no name. -/
def enter (c : Context) (m : Mem) (vs captured : List V) : Mem :=
  { m with loc := fun i =>
      if i < c.function.locals.length then
        if i < vs.length then vs[i]? else if i ∈ c.function.captures then captured[c.function.captures.idxOf i]? else if (c.type (c.var i).ty).size = 0 then some .nil else none
      else m.loc (i - c.function.locals.length) }

/-- They are gone when it returns. -/
def leave (c : Context) (m : Mem) : Mem := { m with loc := fun i => m.loc (c.function.locals.length + i) }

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

/-- What is at a path that starts from a value. -/
def Within (m : Mem) (v : V) (p : List Step) (w : V) : Prop := Holds { m with loc := fun _ => some v } 0 p w

end Mem

/-! ## Functions that change something

What they change is lent to whoever gets them, as if it was a further `mut` argument. It is put into the value of the function for that, and taken out afterwards. -/

section
variable (c : Context) (made : Made)

/-- Whether this is a function that takes something along. All others are copied, which counts one more owner than a real program does. -/
def takesAlong (place : Place) : Bool := place.path.isEmpty && place.root.any fun id => c.isLentVar id || !(made id).isEmpty

/-- How an argument is passed. -/
def Arg.plain : Arg → Arg
  | .lend place => if takesAlong c made place then .mut place else .own (.copy place)
  | arg => arg

/-- What it takes along. -/
def Arg.along : Arg → List (Nat × Place)
  | .lend place => if takesAlong c made place then (place.root.map made).getD [] else []
  | _ => []

/-- Put values into a function, where there is nothing. -/
def V.plug (v : V) : List (Nat × V) → Run V
  | [] => pure v
  | (k, w) :: rest => match v.field (k + 1) with
    | some (.num _) => (v.setField (k + 1) w).plug rest
    | _ => throw .types

/-- Take them out again. -/
def V.unplug (v : V) : List Nat → Run (V × List V)
  | [] => pure (v, [])
  | k :: ks => match v.field (k + 1) with
    | some w => do
      let (v, ws) ← (v.setField (k + 1) (.num 0)).unplug ks
      pure (v, w :: ws)
    | none => throw .types

/-- The values of the parameters. `more` has what the functions among them take along, one after the other, and then others. -/
def gather : List (List Nat) → List V → List V → Run (List V × List V)
  | ks :: along, v :: vs, more => do
    if more.length < ks.length then throw .types
    let v ← v.plug (ks.zip (more.take ks.length))
    let (vs, more) ← gather along vs (more.drop ks.length)
    pure (v :: vs, more)
  | [], [], more => pure ([], more)
  | _, _, _ => throw .types

/-- The other way around: what comes back for each parameter, and what they took along. -/
def spread : List (List Nat) → List (Option V) → Run (List (Option V) × List (Option V))
  | ks :: along, some v :: back => do
    let (v, ws) ← v.unplug ks
    let (back, more) ← spread along back
    pure (some v :: back, ws.map some ++ more)
  | [] :: along, none :: back => do
    let (back, more) ← spread along back
    pure (none :: back, more)
  | [], [] => pure ([], [])
  | _, _ => throw .types

namespace Mem

/-- Everything that happens before somebody is called: the arguments, and what they and the function itself (`others`) take along. -/
def handOver (m : Mem) (n : Nat → Int) (args : List Arg) (others : List Place) : Run (Mem × List V × List V × List (Option Home)) := do
  let (m, vs, homes) ← m.pass c n (args.map (·.plain c made) ++ (args.flatMap (·.along c made)).map (.mut ·.2) ++ others.map .mut)
  let (vs, more) ← gather (args.map fun arg => (arg.along c made).map (·.1)) (vs.take args.length) (vs.drop args.length)
  pure (m, vs, more, homes)

/-- And everything after that. -/
def takeBack (m : Mem) (along : List (List Nat)) (homes : List (Option Home)) (back others : List (Option V)) (target : Nat) (v : V) : Run Mem := do
  let (back, more) ← spread along back
  m.resume c homes (back ++ more ++ others) target v

end Mem

/-- Which of the captured variables a function can change. -/
def Function.changing (f : Function) : List Nat := (List.range f.captures.length).filter fun k => (f.locals.getD (f.captures.getD k 0) default).kind = .pointer

/-- Where they are: with whoever made the function, or in its value. -/
def Function.others (f : Function) (place : Place) : List (Nat × Place) := match place.root with
  | some id => if c.isLentVar id && place.path.isEmpty then f.changing.map fun k => (k, ⟨some id, [.value 0 k]⟩)
    else if place.path.isEmpty then made id else []
  | none => []

/-- A function that changes something has what it has captured with itself, and all others on the heap. -/
def V.isInline : V → Bool
  | .cons _ _ => true
  | _ => false

/-- The captured variables of a function that is called, with those that it can change. -/
def replaced : List V → List (Nat × V) → List V
  | vs, [] => vs
  | vs, (k, w) :: rest => replaced (vs.set k w) rest

/-- What comes back from the parameters of a function, and from what it has captured. -/
def Context.back (c : Context) (m : Mem) : List (Option V) :=
  (List.range c.function.signature.params.length).map fun id => if (c.var id).kind = .pointer then m.loc id else none

def Context.othersBack (c : Context) (m : Mem) : List (Option V) := c.function.changing.map fun k => m.loc (c.function.captures.getD k 0)

/-- A function that is called, as an argument for itself. -/
def Place.called (place : Place) : Arg := if takesAlong c made place then .lend place else .borrow (.read place)

end

/-- Whether a function can be called like that. The type of a value says so for the functions that it stands for. -/
def Signature.fits (signature : Signature) (args : List Arg) : Bool :=
  !signature.givesMut && signature.params.length = args.length && (signature.params.zip args).all fun
    | (param, .own _) => param.kind = .owned
    | (param, .borrow _) => param.kind = .borrowed
    | (param, .mut _) | (param, .lend _) => param.kind = .pointer

/-- The owners among the arguments. -/
def given (a : Nat) (args : List Arg) (vs : List V) : List Nat :=
  List.zipWith (fun arg v => match arg with | .borrow _ => 0 | _ => occ a v) args vs

/-- The owners in what is given back. -/
def backs (a : Nat) (args : List Arg) (back : List (Option V)) : List Nat :=
  List.zipWith (fun arg v => match arg, v with | .mut _, some v | .lend _, some v => occ a v | _, _ => 0) args back

/-- A function that is waiting for another one, and where it goes on. -/
structure Frame where
  function : Function
  target : Nat
  ops : List Op
  last : End
  made : Made
  /-- What the functions among the arguments took along. -/
  along : List (List Nat) := []
  /-- Where everything belongs that it has lent. -/
  homes : List (Option Home) := []

/-- A program while it runs. -/
structure Config where
  function : Function
  ops : List Op
  last : End
  mem : Mem
  made : Made := fun _ => []
  /-- Who has called this function, the last one first. -/
  callers : List Frame := []
  /-- After the first function has returned. -/
  isDone : Bool := false

/-- The variables that own something or have got it to change it, with those of the callers after those of the function. -/
def owns : List Function → Nat → Bool
  | [], _ => false
  | f :: fs, i => if i < f.locals.length then (f.locals.getD i default).kind ≠ .borrowed else owns fs (i - f.locals.length)

def Config.owns (k : Config) : Nat → Bool := Mir.owns (k.function :: k.callers.map (·.function))

/-- What a function promises that the proof is not about, such as one in C: it gets `m` and `vs`, and leaves `m'` and `v`. -/
structure Promise (owns : Nat → Bool) (args : List Arg) (vs : List V) (m m' : Mem) (v : V) (back : List (Option V)) : Prop where
  /-- It has nothing to do with the variables of others. -/
  loc : m'.loc = m.loc
  /-- It has counted everything that it gave up. -/
  pending : m'.pending = []
  fresh : ∀ a, m'.size ≤ a → m'.heap a = none
  /-- Every object still counts its owners. The function has used up those among the arguments, and the result is one. -/
  counts : ∀ a, m'.count a + sum m.size (ownersAt m a) + (given a args vs).sum = m.count a + sum m'.size (ownersAt m' a) + occ a v + (backs a args back).sum
  /-- It gives something back for each argument that it can change, and for no other. -/
  returned : ∀ (i : Nat) (arg : Arg), args[i]? = some arg → match arg with
    | .mut _ | .lend _ => ∃ w : V, back[i]? = some (some w) ∧ w.whole = true
    | _ => back[i]? = some none
  length : back.length = args.length
  whole : v.whole = true
  /-- Nothing else is missing afterwards. -/
  holes : ∀ l, m'.at? l = .ok .lent → m.at? l = .ok .lent
  /-- It never changes or releases anything that somebody else owns. -/
  holds : ∀ i p w, owns i = true → Holds m i p w → Holds m' i p w
  /-- It only keeps what it was given, or could see. -/
  alone : ∀ i p a, owns i = true → Holds m i p (.ref a) → m.count a = 1 →
    (∀ arg v q, (arg, v) ∈ args.zip vs → m.Within v q (.ref a) → ¬ ∃ b, arg = .borrow b) → m'.count a = 1

section
variable (p : Program)

/-- Where a block can go on. -/
inductive Leads (k : Config) (target : Nat) : Prop where
  | goto : k.last = .goto target → Leads k target
  | branch (other v) : k.last = .branch target other v ∨ k.last = .branch other target v → k.mem.input (p.context k.function) v = .ok () → Leads k target
  | switch (yes no place cases found) : k.last = .switch yes no place cases → k.mem.caseAt (p.context k.function) place = .ok found →
      target = (if cases.contains found then yes else no) → Leads k target

/-- A function is called that the proof is not about. A function that is a value is one more argument for itself. -/
inductive Outside (k : Config) (first : Op) (target : Nat) : List Arg → Prop where
  | call {symbol args} : first.request = .call target symbol args → p.functions symbol = none → Outside k first target args
  | apply {place args v symbol captured} : first.request = .apply target place args → k.mem.read (p.context k.function) place = .ok v →
      k.mem.code v = .ok (symbol, captured) → p.functions symbol = none → Outside k first target (place.called (p.context k.function) k.made :: args)

/-- What can happen next. Numbers and conditions can be anything, so there can be several. -/
inductive Next : Config → Config → Prop where
  | settle {k m'} : k.mem.pending ≠ [] → k.mem.settle = .ok m' → Next k { k with mem := m' }
  | op {k first rest n m'} : k.mem.pending = [] → k.ops = first :: rest → first.request = .none →
      k.mem.op (p.context k.function) n first = .ok m' → Next k { k with ops := rest, mem := m', made := k.made.after first }
  | jump {k target} {b : Block} : k.mem.pending = [] → k.ops = [] → k.isDone = false →
      Leads p k target →
      k.function.blocks[target]? = some b → Next k { k with ops := b.ops, last := b.end }
  /-- A function is called. -/
  | call {k first rest target symbol args n m vs homes f} {b : Block} {bs} : k.mem.pending = [] → k.ops = first :: rest →
      first.request = .call target symbol args → k.mem.handOver (p.context k.function) k.made n args [] = .ok (m, vs, [], homes) →
      p.functions symbol = some f → f.captures = [] → f.blocks = b :: bs →
      -- Bits that nobody counts must not point at anything.
      (∀ i v, vs[i]? = some v → (p.context f).counted ((p.context f).var i).ty = false → bitsOnly v = .ok ()) →
      Next k { function := f, ops := b.ops, last := b.end, mem := m.enter (p.context f) vs [],
               callers := ⟨k.function, target, rest, k.last, k.made.after first, args.map fun arg => (arg.along (p.context k.function) k.made).map (·.1), homes⟩ :: k.callers }
  /-- The same for a value. What it has captured is lent like an argument. -/
  | apply {k first rest target place args n m vs ws homes v symbol captured f} {b : Block} {bs} : k.mem.pending = [] → k.ops = first :: rest →
      first.request = .apply target place args → k.mem.read (p.context k.function) place = .ok v → k.mem.code v = .ok (symbol, captured) →
      p.functions symbol = some f → (f.others (p.context k.function) k.made place).map (·.1) = f.changing → (f.changing = [] ∨ v.isInline = true) →
      k.mem.handOver (p.context k.function) k.made n args ((f.others (p.context k.function) k.made place).map (·.2)) = .ok (m, vs, ws, homes) →
      f.signature.fits args = true → f.captures.length = captured.length → f.blocks = b :: bs →
      (∀ i v, i < f.locals.length → (m.enter (p.context f) vs (replaced captured (f.changing.zip ws))).loc i = some v →
        (p.context f).counted ((p.context f).var i).ty = false → bitsOnly v = .ok ()) →
      Next k { function := f, ops := b.ops, last := b.end, mem := m.enter (p.context f) vs (replaced captured (f.changing.zip ws)),
               callers := ⟨k.function, target, rest, k.last, k.made.after first, args.map fun arg => (arg.along (p.context k.function) k.made).map (·.1), homes⟩ :: k.callers }
  /-- One that the proof is not about. -/
  | promise {k first rest target args n m vs homes m' v back m''} : k.mem.pending = [] → k.ops = first :: rest →
      Outside p k first target args → k.mem.handOver (p.context k.function) k.made n args [] = .ok (m, vs, [], homes) →
      Promise k.owns args vs m m' v back →
      m'.takeBack (p.context k.function) (args.map fun arg => (arg.along (p.context k.function) k.made).map (·.1)) homes back [] target v = .ok m'' →
      Next k { k with ops := rest, mem := m'', made := k.made.after first }
  | constant {k first rest target m' v m''} : k.mem.pending = [] → k.ops = first :: rest → first.request = .constant target →
      Promise k.owns [] [] k.mem m' v [] → m'.store (p.context k.function) target v = .ok m'' → Next k { k with ops := rest, mem := m'', made := k.made.after first }
  /-- It returns to its caller. -/
  | back {k f fs v m'} : k.mem.pending = [] → k.ops = [] → k.last = .return → k.callers = f :: fs →
      k.mem.loc k.function.result = some v →
      (k.mem.leave (p.context k.function)).takeBack (p.context f.function) f.along f.homes ((p.context k.function).back k.mem) ((p.context k.function).othersBack k.mem)
        f.target v = .ok m' →
      Next k { function := f.function, ops := f.ops, last := f.last, mem := m', made := f.made, callers := fs }
  | done {k} : k.mem.pending = [] → k.ops = [] → k.last = .return → k.callers = [] → Next k { k with isDone := true }

/-- Something goes wrong with memory in the next step. After a `panic`, there is none. -/
inductive GoesWrong : Config → Prop where
  | settle {k} : k.mem.settle = .error .memory → GoesWrong k
  | op {k first rest n} : k.mem.pending = [] → k.ops = first :: rest → first.request = .none →
      k.mem.op (p.context k.function) n first = .error .memory → GoesWrong k
  | condition {k yes no v} : k.mem.pending = [] → k.ops = [] → k.last = .branch yes no v → k.mem.input (p.context k.function) v = .error .memory → GoesWrong k
  | switch {k yes no place cases} : k.mem.pending = [] → k.ops = [] → k.last = .switch yes no place cases →
      k.mem.caseAt (p.context k.function) place = .error .memory → GoesWrong k
  /-- LLVM believes that this never happens, so anything could. -/
  | unreachable {k} : k.ops = [] → k.last = .unreachable → GoesWrong k
  /-- A function that changes something is copied, or becomes a part of something. -/
  | captured {k first rest id} : k.ops = first :: rest → id ∈ first.looks → k.made id ≠ [] → GoesWrong k
  | args {k first rest args n} : k.mem.pending = [] → k.ops = first :: rest →
      (first.request = .panic args ∨ ∃ target symbol, first.request = .call target symbol args) →
      k.mem.handOver (p.context k.function) k.made n args [] = .error .memory → GoesWrong k
  /-- There is a value where a result belongs, which nobody would release any more. Or something does not come back. -/
  | promise {k first rest target args n m vs homes m' v back} : k.mem.pending = [] → k.ops = first :: rest →
      Outside p k first target args → k.mem.handOver (p.context k.function) k.made n args [] = .ok (m, vs, [], homes) →
      Promise k.owns args vs m m' v back →
      m'.takeBack (p.context k.function) (args.map fun arg => (arg.along (p.context k.function) k.made).map (·.1)) homes back [] target v = .error .memory → GoesWrong k
  /-- Nobody knows what the function has captured. -/
  | unknown {k first rest target symbol args f} : k.ops = first :: rest → first.request = .call target symbol args → p.functions symbol = some f →
      f.captures ≠ [] → GoesWrong k
  | callee {k first rest target place args} : k.mem.pending = [] → k.ops = first :: rest → first.request = .apply target place args →
      k.mem.read (p.context k.function) place = .error .memory → GoesWrong k
  | code {k first rest target place args v} : k.mem.pending = [] → k.ops = first :: rest → first.request = .apply target place args →
      k.mem.read (p.context k.function) place = .ok v → k.mem.code v = .error .memory → GoesWrong k
  | apply {k first rest target place args n v symbol captured f} : k.mem.pending = [] → k.ops = first :: rest → first.request = .apply target place args →
      k.mem.read (p.context k.function) place = .ok v → k.mem.code v = .ok (symbol, captured) → p.functions symbol = some f →
      k.mem.handOver (p.context k.function) k.made n args ((f.others (p.context k.function) k.made place).map (·.2)) = .error .memory → GoesWrong k
  /-- The same if the value is one more argument. -/
  | applyOutside {k first rest target place args n} : k.mem.pending = [] → k.ops = first :: rest → first.request = .apply target place args →
      k.mem.handOver (p.context k.function) k.made n (place.called (p.context k.function) k.made :: args) [] = .error .memory → GoesWrong k
  | constant {k first rest target m' v} : k.mem.pending = [] → k.ops = first :: rest → first.request = .constant target →
      Promise k.owns [] [] k.mem m' v [] → m'.store (p.context k.function) target v = .error .memory → GoesWrong k
  | back {k f fs v} : k.mem.pending = [] → k.ops = [] → k.last = .return → k.callers = f :: fs →
      k.mem.loc k.function.result = some v →
      (k.mem.leave (p.context k.function)).takeBack (p.context f.function) f.along f.homes ((p.context k.function).back k.mem) ((p.context k.function).othersBack k.mem)
        f.target v = .error .memory → GoesWrong k
  | noResult {k} : k.ops = [] → k.last = .return → k.mem.loc k.function.result = none → GoesWrong k
  /-- A function returns, and has not released everything. -/
  | leak {k id v} : k.ops = [] → k.last = .return → id < k.function.locals.length → (p.context k.function).isOwner id = true →
      id ≠ k.function.result → k.mem.loc id = some v → GoesWrong k

inductive Steps : Config → Config → Prop where
  | refl {k} : Steps k k
  | step {a b d} : Steps a b → Next p b d → Steps a d

end

/-- What `Module.check` makes sure of, for all functions that the proof is about. -/
structure Program.Accepted (p : Program) : Prop where
  check : ∀ symbol f, p.functions symbol = some f → Mir.check (p.context f) = .ok ()
  covered : ∀ symbol f, p.functions symbol = some f → (p.context f).isCovered = true
  signature : ∀ symbol f, p.functions symbol = some f → p.signatures symbol = some f.signature
  captures : ∀ symbol f, p.functions symbol = some f → p.captures symbol = some (f.captures.map (f.locals.getD · default))
  /-- What has no size has nothing that is counted. -/
  empty : ∀ ty, ((p.types.getD ty default).size = 0) → (p.types.getD ty default).counted = false

end Mir
