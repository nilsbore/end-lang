import Mir.Program

/-!
A program that runs programs of the machine. The proof does not need it, but it shows that the machine really goes on, and does not only stand still where
something is difficult: `step` only does what `Next` allows.
-/

namespace Mir

/-- Whether nothing in the variables of a function is counted where its type says so. -/
def Mem.isTyped (c : Site) (m : Mem) : Bool := (List.range c.width).all fun id =>
  c.isPointer id || c.counted (c.var id).ty || (m.loc (c.slot id)).all (·.isBits)

/-- Who is called with these values. -/
def Mem.callee (m : Mem) (vs : List V) : Request → Run (Nat × String × List V × List V)
  | .call target symbol _ => pure (target, symbol, vs, [])
  | .apply target _ _ => match vs with
    | v :: vs => do let (symbol, captured) ← m.code v; pure (target, symbol, vs, captured)
    | [] => throw .types
  | _ => throw .types

def Request.isNone : Request → Bool
  | .none => true
  | _ => false

/-- Whether a function has the type that a value promises which is called. -/
def Request.fits (r : Request) (c : Context) (f : Function) : Bool := match r with
  | .apply target _ args => f.signature.fits args (c.isPointer target)
  | _ => true

theorem is_none {r : Request} (h : r.isNone = true) : r = .none := by cases r <;> first | rfl | cases h

/-- What happens next, if every number is `n`. Only for programs without functions that nobody has checked. -/
def Program.step (p : Program) (n : Int) (k : Config) : Run Config :=
  let c := k.site p
  let ns := fun _ => n
  if k.mem.pending ≠ [] then do pure { k with mem := ← k.mem.settle }
  else match k.ops with
  | first :: rest => if first.request.isNone then do pure { k with ops := rest, mem := ← k.mem.op c ns first } else do
      let (m, vs) ← k.mem.pass c ns false first.request.args
      let (target, symbol, vs, captured) ← m.callee vs first.request
      match p.functions symbol with
      | none => throw .types
      | some f =>
        let site := p.site f c.top
        let m := m.enter site vs captured
        match f.blocks with
        | b :: _ =>
          if first.request.fits c f && f.holds captured && m.isTyped site then
            pure { function := f, off := c.top, ops := b.ops, last := b.end, mem := m, callers := ⟨k.function, k.off, target, rest, k.last⟩ :: k.callers }
          else throw .types
        | [] => throw .types
  | [] => match k.last with
    | .goto target => if k.isDone then throw .types else match k.function.blocks[target]? with
      | some b => pure { k with ops := b.ops, last := b.end }
      | none => throw .types
    | .branch yes no v => if k.isDone then throw .types else do
      -- The condition is a number too.
      k.mem.input c v
      match k.function.blocks[if n = 0 then no else yes]? with
      | some b => pure { k with ops := b.ops, last := b.end }
      | none => throw .types
    | .switch yes no place cases => if k.isDone then throw .types else do
      let found ← k.mem.caseAt c place
      match k.function.blocks[if cases.contains found then yes else no]? with
      | some b => pure { k with ops := b.ops, last := b.end }
      | none => throw .types
    | .return => match k.callers with
      | [] => pure { k with isDone := true }
      | f :: fs => match k.mem.loc (c.slot k.function.result) with
        | none => throw .memory
        | some v => do
          let m ← (k.mem.leave c).store (p.site f.function f.off) f.target v
          pure { function := f.function, off := f.off, ops := f.ops, last := f.last, mem := m, callers := fs }
    | _ => throw .types

theorem typed_all {c : Site} {m : Mem} (h : m.isTyped c = true) : Typed c m := by
  intro id v hid hp hc hv
  have := List.all_eq_true.mp h id (List.mem_range.mpr hid)
  simpa [hp, hc, hv] using this

theorem callee_calls {m : Mem} {vs vs' captured : List V} {r : Request} {target : Nat} {symbol : String} (h : m.callee vs r = .ok (target, symbol, vs', captured)) :
    Calls m vs r target symbol vs' captured := by
  unfold Mem.callee at h
  split at h
  · cases h; exact .func
  · split at h
    · obtain ⟨⟨symbol, captured⟩, h₁, h₂⟩ := run_ok h
      cases h₂; exact .value rfl h₁
    · cases h
  · cases h

/-- It only does what the machine does. -/
theorem Program.step_next {p : Program} {n : Int} {k k' : Config} (h : p.step n k = .ok k') : Next p k k' := by
  unfold Program.step at h
  dsimp only at h
  split at h
  · rename_i hp
    obtain ⟨m, h₁, h₂⟩ := run_ok h
    cases h₂; exact .settle hp h₁
  · rename_i hp
    have hp : k.mem.pending = [] := by simpa using hp
    split at h
    · rename_i first rest ho
      split at h
      · rename_i hr
        obtain ⟨m, h₁, h₂⟩ := run_ok h
        cases h₂; exact .op hp ho (is_none hr) h₁
      · obtain ⟨⟨m, vs⟩, h₁, h⟩ := run_ok h
        obtain ⟨⟨target, symbol, vs', captured⟩, h₂, h⟩ := run_ok h
        dsimp only at h
        split at h
        · cases h
        · rename_i f hf
          split at h
          · rename_i b bs hb
            split at h
            · rename_i hall
              simp only [Bool.and_eq_true] at hall
              cases h
              refine .call hp ho h₁ (callee_calls h₂) hf hb (fun place args hr => ?_) hall.1.2 (typed_all hall.2)
              have := hall.1.1
              rw [hr] at this; exact this
            · cases h
          · cases h
    · rename_i ho
      split at h
      · rename_i target hl
        split at h
        · cases h
        · rename_i hd
          split at h
          · rename_i b hb
            cases h; exact .jump hp ho (by simpa using hd) (.goto hl) hb
          · cases h
      · rename_i yes no v hl
        split at h
        · cases h
        · rename_i hd
          obtain ⟨_, h₁, h⟩ := run_ok h
          split at h
          · rename_i b hb
            cases h
            refine .jump hp ho (by simpa using hd) (.branch (if n = 0 then yes else no) v ?_ h₁) hb
            split
            · exact .inr hl
            · exact .inl hl
          · cases h
      · rename_i yes no place cases hl
        split at h
        · cases h
        · rename_i hd
          obtain ⟨found, h₁, h⟩ := run_ok h
          split at h
          · rename_i b hb
            cases h
            exact .jump hp ho (by simpa using hd) (.switch yes no place cases found hl h₁ rfl) hb
          · cases h
      · rename_i hl
        split at h
        · rename_i hc
          cases h; exact .done hp ho hl hc
        · rename_i f fs hc
          split at h
          · cases h
          · rename_i v hv
            obtain ⟨m, h₁, h₂⟩ := run_ok h
            cases h₂; exact .back hp ho hl hc hv h₁
      · cases h

/-! Threads take turns. -/

/-- The next statement of a thread. -/
def World.turn (p : Program) (n : Int) (i : Nat) (w : World) : Run World := match w.threads[i]? with
  | none => throw .types
  | some k => do
    let k' ← p.step n (w.see i k)
    if k'.mem.loc 0 = some (crowd (w.others i) w.kept) then pure { w with heap := k'.mem.heap, size := k'.mem.size, threads := w.threads.set i k' } else throw .types

theorem World.turn_goes {p : Program} {n : Int} {i : Nat} {w w' : World} (h : w.turn p n i = .ok w') : Goes p w w' := by
  unfold World.turn at h
  split at h
  · cases h
  · rename_i k hk
    obtain ⟨k', h₁, h₂⟩ := run_ok h
    split at h₂
    · rename_i h0; cases h₂; exact .thread hk (p.step_next h₁) h0
    · cases h₂

/-- The runtime takes the first things that it has, and starts a thread with them. -/
def World.start (p : Program) (symbol : String) (vs : List V) (w : World) : Run World :=
  let refs := (V.ofList vs).refs
  match p.functions symbol with
  | none => throw .types
  | some f => match f.blocks with
    | [] => throw .types
    | b :: _ =>
      if f.captures = [] ∧ f.signature.params.all (·.kind = .owned) ∧ vs.length = f.signature.params.length ∧ vs.all (·.isData) ∧ w.kept = refs ++ w.kept.drop refs.length ∧
          (w.bare.enter (p.site f 1) vs []).isTyped (p.site f 1) then
        pure { w with threads := w.threads ++ [p.thread f b w.bare vs], kept := w.kept.drop refs.length }
      else throw .types

theorem World.start_goes {p : Program} {symbol : String} {vs : List V} {w w' : World} (h : w.start p symbol vs = .ok w') : Goes p w w' := by
  unfold World.start at h
  dsimp only at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i b bs hb
      split at h
      · rename_i hall
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hall
        cases h
        refine .start hf hb h₁ (fun param hp => by simpa using List.all_eq_true.mp h₂ param hp) h₃ (fun v hv => by simpa using List.all_eq_true.mp h₄ v hv) (fun a => ?_) (typed_all h₆)
        have := congrArg (List.count a) h₅
        rw [List.count_append, V.occ_refs] at this; omega
      · cases h

/-- A thread has ended. -/
def World.finish (i : Nat) (w : World) : Run World := match w.threads[i]? with
  | none => throw .types
  | some k => match k.mem.loc (k.off + k.function.result) with
    | none => throw .types
    | some v => if k.isDone = true ∧ k.mem.pending = [] ∧ (k.function.locals.getD k.function.result default).kind = .owned then
        pure { w with threads := w.threads.eraseIdx i, kept := v.refs ++ w.kept }
      else throw .types

theorem World.finish_goes {p : Program} {i : Nat} {w w' : World} (h : w.finish i = .ok w') : Goes p w w' := by
  unfold World.finish at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · cases h
    · rename_i v hv
      split at h
      · rename_i hall
        cases h; exact .finish hk hall.1 hall.2.1 hall.2.2 hv
      · cases h

/-- Run a thread until its function has returned. -/
def World.whole (p : Program) (n : Int) (i : Nat) : (fuel : Nat) → World → Run World
  | 0, _ => throw .stop
  | fuel + 1, w => if (w.threads[i]?.all (·.isDone)) then pure w else do World.whole p n i fuel (← w.turn p n i)

/-- Run a program to its end, in at most `fuel` steps. -/
def Program.runs (p : Program) (n : Int) : (fuel : Nat) → Config → Run Config
  | 0, _ => throw .stop
  | fuel + 1, k => if k.isDone then pure k else do p.runs n fuel (← p.step n k)

end Mir
