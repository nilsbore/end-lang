import Mir.Program

/-!
A program that runs programs of the machine. The proof does not need it, but it shows that the machine really goes on, and does not only stand still where
something is difficult: `step` only does what `Next` allows.
-/

namespace Mir

/-- What happens next, if every number is `n`. Only for programs without functions that the proof is not about. -/
def Program.step (p : Program) (n : Int) (k : Config) : Run Config :=
  let c := p.context k.function
  let ns := fun _ => n
  if k.mem.pending ≠ [] then do pure { k with mem := ← k.mem.settle }
  else match k.ops with
  | first :: rest => match first.request with
    | .none => do pure { k with ops := rest, mem := ← k.mem.op c ns first, made := k.made.after first }
    | .call target symbol args => match p.functions symbol with
      | none => throw .types
      | some f => do
        let (m, vs, ws, homes) ← k.mem.handOver c k.made ns args []
        match ws, f.captures, f.blocks with
        | [], [], b :: _ =>
          if (List.range vs.length).all fun i => (p.context f).counted ((p.context f).var i).ty || (bitsOnly (vs.getD i .nil)).isOk then
            pure { function := f, ops := b.ops, last := b.end, mem := m.enter (p.context f) vs [],
                   callers := ⟨k.function, target, rest, k.last, k.made.after first, args.map fun arg => (arg.along c k.made).map (·.1), homes⟩ :: k.callers }
          else throw .types
        | _, _, _ => throw .types
    | .apply target place args => do
      let v ← k.mem.read c place
      let (symbol, captured) ← k.mem.code v
      match p.functions symbol with
      | none => throw .types
      | some f =>
        let others := f.others c k.made place
        let (m, vs, ws, homes) ← k.mem.handOver c k.made ns args (others.map (·.2))
        let m := m.enter (p.context f) vs (replaced captured (f.changing.zip ws))
        match f.blocks with
        | b :: _ =>
          if others.map (·.1) = f.changing ∧ (f.changing = [] ∨ v.isInline = true) ∧ f.signature.fits args = true ∧ f.captures.length = captured.length ∧
              ((List.range f.locals.length).all fun i => (p.context f).counted ((p.context f).var i).ty || (bitsOnly ((m.loc i).getD .nil)).isOk) = true then
            pure { function := f, ops := b.ops, last := b.end, mem := m,
                   callers := ⟨k.function, target, rest, k.last, k.made.after first, args.map fun arg => (arg.along c k.made).map (·.1), homes⟩ :: k.callers }
          else throw .types
        | [] => throw .types
    | _ => throw .types
  | [] => match k.last with
    | .goto target => if k.isDone then throw .types else match k.function.blocks[target]? with
      | some b => pure { k with ops := b.ops, last := b.end }
      | none => throw .types
    | .return => match k.callers with
      | [] => pure { k with isDone := true }
      | f :: fs => match k.mem.loc k.function.result with
        | none => throw .memory
        | some v => do
          let m ← (k.mem.leave c).takeBack (p.context f.function) f.along f.homes (c.back k.mem) (c.othersBack k.mem) f.target v
          pure { function := f.function, ops := f.ops, last := f.last, mem := m, made := f.made, callers := fs }
    | _ => throw .types

theorem bits_all {n : Nat} {counted : Nat → Bool} {value : Nat → V} (h : ((List.range n).all fun i => counted i || (bitsOnly (value i)).isOk) = true) {i : Nat} (hi : i < n)
    (hc : counted i = false) : bitsOnly (value i) = .ok () := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hc, Bool.false_or] at this
  cases hb : bitsOnly (value i) with
  | ok u => rfl
  | error e => rw [hb] at this; simp [Except.isOk, Except.toBool] at this

theorem run_ok {α β : Type} {r : Run α} {f : α → Run β} {b : β} (h : (r >>= f) = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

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
        cases h₂; exact .op hp ho hr h₁
      · rename_i target symbol args hr
        split at h
        · cases h
        · rename_i f hf
          obtain ⟨⟨m, vs, ws, homes⟩, h₁, h₂⟩ := run_ok h
          dsimp only at h₂
          split at h₂
          · rename_i b bs hcaptures hb
            split at h₂
            · rename_i hbits
              cases h₂
              refine .call hp ho hr h₁ hf hcaptures hb fun i v hv hc => ?_
              have hlt := (List.getElem?_eq_some_iff.mp hv).1
              have := bits_all (counted := fun i => (p.context f).counted ((p.context f).var i).ty) (value := fun i => vs.getD i .nil) hbits hlt hc
              simpa [List.getD_eq_getElem?_getD, hv] using this
            · cases h₂
          · cases h₂
      · rename_i target place args hr
        obtain ⟨v, hv, h⟩ := run_ok h
        obtain ⟨⟨symbol, captured⟩, hcode, h⟩ := run_ok h
        dsimp only at h
        split at h
        · cases h
        · rename_i f hf
          obtain ⟨⟨m, vs, ws, homes⟩, h₁, h₂⟩ := run_ok h
          dsimp only at h₂
          split at h₂
          · rename_i b bs hb
            split at h₂
            · rename_i hall
              obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hall
              cases h₂
              refine .apply hp ho hr hv hcode hf a₁ a₂ h₁ a₃ a₄ hb fun i w hi hw hc => ?_
              have := bits_all (counted := fun i => (p.context f).counted ((p.context f).var i).ty)
                (value := fun i => ((m.enter (p.context f) vs (replaced captured (f.changing.zip ws))).loc i).getD .nil) a₅ hi hc
              simpa [hw] using this
            · cases h₂
          · cases h₂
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

/-- Run a program to its end, in at most `fuel` steps. -/
def Program.runs (p : Program) (n : Int) : (fuel : Nat) → Config → Run Config
  | 0, _ => throw .stop
  | fuel + 1, k => if k.isDone then pure k else do p.runs n fuel (← p.step n k)

end Mir
