import Mir.Lend

/-!
What functions take along that change something: it is put into them, and taken out again. Nothing gets lost.
-/

namespace Mir
open V

theorem whole_setField {v w new : V} {n : Nat} (hv : v.whole = true) (hf : v.field n = some w) (hn : new.whole = true) : (v.setField n new).whole = true := by
  cases h : (v.setField n new).whole with
  | true => rfl
  | false =>
    obtain ⟨path, hp⟩ := whole_spec h
    have := set_lent (v := v) (p := [n]) hn (by simpa [V.set, hf] using hp)
    have := get_whole hv this
    simp [V.whole] at this

/-- The owners in what comes back. -/
def ownersAll (a : Nat) (vs : List (Option V)) : Nat := (vs.map fun v => (v.map (occ a)).getD 0).sum

def ownersOf_ (a : Nat) (vs : List V) : Nat := (vs.map (occ a)).sum

theorem ownersAll_append (a : Nat) (vs ws : List (Option V)) : ownersAll a (vs ++ ws) = ownersAll a vs + ownersAll a ws := by simp [ownersAll]

theorem ownersOf_append (a : Nat) (vs ws : List V) : ownersOf_ a (vs ++ ws) = ownersOf_ a vs + ownersOf_ a ws := by simp [ownersOf_]

theorem ownersAll_some (a : Nat) (vs : List V) : ownersAll a (vs.map some) = ownersOf_ a vs := by
  simp only [ownersAll, ownersOf_, List.map_map]; rfl

theorem plug_ok {v v' : V} {places : List (Nat × V)} (h : v.plug places = .ok v') :
    (∀ a, occ a v' = occ a v + ownersOf_ a (places.map (·.2))) ∧ (v.whole = true → (∀ w ∈ places.map (·.2), w.whole = true) → v'.whole = true) := by
  induction places generalizing v with
  | nil => cases h; exact ⟨fun a => by simp [ownersOf_], fun h _ => h⟩
  | cons x rest ih =>
    obtain ⟨k, w⟩ := x
    simp only [V.plug] at h
    split at h
    · rename_i n hf
      obtain ⟨h₁, h₂⟩ := ih h
      refine ⟨fun a => ?_, fun hv hw => h₂ (whole_setField hv hf (hw w (by simp))) fun u hu => hw u (by simp only [List.map_cons, List.mem_cons]; exact .inr hu)⟩
      have := occ_setField hf w a
      rw [h₁]
      simp only [ownersOf_, List.map_cons, List.sum_cons, occ] at *
      omega
    · cases h

theorem unplug_ok {v v' : V} {ks : List Nat} {ws : List V} (h : v.unplug ks = .ok (v', ws)) :
    (∀ a, occ a v = occ a v' + ownersOf_ a ws) ∧ ws.length = ks.length ∧ (v.whole = true → v'.whole = true ∧ ∀ w ∈ ws, w.whole = true) := by
  induction ks generalizing v ws with
  | nil => cases h; exact ⟨fun a => by simp [ownersOf_], rfl, fun h => ⟨h, fun _ h => by simp at h⟩⟩
  | cons k ks ih =>
    simp only [V.unplug] at h
    split at h
    · rename_i w hf
      cases hr : (v.setField (k + 1) (.num 0)).unplug ks with
      | error e => rw [hr] at h; cases h
      | ok r =>
        obtain ⟨v₁, ws₁⟩ := r
        rw [hr] at h; cases h
        obtain ⟨h₁, h₂, h₃⟩ := ih hr
        refine ⟨fun a => ?_, by simp [h₂], fun hv => ?_⟩
        · have := occ_setField hf (.num 0) a
          have := h₁ a
          simp only [ownersOf_, List.map_cons, List.sum_cons, occ] at *
          omega
        · obtain ⟨h₄, h₅⟩ := h₃ (whole_setField hv hf (by simp [V.whole]))
          refine ⟨h₄, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact get_whole (path := [k + 1]) hv (by simp [V.get, hf])
          · exact h₅ u hu
    · cases h

theorem unplug_error {v : V} {ks : List Nat} {e : Fault} (h : v.unplug ks = .error e) : e ≠ .memory := by
  induction ks generalizing v with
  | nil => cases h
  | cons k ks ih =>
    simp only [V.unplug] at h
    split at h
    · cases hr : (v.setField (k + 1) (.num 0)).unplug ks with
      | error e' => rw [hr] at h; cases h; exact ih hr
      | ok r => rw [hr] at h; cases h
    · cases h; nofun

theorem plug_error {v : V} {places : List (Nat × V)} {e : Fault} (h : v.plug places = .error e) : e ≠ .memory := by
  induction places generalizing v with
  | nil => cases h
  | cons x rest ih =>
    simp only [V.plug] at h
    split at h
    · exact ih h
    · cases h; nofun

theorem gather_error {along : List (List Nat)} {vs more : List V} {e : Fault} (h : gather along vs more = .error e) : e ≠ .memory := by
  induction along generalizing vs more with
  | nil => cases vs <;> cases h; nofun
  | cons ks along ih =>
    cases vs with
    | nil => cases h; nofun
    | cons v vs =>
      simp only [gather, bind, Except.bind] at h
      split at h
      · cases h; nofun
      · simp only [pure, Except.pure] at h
        split at h
        · rename_i hp; cases h; exact plug_error hp
        · split at h
          · rename_i hg; cases h; exact ih hg
          · cases h

/-- Each value gets what belongs to it. `counted` says which of them have owners. -/
theorem gather_ok {along : List (List Nat)} {vs vs' more rest : List V} (h : gather along vs more = .ok (vs', rest)) :
    vs.length = along.length ∧ vs'.length = along.length ∧ rest = more.drop (along.map (·.length)).sum ∧ (along.map (·.length)).sum ≤ more.length ∧
      (∀ a, ownersOf_ a vs' + ownersOf_ a rest = ownersOf_ a vs + ownersOf_ a more) ∧
      ((∀ v ∈ vs, v.whole = true) → (∀ v ∈ more, v.whole = true) → (∀ v ∈ vs', v.whole = true) ∧ ∀ v ∈ rest, v.whole = true) ∧
      ∀ i : Nat, along[i]? = some [] → vs'[i]? = vs[i]? := by
  induction along generalizing vs vs' more with
  | nil =>
    cases vs with
    | nil => cases h; exact ⟨rfl, rfl, by simp, by simp, fun a => by simp [ownersOf_], fun h₁ h₂ => ⟨h₁, h₂⟩, fun i h => by simp at h⟩
    | cons => cases h
  | cons ks along ih =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      simp only [gather, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i hlen
        simp only [pure, Except.pure] at h
        cases hp : v.plug (ks.zip (more.take ks.length)) with
        | error e => rw [hp] at h; cases h
        | ok w =>
          rw [hp] at h
          dsimp only at h
          cases hg : gather along vs (more.drop ks.length) with
          | error e => rw [hg] at h; cases h
          | ok r =>
            obtain ⟨vs₁, rest₁⟩ := r
            rw [hg] at h; cases h
            obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih hg
            obtain ⟨p₁, p₂⟩ := plug_ok hp
            have hsnd : (ks.zip (more.take ks.length)).map (·.2) = more.take ks.length := by
              rw [List.map_snd_zip]; simp; omega
            rw [hsnd] at p₁ p₂
            refine ⟨by simp [h₁], by simp [h₂], ?_, ?_, fun a => ?_, fun hv hm => ?_, fun i hi => ?_⟩
            · have h₃ : rest₁ = _ := h₃
              rw [h₃, List.drop_drop]; simp
            · simp only [List.length_drop] at h₄; simp only [List.map_cons, List.sum_cons]; omega
            · have e₁ := h₅ a
              have e₂ := p₁ a
              have e₃ := ownersOf_append a (more.take ks.length) (more.drop ks.length)
              rw [List.take_append_drop] at e₃
              simp only [ownersOf_, List.map_cons, List.sum_cons] at *
              omega
            · obtain ⟨e₁, e₂⟩ := h₆ (fun u hu => hv u (by simp [hu])) (fun u hu => hm u (List.mem_of_mem_drop hu))
              refine ⟨fun u hu => ?_, e₂⟩
              rcases List.mem_cons.mp hu with rfl | hu
              · exact p₂ (hv v (by simp)) fun u hu => hm u (List.mem_of_mem_take hu)
              · exact e₁ u hu
            · cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi
                cases hp; rfl
              | succ i => simpa using h₇ i (by simpa using hi)

theorem spread_error {along : List (List Nat)} {back : List (Option V)} {e : Fault} (h : spread along back = .error e) : e ≠ .memory := by
  induction along generalizing back with
  | nil => cases back <;> cases h; nofun
  | cons ks along ih =>
    cases back with
    | nil => cases ks <;> cases h <;> nofun
    | cons v back =>
      cases v with
      | none =>
        cases ks with
        | nil =>
          simp only [spread, bind, Except.bind] at h
          split at h
          · rename_i hs; cases h; exact ih hs
          · cases h
        | cons => cases h; nofun
      | some v =>
        simp only [spread, bind, Except.bind] at h
        split at h
        · rename_i hu; cases h; exact unplug_error hu
        · split at h
          · rename_i hs; cases h; exact ih hs
          · cases h

theorem spread_ok {along : List (List Nat)} {back own more : List (Option V)} (h : spread along back = .ok (own, more)) :
    back.length = along.length ∧ own.length = along.length ∧ more.length = (along.map (·.length)).sum ∧
      (∀ a, ownersAll a back = ownersAll a own + ownersAll a more) ∧
      ((∀ v, some v ∈ back → v.whole = true) → (∀ v, some v ∈ own → v.whole = true) ∧ ∀ v ∈ more, ∃ w, v = some w ∧ w.whole = true) ∧
      ∀ i : Nat, back[i]? = some none ↔ own[i]? = some none := by
  induction along generalizing back own more with
  | nil =>
    cases back with
    | nil => cases h; exact ⟨rfl, rfl, rfl, fun a => rfl, fun h => ⟨h, fun _ h => by simp at h⟩, fun i => .rfl⟩
    | cons => cases h
  | cons ks along ih =>
    cases back with
    | nil => cases ks <;> cases h
    | cons v back =>
      cases v with
      | none =>
        cases ks with
        | nil =>
          simp only [spread, bind, Except.bind] at h
          cases hs : spread along back with
          | error e => rw [hs] at h; cases h
          | ok r =>
            obtain ⟨own₁, more₁⟩ := r
            rw [hs] at h; cases h
            obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih hs
            refine ⟨by simp [h₁], by simp [h₂], by simp [h₃], fun a => ?_, fun hv => ?_, fun i => ?_⟩
            · have := h₄ a; simp only [ownersAll, List.map_cons, List.sum_cons, Option.map_none, Option.getD_none] at *; omega
            · obtain ⟨e₁, e₂⟩ := h₅ fun u hu => hv u (by simp [hu])
              exact ⟨fun u hu => e₁ u (by simpa using hu), e₂⟩
            · cases i with
              | zero => simp
              | succ i => simpa using h₆ i
        | cons => cases h
      | some v =>
        simp only [spread, bind, Except.bind] at h
        cases hu : v.unplug ks with
        | error e => rw [hu] at h; cases h
        | ok r =>
          obtain ⟨v₁, ws⟩ := r
          rw [hu] at h
          dsimp only at h
          cases hs : spread along back with
          | error e => rw [hs] at h; cases h
          | ok r =>
            obtain ⟨own₁, more₁⟩ := r
            rw [hs] at h; cases h
            obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih hs
            obtain ⟨u₁, u₂, u₃⟩ := unplug_ok hu
            refine ⟨by simp [h₁], by simp [h₂], by simp [h₃, u₂], fun a => ?_, fun hv => ?_, fun i => ?_⟩
            · have e₁ := h₄ a
              have e₂ := u₁ a
              rw [ownersAll_append, ownersAll_some]
              simp only [ownersAll, List.map_cons, List.sum_cons, Option.map_some, Option.getD_some] at *; omega
            · obtain ⟨e₁, e₂⟩ := h₅ fun u hu => hv u (by simp [hu])
              obtain ⟨e₃, e₄⟩ := u₃ (hv v (by simp))
              refine ⟨fun u hu => ?_, fun u hu => ?_⟩
              · rcases List.mem_cons.mp hu with h' | hu
                · cases h'; exact e₃
                · exact e₁ u hu
              · rcases List.mem_append.mp hu with hu | hu
                · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu; exact ⟨w, rfl, e₄ w hw⟩
                · exact e₂ u hu
            · cases i with
              | zero => simp
              | succ i => simpa using h₆ i

/-- What comes back either belongs somewhere, or is given up. -/
theorem backOwners_dropped (a : Nat) {homes : List (Option Home)} {back : List (Option V)} (h : homes.length = back.length) :
    ownersAll a back = (backOwners a homes back).sum + (Mem.dropped homes back).count a := by
  induction homes generalizing back with
  | nil => cases back with
    | nil => rfl
    | cons => simp at h
  | cons home homes ih => cases back with
    | nil => simp at h
    | cons v back =>
      have := ih (back := back) (by simpa using h)
      cases home <;> cases v <;>
        simp_all [ownersAll, backOwners, Mem.dropped, List.count_append, occ_refs] <;> omega

end Mir
