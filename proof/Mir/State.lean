import Mir.Effects

/-!
What the checker knows, and what it does when something is used. This is about its `State` only, and not about memory.
-/

namespace Mir

variable {c : Context}

theorem of_filter {α : Type} {p : α → Bool} {l : List α} {a : α} (h : a ∈ l.filter p) : a ∈ l := (List.mem_filter.mp h).1

/-- A variable that the checker lets others use. -/
def Usable (s : State) (id : Nat) : Prop := id ∈ s.live ∧ id ∉ s.stale

/-- `s'` knows less than `s`, but has not lost any owner. -/
structure Weaker (c : Context) (s s' : State) : Prop where
  live : ∀ id, id ∈ s'.live → id ∈ s.live
  owners : ∀ id, c.isOwner id = true → id ∈ s.live → id ∈ s'.live
  usable : ∀ id, Usable s' id → Usable s id
  loans : ∀ id loan, Usable s' id → (id, loan) ∈ s.loans → (id, loan) ∈ s'.loans
  alone : ∀ place, place ∈ s'.alone → place ∈ s.alone

theorem Weaker.refl (s : State) : Weaker c s s := ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ h => h⟩

theorem Weaker.trans {s₁ s₂ s₃ : State} (h₁ : Weaker c s₁ s₂) (h₂ : Weaker c s₂ s₃) : Weaker c s₁ s₃ :=
  ⟨fun id h => h₁.live id (h₂.live id h), fun id ho h => h₂.owners id ho (h₁.owners id ho h), fun id h => h₁.usable id (h₂.usable id h),
    fun id l hu h => h₂.loans id l hu (h₁.loans id l (h₂.usable id hu) h), fun p h => h₁.alone p (h₂.alone p h)⟩

theorem weaker_forget (s : State) (id : Nat) : Weaker c s (s.forget id) :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ h => of_filter h⟩

theorem weaker_shared (s : State) (place : Place) : Weaker c s (s.shared place) :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ h => of_filter h⟩

theorem weaker_changed (s : State) (place : Place) : Weaker c s (s.changed place) :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ h => of_filter h⟩

theorem forget_alone {s : State} {id : Nat} {place : Place} (h : place ∈ (s.forget id).alone) : place.root ≠ some id := by
  have := (List.mem_filter.mp h).2
  intro hr
  simp [Place.mentions, hr] at this

theorem shared_alone {s : State} {p place : Place} (h : place ∈ (s.shared p).alone) : p.contains place = false := by
  have := (List.mem_filter.mp h).2
  simpa using this

theorem changed_alone {s : State} {p place : Place} (h : place ∈ (s.changed p).alone) : p.contains place = false := shared_alone (s := s) h

theorem not_owner {id : Nat} (h : (c.var id).kind ≠ .owned) : c.isOwner id = false := by simp [Context.isOwner, h]

/-- Ending variables takes nothing from any owner, and those cannot be used afterwards. -/
theorem invalidate_spec (s : State) (fuel : Nat) (ids : List Nat) :
    Weaker c s (invalidate c s fuel ids) ∧ ∀ id ∈ ids, ¬ Usable (invalidate c s fuel ids) id := by
  induction fuel generalizing s ids with
  | zero =>
    cases ids with
    | nil => simp [invalidate]; exact Weaker.refl s
    | cons id ids =>
      have none_ : ∀ x, ¬ Usable (invalidate c s 0 (id :: ids)) x := by
        rintro x ⟨h₁, h₂⟩
        exact h₂ (of_filter h₁)
      refine ⟨⟨fun x h => of_filter h, ?_, fun x h => absurd h (none_ x), fun x _ h => absurd h (none_ x), ?_⟩, fun x _ => none_ x⟩
      · intro x ho h
        refine List.mem_filter.mpr ⟨h, ?_⟩
        simp only [Context.isOwner, Bool.and_eq_true] at ho
        exact ho.1
      · intro place h; simp [invalidate] at h
  | succ fuel ih =>
    cases ids with
    | nil => simp [invalidate]; exact Weaker.refl s
    | cons id ids =>
      by_cases hu : Usable s id
      · -- One step, after which this one cannot be used.
        have step : ∀ ended : State, Weaker c s ended → ¬ Usable ended id → ∀ derived : List Nat,
            Weaker c s (invalidate c (ended.forget id) fuel (derived ++ ids)) ∧
              ∀ x ∈ id :: ids, ¬ Usable (invalidate c (ended.forget id) fuel (derived ++ ids)) x := by
          intro ended hw hn derived
          obtain ⟨h₁, h₂⟩ := ih (ended.forget id) (derived ++ ids)
          have hw' := (hw.trans (weaker_forget ended id)).trans h₁
          refine ⟨hw', fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · intro h; exact hn (h₁.usable x h)
          · exact h₂ x (by simp [hx])
        have hcond : (!s.live.contains id || s.stale.contains id) = false := by simp [hu.1, hu.2]
        by_cases hk : (c.var id).kind = .owned
        · have := step { s with stale := id :: s.stale }
            ⟨fun _ h => h, fun _ _ h => h, fun x h => ⟨h.1, fun hs => h.2 (by simp [hs])⟩, fun _ _ _ h => h, fun _ h => h⟩
            (by rintro ⟨_, h⟩; exact h (by simp))
          simpa [invalidate, hcond, hk, hu.1, hu.2] using this _
        · have := step { s with live := s.live.filter (· ≠ id), loans := s.loans.filter (·.1 ≠ id) }
            ⟨fun _ h => of_filter h,
              fun x ho h => List.mem_filter.mpr ⟨h, by
                have : x ≠ id := by rintro rfl; rw [not_owner hk] at ho; cases ho
                simpa using this⟩,
              fun x h => ⟨of_filter h.1, h.2⟩,
              fun x l h hl => List.mem_filter.mpr ⟨hl, by have := (List.mem_filter.mp h.1).2; simpa using this⟩,
              fun _ h => h⟩
            (by rintro ⟨h, _⟩; have := (List.mem_filter.mp h).2; simp at this)
          simpa [invalidate, hcond, hk, hu.1, hu.2] using this _
      · have hcond : (!s.live.contains id || s.stale.contains id) = true := by
          simp only [Usable, not_and, Classical.not_not] at hu
          by_cases hl : id ∈ s.live
          · simp [hl, hu hl]
          · simp [hl]
        obtain ⟨h₁, h₂⟩ := ih s ids
        have e : invalidate c s (fuel + 1) (id :: ids) = invalidate c s fuel ids := by simp only [invalidate, hcond, if_true]
        rw [e]
        refine ⟨h₁, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · intro h; exact hu (h₁.usable x h)
        · exact h₂ x hx

theorem touch_spec (s : State) (place : Place) (use : Use) :
    Weaker c s (touch c s place use) ∧
      ∀ id loan, (id, loan) ∈ s.loans → Usable (touch c s place use) id → loan.conflicts place use = false := by
  obtain ⟨h₁, h₂⟩ := invalidate_spec (c := c) s (fuel s) ((s.loans.filter fun (_, loan) => loan.conflicts place use).map (·.1))
  refine ⟨h₁, fun id loan hl hu => ?_⟩
  cases hc : loan.conflicts place use with
  | false => rfl
  | true => exact absurd hu (h₂ id (List.mem_map.mpr ⟨(id, loan), List.mem_filter.mpr ⟨hl, hc⟩, rfl⟩))

/-- Ending variables adds no loans. -/
theorem invalidate_loans (s : State) (fuel : Nat) (ids : List Nat) : ∀ l ∈ (invalidate c s fuel ids).loans, l ∈ s.loans := by
  induction fuel generalizing s ids with
  | zero => cases ids with
    | nil => intro l h; exact h
    | cons id ids => intro l h; simp [invalidate] at h
  | succ fuel ih =>
    cases ids with
    | nil => intro l h; exact h
    | cons id ids =>
      intro l h
      simp only [invalidate] at h
      split at h
      · exact ih s ids l h
      · have := ih _ _ l h
        split at this
        · exact this
        · exact of_filter this

theorem endLoans_spec (s : State) (id : Nat) :
    Weaker c s (endLoans c s id) ∧ ∀ other loan, (other, loan) ∈ s.loans → Usable (endLoans c s id) other → loan.place.root ≠ some id := by
  obtain ⟨h₁, h₂⟩ := invalidate_spec (c := c) s (fuel s) ((s.loans.filter fun (_, loan) => loan.place.root = some id).map (·.1))
  refine ⟨h₁, fun other loan hl hu hr => ?_⟩
  exact h₂ other (List.mem_map.mpr ⟨(other, loan), List.mem_filter.mpr ⟨hl, by simpa using hr⟩, rfl⟩) hu

/-! ## The monad of the checker -/

theorem ok_bind {α β : Type} {x : Checked α} {f : α → Checked β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem ok_pure {α : Type} {a b : α} (h : (pure a : Checked α) = .ok b) : a = b := by cases h; rfl

theorem no_throw {α : Type} {e : String} {b : α} : (throw e : Checked α) ≠ .ok b := by intro h; cases h

theorem ok_if {p : Prop} [Decidable p] {α : Type} {e : String} {x : Checked α} {b : α}
    (h : (if p then throw e else x) = .ok b) : ¬ p ∧ x = .ok b := by
  split at h
  · cases h
  · exact ⟨by assumption, h⟩

theorem ok_unless {ok : Bool} {e : String} (h : unless' ok e = .ok ()) : ok = true := by
  unfold unless' at h; split at h
  · assumption
  · cases h

theorem ok_forAll {α : Type} {check : α → Checked Unit} {l : List α} (h : forAll check l = .ok ()) : ∀ a ∈ l, check a = .ok () := by
  induction l with
  | nil => intro a ha; cases ha
  | cons b l ih =>
    obtain ⟨u, h₁, h₂⟩ := ok_bind h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h₁
    · exact ih h₂ a ha

theorem ok_mapError {α : Type} {x : Checked α} {f : String → String} {b : α} (h : x.mapError f = .ok b) : x = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact h

/-- What the checker has looked at when it lets somebody read a place. -/
theorem read_ok {s : State} {place : Place} {ty : Nat} (h : Mir.read c s place = .ok ty) :
    ∃ id known, place.root = some id ∧ Usable s id ∧ walk c s id place.path.reverse = .ok (ty, known) := by
  unfold Mir.read at h
  split at h
  · cases h
  · rename_i id hr
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h₁ h₂
        obtain ⟨⟨ty', known⟩, h₃, h₄⟩ := ok_bind h
        have := ok_pure h₄
        exact ⟨id, known, hr, ⟨by simpa using h₁, by simpa using h₂⟩, by rw [h₃]; simp_all⟩

theorem simple_steps {place : Place} (h : place.isSimple = true) : simple place.path := by
  simp only [Place.isSimple, Bool.and_eq_true, List.all_eq_true] at h
  intro s hs
  have := h.2 s hs
  cases s <;> simp_all

/-- The type of a simple place does not depend on what is known. -/
theorem walk_type {s s' : State} {id : Nat} {path : List Step} (hp : simple path) {ty : Nat} {known : Option (List Nat)}
    (h : walk c s id path = .ok (ty, known)) : ∃ known', walk c s' id path = .ok (ty, known') := by
  induction path generalizing ty known with
  | nil => simp only [walk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢; exact ⟨_, h.1, rfl⟩
  | cons step path ih =>
    simp only [walk] at h ⊢
    obtain ⟨⟨whole, k⟩, h₁, h₂⟩ := ok_bind h
    obtain ⟨ty', h₃, h₄⟩ := ok_bind h₂
    obtain ⟨k', h₅⟩ := ih (fun x hx => hp x (by simp [hx])) h₁
    have h₆ := ok_pure h₄
    simp only [Prod.mk.injEq] at h₆
    have h₇ : next c s' whole k' step = .ok ty' := by
      rcases hp step (by simp) with rfl | ⟨n, rfl⟩
      · unfold next at h₃ ⊢; split at h₃ <;> simp_all
      · unfold next at h₃ ⊢; split at h₃ <;> simp_all
    refine ⟨possible c s' ⟨some id, (step :: path).reverse⟩ (some step) whole k', ?_⟩
    rw [h₅]
    simp only [bind, Except.bind, h₇, h₆.1, pure, Except.pure]

end Mir
