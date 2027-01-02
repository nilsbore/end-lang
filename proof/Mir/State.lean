import Mir.Effects

/-!
What the checker knows, and what it does when something is used. This is about its `State` only, and not about memory.
-/

namespace Mir

variable {c : Context}

theorem of_filter {α : Type} {p : α → Bool} {l : List α} {a : α} (h : a ∈ l.filter p) : a ∈ l := (List.mem_filter.mp h).1

/-- A variable that the checker lets others use. -/
def Usable (s : State) (id : Nat) : Prop := id ∈ s.live ∧ id ∉ s.stale

/-- `s'` knows less than `s`. -/
structure Weaker₀ (s s' : State) : Prop where
  live : ∀ id, id ∈ s'.live → id ∈ s.live
  usable : ∀ id, Usable s' id → Usable s id
  loans : ∀ id loan, Usable s' id → (id, loan) ∈ s.loans → (id, loan) ∈ s'.loans
  alone : ∀ place, place ∈ s'.alone → place ∈ s.alone
  cases : ∀ fact, fact ∈ s'.cases → fact ∈ s.cases

/-- The same, but it has not lost any owner. -/
structure Weaker (c : Context) (s s' : State) : Prop extends Weaker₀ s s' where
  owners : ∀ id, c.isOwner id = true → id ∈ s.live → id ∈ s'.live

/-- In another order. -/
theorem Weaker.of {c : Context} {s s' : State} (live : ∀ id, id ∈ s'.live → id ∈ s.live) (owners : ∀ id, c.isOwner id = true → id ∈ s.live → id ∈ s'.live)
    (usable : ∀ id, Usable s' id → Usable s id) (loans : ∀ id loan, Usable s' id → (id, loan) ∈ s.loans → (id, loan) ∈ s'.loans)
    (alone : ∀ place, place ∈ s'.alone → place ∈ s.alone) (cases : ∀ fact, fact ∈ s'.cases → fact ∈ s.cases) : Weaker c s s' :=
  ⟨⟨live, usable, loans, alone, cases⟩, owners⟩

theorem Weaker.refl (s : State) : Weaker c s s := .of (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h) (fun _ h => h) (fun _ h => h)

theorem Weaker.trans {s₁ s₂ s₃ : State} (h₁ : Weaker c s₁ s₂) (h₂ : Weaker c s₂ s₃) : Weaker c s₁ s₃ :=
  .of (fun id h => h₁.live id (h₂.live id h)) (fun id ho h => h₂.owners id ho (h₁.owners id ho h)) (fun id h => h₁.usable id (h₂.usable id h))
    (fun id l hu h => h₂.loans id l hu (h₁.loans id l (h₂.usable id hu) h)) (fun p h => h₁.alone p (h₂.alone p h))
    (fun f h => h₁.cases f (h₂.cases f h))

theorem weaker_forget (s : State) (id : Nat) : Weaker c s (s.forget id) :=
  .of (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h) (fun _ h => of_filter h) (fun _ h => of_filter h)

theorem weaker_shared (s : State) (place : Place) : Weaker c s (s.shared place) :=
  .of (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h) (fun _ h => of_filter h) (fun _ h => h)

theorem weaker_changed (s : State) (place : Place) : Weaker c s (s.changed place) :=
  .of (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h) (fun _ h => of_filter h) (fun _ h => of_filter h)

theorem forget_alone {s : State} {id : Nat} {place : Place} (h : place ∈ (s.forget id).alone) : place.root ≠ some id := by
  have := (List.mem_filter.mp h).2
  intro hr
  simp [Place.mentions, hr] at this

theorem shared_alone {s : State} {p place : Place} (h : place ∈ (s.shared p).alone) : p.contains place = false := by
  have := (List.mem_filter.mp h).2
  simpa using this

theorem changed_still {s : State} {p place : Place} (h : place ∈ (s.changed p).alone) :
    p.contains place = false ∧ ∀ id, p.root = some id → place.isIndexedBy id = false := by
  have := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  refine ⟨this.1, fun id hid => ?_⟩
  simpa [hid] using this.2

theorem changed_alone {s : State} {p place : Place} (h : place ∈ (s.changed p).alone) : p.contains place = false := (changed_still h).1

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
      refine ⟨.of (fun x h => of_filter h) ?_ (fun x h => absurd h (none_ x)) (fun x _ h => absurd h (none_ x)) ?_ (fun f h => by simp [invalidate] at h), fun x _ => none_ x⟩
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
            (.of (fun _ h => h) (fun _ _ h => h) (fun x h => ⟨h.1, fun hs => h.2 (by simp [hs])⟩) (fun _ _ _ h => h) (fun _ h => h) (fun _ h => h))
            (by rintro ⟨_, h⟩; exact h (by simp))
          simpa [invalidate, hcond, hk, hu.1, hu.2] using this _
        · have := step { s with live := s.live.filter (· ≠ id), loans := s.loans.filter (·.1 ≠ id) }
            (.of (fun _ h => of_filter h)
              (fun x ho h => List.mem_filter.mpr ⟨h, by
                have : x ≠ id := by rintro rfl; rw [not_owner hk] at ho; cases ho
                simpa using this⟩)
              (fun x h => ⟨of_filter h.1, h.2⟩)
              (fun x l h hl => List.mem_filter.mpr ⟨hl, by have := (List.mem_filter.mp h.1).2; simpa using this⟩)
              (fun _ h => h) (fun _ h => h))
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
    ∃ id known, place.root = some id ∧ Usable s id ∧ (place.path = [] ∨ s.carries place = false ∧ c.isLent place = false) ∧ walk c s id place.path.reverse = .ok (ty, known) := by
  unfold Mir.read at h
  split at h
  · cases h
  · rename_i id hr
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i h₁ h₂ h₅
          obtain ⟨⟨ty', known⟩, h₃, h₄⟩ := ok_bind h
          have := ok_pure h₄
          refine ⟨id, known, hr, ⟨by simpa using h₁, by simpa using h₂⟩, ?_, by rw [h₃]; simp_all⟩
          cases hp : place.path with
          | nil => exact .inl rfl
          | cons s p => right; simpa [hp, Context.isLent, hr] using h₅

/-! ## What comes from what -/

/-- Whatever somebody can use only comes from what can be used itself. -/
def Linked (s : State) : Prop := ∀ x l z, Usable s x → (x, l) ∈ s.loans → l.place.root = some z → Usable s z

theorem invalidate_linked (s : State) (fuel : Nat) (ids : List Nat)
    (h : ∀ x l z, Usable s x → (x, l) ∈ s.loans → l.place.root = some z → Usable s z ∨ x ∈ ids) : Linked (invalidate c s fuel ids) := by
  induction fuel generalizing s ids with
  | zero =>
    cases ids with
    | nil => intro x l z hx hl hz; simpa using h x l z hx hl hz
    | cons id ids => rintro x l z ⟨h₁, h₂⟩; exact absurd (of_filter h₁) h₂
  | succ fuel ih =>
    cases ids with
    | nil => intro x l z hx hl hz; simpa using h x l z hx hl hz
    | cons id ids =>
      by_cases hu : Usable s id
      · have hcond : (!s.live.contains id || s.stale.contains id) = false := by simp [hu.1, hu.2]
        simp only [invalidate, hcond, Bool.false_eq_true, if_false]
        apply ih
        have key : ∀ ended : State, Weaker c s ended → (∀ l ∈ ended.loans, l ∈ s.loans) → (∀ z, z ≠ id → Usable s z → Usable ended z) → ¬ Usable ended id →
            ∀ x l z, Usable (ended.forget id) x → (x, l) ∈ (ended.forget id).loans → l.place.root = some z → Usable (ended.forget id) z ∨
              x ∈ ((s.loans.filter fun (_, loan) => loan.place.root = some id).map (·.1)) ++ ids := by
          intro ended hw hsub hstay hn x l z hx hl hz
          have hx' : Usable ended x := hx
          by_cases hzi : z = id
          · subst hzi
            exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(x, l), List.mem_filter.mpr ⟨hsub _ hl, by simpa using hz⟩, rfl⟩))
          · rcases h x l z (hw.usable x hx') (hsub _ hl) hz with h' | h'
            · exact .inl (hstay z hzi h')
            · rcases List.mem_cons.mp h' with rfl | h'
              · exact absurd hx' hn
              · exact .inr (List.mem_append_right _ h')
        split
        · refine key _ (.of (fun _ h => h) (fun _ _ h => h) (fun x h => ⟨h.1, fun hs => h.2 (by simp [hs])⟩) (fun _ _ _ h => h) (fun _ h => h) (fun _ h => h))
            (fun _ h => h) (fun z hz hu => ⟨hu.1, by simp [hz, hu.2]⟩) (by rintro ⟨_, h⟩; exact h (by simp))
        · rename_i hk
          refine key _ (.of (fun _ h => of_filter h)
              (fun x ho h => List.mem_filter.mpr ⟨h, by
                have : x ≠ id := by rintro rfl; rw [not_owner hk] at ho; cases ho
                simpa using this⟩)
              (fun x h => ⟨of_filter h.1, h.2⟩)
              (fun x l h hl => List.mem_filter.mpr ⟨hl, by have := (List.mem_filter.mp h.1).2; simpa using this⟩)
              (fun _ h => h) (fun _ h => h))
            (fun _ h => of_filter h) (fun z hz hu => ⟨List.mem_filter.mpr ⟨hu.1, by simpa using hz⟩, hu.2⟩)
            (by rintro ⟨h, _⟩; have := (List.mem_filter.mp h).2; simp at this)
      · have hcond : (!s.live.contains id || s.stale.contains id) = true := by
          simp only [Usable, not_and, Classical.not_not] at hu
          by_cases hl : id ∈ s.live
          · simp [hl, hu hl]
          · simp [hl]
        have e : invalidate c s (fuel + 1) (id :: ids) = invalidate c s fuel ids := by simp only [invalidate, hcond, if_true]
        rw [e]
        apply ih
        intro x l z hx hl hz
        rcases h x l z hx hl hz with h' | h'
        · exact .inl h'
        · rcases List.mem_cons.mp h' with rfl | h'
          · exact absurd hx hu
          · exact .inr h'

theorem touch_linked {s : State} (h : Linked s) (place : Place) (use : Use) : Linked (touch c s place use) :=
  invalidate_linked _ _ _ fun x l z hx hl hz => .inl (h x l z hx hl hz)

/-- What is known is about what somebody can use. -/
def Valid (s : State) : Prop := ∀ q, q ∈ s.alone ∨ q ∈ s.cases.map (·.1) → ∀ j, q.mentions j = true → Usable s j

theorem invalidate_valid (s : State) (fuel : Nat) (ids : List Nat) (h : Valid s) : Valid (invalidate c s fuel ids) := by
  induction fuel generalizing s ids with
  | zero =>
    cases ids with
    | nil => exact h
    | cons id ids => intro q hq; simp [invalidate] at hq
  | succ fuel ih =>
    cases ids with
    | nil => exact h
    | cons id ids =>
      simp only [invalidate]
      split
      · exact ih _ _ h
      · apply ih
        have key : ∀ ended : State, ended.alone = s.alone → ended.cases = s.cases → (∀ z, z ≠ id → Usable s z → Usable ended z) → Valid (ended.forget id) := by
          intro ended h₁ h₂ hstay q hq j hj
          have hne : q.mentions id = false ∧ (q ∈ s.alone ∨ q ∈ s.cases.map (·.1)) := by
            rcases hq with hq | hq
            · have := List.mem_filter.mp hq; rw [h₁] at this; exact ⟨by simpa using this.2, .inl this.1⟩
            · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
              have := List.mem_filter.mp hf; rw [h₂] at this; exact ⟨by simpa using this.2, .inr (List.mem_map.mpr ⟨f, this.1, rfl⟩)⟩
          refine hstay j ?_ (h q hne.2 j hj)
          rintro rfl; rw [hne.1] at hj; cases hj
        split
        · exact key _ rfl rfl fun z hz hu => ⟨hu.1, by simp [hz, hu.2]⟩
        · exact key _ rfl rfl fun z hz hu => ⟨List.mem_filter.mpr ⟨hu.1, by simpa using hz⟩, hu.2⟩

theorem Valid.fewer {s s' : State} (h : Valid s) (ha : ∀ q ∈ s'.alone, q ∈ s.alone) (hc : ∀ f ∈ s'.cases, f ∈ s.cases) (hu : ∀ x, Usable s x → Usable s' x) :
    Valid s' := by
  intro q hq j hj
  refine hu j (h q ?_ j hj)
  rcases hq with hq | hq
  · exact .inl (ha q hq)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq; exact .inr (List.mem_map.mpr ⟨f, hc f hf, rfl⟩)

/-- Nothing in it is about something that has ended. -/
structure Tidy (s : State) : Prop where
  linked : Linked s
  valid : Valid s

/-- One variable comes from another one, maybe over others. -/
inductive Star (s : State) : Nat → Nat → Prop where
  | refl {x} : Star s x x
  | step {x l y z} : (x, l) ∈ s.loans → l.place.root = some y → Star s y z → Star s x z

theorem Star.trans {s : State} {x y z : Nat} (h₁ : Star s x y) (h₂ : Star s y z) : Star s x z := by
  induction h₁ with
  | refl => exact h₂
  | step h h' _ ih => exact .step h h' (ih h₂)

/-- What somebody can still use comes from the same as before, and all of that can be used. -/
theorem Star.weaken {s s' : State} {x z : Nat} (h : Star s x z) (hw : Weaker₀ s s') (hl : Linked s') (hx : Usable s' x) : Star s' x z ∧ Usable s' z := by
  induction h with
  | refl => exact ⟨.refl, hx⟩
  | step h h' _ ih =>
    have h₁ := hw.loans _ _ hx h
    obtain ⟨h₂, h₃⟩ := ih (hl _ _ _ hx h₁ h')
    exact ⟨.step h₁ h' h₂, h₃⟩

theorem Star.usable {s : State} {x z : Nat} (h : Star s x z) (hl : Linked s) (hx : Usable s x) : Usable s z := by
  induction h with
  | refl => exact hx
  | step h h' _ ih => exact ih (hl _ _ _ hx h h')

/-- Nobody who can still be used relies on what is in a place, if it is used like that. -/
def Quiet (s : State) (place : Place) (use : Use) : Prop := ∀ x l, Usable s x → (x, l) ∈ s.loans → l.conflicts place use = false

/-- Neither does what is known. -/
structure Clear (s : State) (place : Place) (use : Use) : Prop where
  loans : Quiet s place use
  alone : ∀ q ∈ s.alone, place.contains q = false ∧ (use = .write → ∀ id, place.root = some id → q.isIndexedBy id = false)
  cases : use = .write → ∀ f ∈ s.cases, place.contains f.1 = false ∧ ∀ id, place.root = some id → f.1.isIndexedBy id = false

/-- `s'` has nothing that `s` did not have. -/
structure Less (c : Context) (s s' : State) : Prop extends Weaker c s s' where
  fewer : ∀ l ∈ s'.loans, l ∈ s.loans
  tidy : Tidy s → Tidy s'

theorem Less.refl (s : State) : Less c s s := ⟨Weaker.refl s, fun _ h => h, fun h => h⟩

theorem Less.trans {s₁ s₂ s₃ : State} (h₁ : Less c s₁ s₂) (h₂ : Less c s₂ s₃) : Less c s₁ s₃ :=
  ⟨h₁.toWeaker.trans h₂.toWeaker, fun l h => h₁.fewer l (h₂.fewer l h), fun h => h₂.tidy (h₁.tidy h)⟩

theorem less_touch (s : State) (place : Place) (use : Use) : Less c s (touch c s place use) :=
  ⟨(touch_spec s place use).1, invalidate_loans _ _ _, fun h => ⟨touch_linked h.linked place use, invalidate_valid _ _ _ h.valid⟩⟩

theorem less_shared (s : State) (place : Place) : Less c s (s.shared place) := ⟨weaker_shared s place, fun _ h => h,
  fun h => ⟨h.linked, h.valid.fewer (fun _ h => of_filter h) (fun _ h => h) fun _ h => h⟩⟩
theorem less_unindexed (s : State) (place : Place) : Less c s (s.unindexed place) :=
  ⟨.of (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h) (fun _ h => of_filter h) (fun _ h => of_filter h), fun _ h => h,
    fun h => ⟨h.linked, h.valid.fewer (fun _ h => of_filter h) (fun _ h => of_filter h) fun _ h => h⟩⟩

theorem unindexed_not {s : State} {place : Place} {x : Nat} (hx : place.root = some x) {q : Place}
    (hq : q ∈ (s.unindexed place).alone ∨ q ∈ (s.unindexed place).cases.map (·.1)) : q.isIndexedBy x = false := by
  rcases hq with hq | hq
  · simpa [hx] using (List.mem_filter.mp hq).2
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    simpa [hx] using (List.mem_filter.mp hf).2

theorem less_changed (s : State) (place : Place) : Less c s (s.changed place) := ⟨weaker_changed s place, fun _ h => h,
  fun h => ⟨h.linked, h.valid.fewer (fun _ h => of_filter h) (fun _ h => of_filter h) fun _ h => h⟩⟩
theorem less_forget (s : State) (id : Nat) : Less c s (s.forget id) := ⟨weaker_forget s id, fun _ h => h,
  fun h => ⟨h.linked, h.valid.fewer (fun _ h => of_filter h) (fun _ h => of_filter h) fun _ h => h⟩⟩

theorem Clear.weaken {s s' : State} {place : Place} {use : Use} (h : Clear s place use) (hl : Less c s s') : Clear s' place use :=
  ⟨fun x l hx hm => h.loans x l (hl.usable x hx) (hl.fewer _ hm), fun q hq => h.alone q (hl.alone q hq), fun hu f hf => h.cases hu f (hl.cases f hf)⟩

theorem Quiet.weaken {s s' : State} {place : Place} {use : Use} (h : Quiet s place use) (hl : Less c s s') : Quiet s' place use :=
  fun x l hx hm => h x l (hl.usable x hx) (hl.fewer _ hm)

theorem quiet_touch (s : State) (place : Place) (use : Use) : Quiet (touch c s place use) place use :=
  fun x l hx hl => (touch_spec s place use).2 x l (invalidate_loans _ _ _ _ hl) hx

theorem Quiet.toRead {s : State} {place : Place} (h : Quiet s place .write) : Quiet s place .read := by
  intro x l hx hl
  have := h x l hx hl
  obtain ⟨k, q⟩ := l
  cases k <;> simp_all [Loan.conflicts]

theorem valid_ok {s : State} {place : Place} (h : valid s place = true) {x : Nat} (hx : place.mentions x = true) : Usable s x := by
  have hm : x ∈ place.vars := by
    simp only [Place.mentions, Place.isIndexedBy, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hx
    simp only [Place.vars, List.mem_append, Option.mem_toList, List.mem_filterMap]
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr ⟨_, hx, rfl⟩
  have := List.all_eq_true.mp h x hm
  simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at this
  exact ⟨this.1, by simpa using this.2⟩

theorem mentions_root {q : Place} {x : Nat} (h : q.root = some x) : q.mentions x = true := by simp [Place.mentions, h]

theorem use_ok {s s' : State} {place : Place} {u : Use} (h : use c s place u = .ok s') : Less c s s' ∧ Quiet s' place u ∧ ∀ x, place.mentions x = true → Usable s' x := by
  unfold use at h
  obtain ⟨_, h₁, h₂⟩ := ok_bind h
  cases ok_pure h₂
  exact ⟨less_touch s place u, quiet_touch s place u, fun x hx => valid_ok (ok_unless h₁) hx⟩

theorem Less.carries {s s' : State} {place : Place} (h : Less c s s') (hc : s.carries place = false) : s'.carries place = false := by
  cases hc' : s'.carries place with
  | false => rfl
  | true =>
    simp only [State.carries, List.any_eq_true] at hc'
    obtain ⟨l, h₁, h₂⟩ := hc'
    have : s.carries place = true := List.any_eq_true.mpr ⟨l, h.fewer l h₁, h₂⟩
    rw [hc] at this; cases this

theorem look_ok {s s' : State} {place : Place} (h : look c s place = .ok s') : Less c s s' ∧ Clear s' place .read ∧ (∀ x, place.mentions x = true → Usable s' x) ∧
    (s.carries place = true → Quiet s' place .write) := by
  unfold look at h
  obtain ⟨s₁, h₁, h₂⟩ := ok_bind h
  cases ok_pure h₂
  obtain ⟨h₃, h₄, h₅⟩ := use_ok h₁
  have hl := less_shared (c := c) s₁ place
  have hq : Quiet s₁ place .read := by split at h₄; exact h₄.toRead; exact h₄
  exact ⟨h₃.trans hl, ⟨hq.weaken hl, fun q hq => ⟨shared_alone hq, by nofun⟩, by nofun⟩, fun x hx => h₅ x hx, fun hc => by rw [if_pos hc] at h₄; exact h₄.weaken hl⟩

/-- Nobody changes a function that is lent. -/
theorem write_lent {s : State} {place : Place} {ty : Nat} (h : Mir.write c s place = .ok ty) : c.isLent place = false := by
  unfold Mir.write at h
  split at h
  · cases h
  · rename_i id hr
    obtain ⟨hn, _⟩ := ok_if h
    simp only [Context.onlyReads, Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
    simp [Context.isLent, hr, hn.2]

theorem change_ok {s s' : State} {place : Place} (h : change c s place = .ok s') : Less c s s' ∧ Clear s' place .write ∧ ∀ x, place.mentions x = true → Usable s' x := by
  unfold change at h
  obtain ⟨s₁, h₁, h₂⟩ := ok_bind h
  cases ok_pure h₂
  obtain ⟨h₃, h₄, h₅⟩ := use_ok h₁
  have hl := less_changed (c := c) s₁ place
  refine ⟨h₃.trans hl, ⟨h₄.weaken hl, fun q hq => ⟨changed_alone hq, fun _ id hid => (changed_still hq).2 id hid⟩, fun _ f hf => ?_⟩, fun x hx => h₅ x hx⟩
  have := (List.mem_filter.mp hf).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1, fun id hid => by simpa [hid] using this.2⟩

/-- Without a variable from which nothing comes. -/
def State.without (s : State) (id : Nat) : State :=
  { s with live := s.live.filter (· ≠ id), stale := s.stale.filter (· ≠ id), loans := s.loans.filter (·.1 ≠ id) }

theorem gone_without (s : State) (id : Nat) : gone c s id = ((touch c s ⟨some id, []⟩ .write).forget id).without id := rfl

theorem overlaps_all (id : Nat) (p : List Step) : Place.overlaps ⟨some id, p⟩ ⟨some id, []⟩ = true := by
  simp only [Place.overlaps, decide_true, Bool.true_and, bare_nil', decide_eq_true_eq]
  cases bare p <;> simp [relation]
where bare_nil' : bare [] = [] := rfl

theorem conflicts_all {id : Nat} {l : Loan} (hr : l.place.root = some id) : l.conflicts ⟨some id, []⟩ .write = true := by
  obtain ⟨k, r, p⟩ := l
  dsimp only at hr; subst hr
  have := overlaps_all id p
  cases k <;> simp [Loan.conflicts, this]

theorem usable_without {s : State} {id x : Nat} : Usable (s.without id) x ↔ x ≠ id ∧ Usable s x := by
  constructor
  · intro h
    have h₁ : x ≠ id := by simpa using (List.mem_filter.mp h.1).2
    exact ⟨h₁, of_filter h.1, fun hs => h.2 (List.mem_filter.mpr ⟨hs, by simpa using h₁⟩)⟩
  · intro h
    exact ⟨List.mem_filter.mpr ⟨h.2.1, by simpa using h.1⟩, fun hs => h.2.2 (of_filter hs)⟩

end Mir
