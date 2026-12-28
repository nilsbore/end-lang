import Mir.Places

/-!
The invariant: what the checker knows about the variables is true about the memory. Every statement that the checker accepts keeps it, and
never does anything wrong with memory.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- There is a pointer to an object at the end of a path, and all objects on the way, including that one, have a single owner. -/
def Sole (m : Mem) (id : Nat) (p : List Step) : Prop :=
  (∃ a, Holds m id p (.ref a)) ∧ ∀ q r b, p ++ [.inside] = q ++ .inside :: r → Holds m id q (.ref b) → m.count b = 1

/-- A place of a caller that this function was lent, or a part of it. What the callers know to have no other owners is not in there. -/
structure Lent (c : Ctx) (r : Nat) (p : List Step) : Prop where
  outside : c.width ≤ r
  simple : simple p
  apart : ∀ q, c.outer.alone (r - c.width) q → ¬ p <+: q
  /-- Nobody can change it at the same time. -/
  clear : ∀ q, c.outer.hole (r - c.width) q → ¬ p <+: q ∧ ¬ q <+: p

theorem Lent.part {c : Ctx} {r : Nat} {p q : List Step} (h : Lent c r p) (hq : Mir.simple q) : Lent c r (p ++ q) :=
  ⟨h.outside, fun s hs => (List.mem_append.mp hs).elim (h.simple s) (hq s), fun x hx hp => h.apart x hx ((List.prefix_append p q).trans hp),
    fun x hx => ⟨fun hp => (h.clear x hx).1 ((List.prefix_append p q).trans hp), fun hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append p q) with h' | h'
      · exact (h.clear x hx).2 h'
      · exact (h.clear x hx).1 h'⟩⟩

/-- Everything that the callers have is as it was when they called this function. -/
structure Around (c : Ctx) (m : Mem) : Prop where
  loc : ∀ i, m.loc (c.width + i) = c.outer.mem.loc i
  holds : ∀ r p v, c.isRoot (c.width + r) → Holds c.outer.mem r p v → Holds m (c.width + r) p v
  alone : ∀ r p, c.outer.alone r p → c.isRoot (c.width + r) ∧ simple p ∧ Sole m (c.width + r) p
  /-- What is lent has no other owners on the way. -/
  hole : ∀ r p, c.outer.hole r p → c.isRoot (c.width + r) ∧ simple p ∧ (∃ l, c.outer.mem.follow true ⟨.var r, []⟩ p = .ok l) ∧
    ∀ q r', p = q ++ .inside :: r' → c.outer.alone r q

/-- Where the value of a variable that only borrows comes from. That stays as it is for as long as the variable is used. -/
inductive Comes (c : Ctx) (m : Mem) (s : State) (id : Nat) (v : V) : Prop where
  /-- It points at nothing. -/
  | bits : (∀ a, occ a v = 0) → Comes c m s id v
  /-- From something that the caller has lent, and that nobody changes. -/
  | lent (r : Nat) (p : List Step) : c.isRoot r → Lent c r p → Holds m r p v → Comes c m s id v
  /-- From a place that the checker knows. -/
  | place (r : Nat) (path p : List Step) : (id, ⟨.like, ⟨some r, path⟩⟩) ∈ s.loans → r < c.width → (c.var r).kind ≠ .borrowed → Fits anyIndex path p →
      Holds m r p v → (∀ q ∈ s.alone, Place.contains ⟨some r, path⟩ q = false) → Comes c m s id v
  /-- From a `mut` parameter that nothing uses any more. -/
  | left (r : Nat) (p : List Step) : r < c.width → (c.var r).kind = .pointer → r ∉ s.live → (∀ q ∈ s.alone, q.root ≠ some r) → simple p → Holds m r p v →
      Comes c m s id v

/-- Everything that this function or its callers have lent. -/
def Ctx.hole (c : Ctx) (r : Nat) (p : List Step) : Prop := c.own r p ∨ c.width ≤ r ∧ c.outer.hole (r - c.width) p

structure Inv₀ (c : Ctx) (extra : Nat → Nat) (m : Mem) (s : State) : Prop where
  counts : Counts c m extra
  bound : ∀ id, id ∈ s.live → id < c.width
  owned : ∀ id, id ∈ s.live → (c.var id).kind ≠ .borrowed → ∃ v, m.loc id = some v
  /-- The caller gets these back. -/
  pointers : ∀ id, id < c.width → (c.var id).kind = .pointer → ∃ v, m.loc id = some v
  /-- An owner without a value has really given it up. -/
  dead : ∀ id, id < c.width → c.isOwner id = true → id ∉ s.live → m.loc id = none
  bits : ∀ id v, id < c.width → c.counted (c.var id).ty = false → m.loc id = some v → ∀ a, occ a v = 0
  borrowed : ∀ id, Usable s id → (c.var id).kind = .borrowed → ∃ v, m.loc id = some v ∧ Comes c m s id v
  around : Around c m
  alone : ∀ place ∈ s.alone, ∃ id p, place.root = some id ∧ id < c.width ∧ (c.var id).kind ≠ .borrowed ∧ Fits m.now place.path p ∧ Sole m id p
  cases : ∀ fact ∈ s.cases, ∀ id, fact.1.root = some id → Usable s id → CaseOk c m id fact.1.path fact.2

structure Inv (c : Ctx) (extra : Nat → Nat) (m : Mem) (s : State) : Prop extends Inv₀ c extra m s where
  /-- Nothing is missing, except for what was lent. -/
  holes : ∀ l, m.at? l = .ok .lent → ∃ r p, c.hole r p ∧ c.isRoot r ∧ simple p ∧ m.follow true ⟨.var r, []⟩ p = .ok l

/-- While a function runs, it has lent nothing. -/
structure Simple (c : Ctx) : Prop where
  none : ∀ r p, ¬ c.own r p

theorem holder_or (c : Ctx) (id : Nat) : (c.var id).kind ≠ .borrowed ∨ (c.var id).kind = .borrowed := by
  cases (c.var id).kind <;> simp

/-- `Sole` holds in another memory, if it still has the same pointers on the way, and those objects still have one owner. -/
theorem Sole.keep {id : Nat} {p : List Step} (h : Sole m id p)
    (hk : ∀ q r b, p ++ [.inside] = q ++ .inside :: r → Holds m id q (.ref b) → m.count b = 1 →
      Holds m' id q (.ref b) ∧ m'.count b = 1) : Sole m' id p := by
  obtain ⟨⟨a, ha⟩, h₂⟩ := h
  refine ⟨⟨a, (hk p [] a rfl ha (h₂ p [] a rfl ha)).1⟩, ?_⟩
  intro q r b e hb
  -- The path goes through the same pointers in both.
  have : ∃ b', Holds m id q (.ref b') := by
    rcases List.append_eq_append_iff.mp e with ⟨x, h₃, h₄⟩ | ⟨x, h₃, h₄⟩
    · -- `q` is `p` with something more
      have : x = [] := by
        cases x with
        | nil => rfl
        | cons y x => simp at h₄
      subst this
      simp at h₃; subst h₃
      exact ⟨a, ha⟩
    · subst h₃
      cases x with
      | nil => simp at ha; exact ⟨a, ha⟩
      | cons y x =>
        simp at h₄
        obtain ⟨rfl, _⟩ := h₄
        obtain ⟨l, hf, _⟩ := ha
        rw [follow_append] at hf
        cases hl : m.follow false ⟨.var id, []⟩ q with
        | error e' => rw [hl] at hf; cases hf
        | ok l' =>
          rw [hl] at hf
          simp only [Except.bind, Mem.follow, bind] at hf
          cases hv : m.at? l' with
          | error e' => rw [hv] at hf; cases hf
          | ok w =>
            rw [hv] at hf
            cases w with
            | ref b' => exact ⟨b', l', hl, hv⟩
            | num | tag | code | lent | nil | cons => cases hf
  obtain ⟨b', hb'⟩ := this
  obtain ⟨h₃, h₄⟩ := hk q r b' e hb' (h₂ q r b' e hb')
  have := h₃.unique hb
  cases this
  exact h₄

/-- What has no other owners, as far as this function or its callers know. -/
def Known (c : Ctx) (m : Mem) (s : State) (i : Nat) (p : List Step) : Prop :=
  (∃ place ∈ s.alone, place.root = some i ∧ i < c.width ∧ Fits m.now place.path p ∧ Sole m i p) ∨ c.width ≤ i ∧ c.outer.alone (i - c.width) p

theorem Inv.known (h : Inv c extra m s) {i : Nat} {p : List Step} (hk : Known c m s i p) : c.isRoot i ∧ simple p ∧ Sole m i p := by
  rcases hk with ⟨place, hk, h₀, h₁, h₂, h₃⟩ | ⟨hi, hk⟩
  · obtain ⟨i', _, hi, _, h₅, _⟩ := h.alone _ hk
    rw [h₀] at hi; cases hi; exact ⟨Ctx.isRoot_own h₁ h₅, h₂.simple, h₃⟩
  · have := h.around.alone _ _ hk
    rwa [Nat.add_sub_cancel' hi] at this

/-- `Around` only depends on what the callers can see. -/
theorem Around.keep (h : Around c m) (hl : ∀ i, c.width ≤ i → m'.loc i = m.loc i)
    (hh : ∀ r p v, c.width ≤ r → c.isRoot r → Holds m r p v → Holds m' r p v)
    (hc : ∀ i p, c.width ≤ i → c.outer.alone (i - c.width) p → ∀ q r b, p ++ [.inside] = q ++ .inside :: r → Holds m i q (.ref b) →
      m.count b = 1 → m'.count b = 1) : Around c m' where
  loc i := by rw [hl _ (by omega)]; exact h.loc i
  holds r p v hr hp := hh _ p v (by omega) hr (h.holds r p v hr hp)
  alone r p hp := by
    obtain ⟨h₁, h₂, h₃⟩ := h.alone r p hp
    have hw : c.width ≤ c.width + r := by omega
    exact ⟨h₁, h₂, h₃.keep fun q r' b e hb hone => ⟨hh _ q _ hw h₁ hb, hc _ p hw (by rwa [Nat.add_sub_cancel_left]) q r' b e hb hone⟩⟩
  hole := h.hole

theorem Comes.weaken {id : Nat} {v : V} (h : Comes c m s id v) (hw : Weaker c s s') (hu : Usable s' id) : Comes c m s' id v := by
  cases h with
  | bits h => exact .bits h
  | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ h₃
  | place r path p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r path p (hw.loans _ _ hu h₁) h₂ h₃ h₄ h₅ fun q hq => h₆ q (hw.alone q hq)
  | left r p h₁ h₂ h₃ h₄ h₅ h₆ => exact .left r p h₁ h₂ (fun h => h₃ (hw.live r h)) (fun q hq => h₄ q (hw.alone q hq)) h₅ h₆

/-- To know less is always fine. -/
theorem Inv.weaken (h : Inv c extra m s) (hw : Weaker c s s') : Inv c extra m s' where
  counts := h.counts
  bound id hl := h.bound id (hw.live id hl)
  owned id hl := h.owned id (hw.live id hl)
  pointers := h.pointers
  holes := h.holes
  dead id hb ho hl := h.dead id hb ho fun hs => hl (hw.owners id ho hs)
  bits := h.bits
  around := h.around
  borrowed id hu hk := by
    obtain ⟨v, hv, hc⟩ := h.borrowed id (hw.usable id hu) hk
    exact ⟨v, hv, hc.weaken hw hu⟩
  alone p hp := h.alone p (hw.alone p hp)
  cases f hf id hr hu := h.cases f (hw.cases f hf) id hr (hw.usable id hu)

/-! ## Reading -/

/-- What a value at a place points at is there. -/
theorem Holds.there (h : Counts c m extra) {id : Nat} {p : List Step} {v : V} (hr : c.isRoot id) (hv : Holds m id p v) (a : Nat)
    (ha : 0 < occ a v) : ∃ o, m.heap a = some o := by
  obtain ⟨l, hf, hl⟩ := hv
  have := root_of_follow h hr hf hl
  obtain ⟨w, hw, hg⟩ := at_ok hl
  have h₁ := ownersOf_le this hw a
  have h₂ := occ_get hg a
  have h₃ := h.count a
  exact h.there (by omega)

theorem Comes.there {id : Nat} {v : V} (hc : Comes c m s id v) (h : Counts c m extra) (a : Nat) (ha : 0 < occ a v) :
    ∃ o, m.heap a = some o := by
  cases hc with
  | bits h' => rw [h' a] at ha; omega
  | lent r p h₁ _ h₃ => exact h₃.there h h₁ a ha
  | place r _ p _ h₂ h₃ _ h₅ _ => exact h₅.there h (Ctx.isRoot_own h₂ h₃) a ha
  | left r p h₁ h₂ _ _ _ h₆ => exact h₆.there h (Ctx.isRoot_own h₁ (by rw [h₂]; nofun)) a ha

theorem Inv.fine (h : Inv c extra m s) {id : Nat} (hu : Usable s id) :
    ∃ v, m.loc id = some v ∧ ∀ a, 0 < occ a v → ∃ o, m.heap a = some o := by
  rcases holder_or c id with hk | hk
  · obtain ⟨v, hv⟩ := h.owned id hu.1 hk
    refine ⟨v, hv, fun a ha => ?_⟩
    exact (Holds.start hv).there h.counts (Ctx.isRoot_own (h.bound id hu.1) hk) a ha
  · obtain ⟨v, hv, hc⟩ := h.borrowed id hu hk
    exact ⟨v, hv, fun a ha => hc.there h.counts a ha⟩

theorem Holds.fits {id : Nat} {path : List Step} {ty : Nat} {l : Loc} {v : V} (hg : m.go c false ⟨.var id, []⟩ ty path = .ok l) (hv : m.at? l = .ok v) :
    ∃ p, Fits m.now path p ∧ Holds m id p v := by
  obtain ⟨p, h₁, h₂⟩ := go_ok hg
  exact ⟨p, h₁, l, h₂, hv⟩

/-- What starts from bits without pointers has none either. -/
theorem holds_bits {id : Nat} {p : List Step} {v w : V} (hv : m.loc id = some v) (h0 : ∀ a, occ a v = 0) (h : Holds m id p w) :
    ∀ a, occ a w = 0 := by
  obtain ⟨l, hf, hl⟩ := h
  have key : ∀ (p : List Step) (k : List Nat), m.follow false ⟨.var id, k⟩ p = .ok l → l.base = .var id := by
    intro p
    induction p with
    | nil => intro k h; simp [Mem.follow, pure, Except.pure] at h; subst h; rfl
    | cons s p ih =>
      intro k h
      cases s with
      | field n => exact ih _ h
      | inside =>
        simp only [Mem.follow, bind, Except.bind] at h
        cases hu : m.at? ⟨.var id, k⟩ with
        | error e => rw [hu] at h; cases h
        | ok u =>
          rw [hu] at h
          cases u with
          | ref a =>
            obtain ⟨x, hx, hg⟩ := at_ok hu
            simp only [Mem.content, hv, Option.some.injEq] at hx; subst hx
            have := occ_get hg a
            simp [occ, h0 a] at this
          | num | tag | code | lent | nil | cons => cases h
      | value | part | element => cases h
  obtain ⟨x, hx, hg⟩ := at_ok hl
  rw [key p [] hf] at hx
  simp only [Mem.content, hv, Option.some.injEq] at hx; subst hx
  intro a
  have := occ_get hg a
  have := h0 a
  omega

theorem Fits.total : ∀ p : List Step, ∃ q, Fits anyIndex p q
  | [] => ⟨[], .nil⟩
  | step :: p => by
    obtain ⟨q, h⟩ := Fits.total p
    cases step with
    | inside => exact ⟨_, .inside h⟩
    | field n => exact ⟨_, .field h⟩
    | value k n => exact ⟨_, .value h⟩
    | part t => exact ⟨_, .part h⟩
    | element i => exact ⟨_, .array (n := 0) trivial h⟩

theorem fields_prefix {way : List Step} {a b : List Nat} (h : a <+: b) : way ++ fields a <+: way ++ fields b := by
  obtain ⟨x, hx⟩ := prefix_fields h
  exact ⟨x, by rw [List.append_assoc, hx]⟩

/-- Nothing at this place, around it or in it is lent. -/
def Free (c : Ctx) (id : Nat) (path : List Step) : Prop :=
  ∀ r p, c.own r p → (c.var id).kind ≠ .borrowed ∧ (r = id → ∀ q, Fits anyIndex path q → ¬ p <+: q ∧ ¬ q <+: p)

theorem Simple.free (hs : Simple c) (id : Nat) (path : List Step) : Free c id path := fun r p h => absurd h (hs.none r p)

theorem holes_apart (h : Inv c extra m s) {j : Nat} (hj : c.isRoot j) {q : List Step} {l l₀ : Loc} (hf : m.follow false ⟨.var j, []⟩ q = .ok l)
    (hl : m.at? l₀ = .ok .lent) (hb : l₀.base = l.base) :
    ∃ p, c.hole j p ∧ (l₀.path <+: l.path → p <+: q) ∧ (l.path <+: l₀.path → q <+: p) := by
  obtain ⟨r, p, hhole, hr, _, hp⟩ := h.holes l₀ hl
  obtain ⟨rfl, way, e₁, e₂⟩ := same_way h.counts hr hj hp hf hb
  exact ⟨p, hhole, fun hpre => by rw [e₁, e₂]; exact fields_prefix hpre, fun hpre => by rw [e₁, e₂]; exact fields_prefix hpre⟩

/-- Nothing that a variable leads to is lent. `q` is a path that somebody uses, or a start of it. -/
theorem Inv.clear (h : Inv c extra m s) {id : Nat} (hlends : ∀ r p, c.own r p → (c.var id).kind ≠ .borrowed) (hu : Usable s id) {q : List Step} {l l₀ : Loc}
    (hf : m.follow false ⟨.var id, []⟩ q = .ok l) (hl : m.at? l₀ = .ok .lent) (hb : l₀.base = l.base) :
    (l₀.path <+: l.path → ∃ p, c.own id p ∧ p <+: q) ∧ (l.path <+: l₀.path → ∃ p, c.own id p ∧ q <+: p) := by
  have hid := h.bound id hu.1
  rcases holder_or c id with hk | hk
  · obtain ⟨p, hhole, h₁, h₂⟩ := holes_apart h (Ctx.isRoot_own hid hk) hf hl hb
    rcases hhole with hhole | ⟨hw, _⟩
    · exact ⟨fun hp => ⟨p, hhole, h₁ hp⟩, fun hp => ⟨p, hhole, h₂ hp⟩⟩
    · omega
  · have none_ : ∀ r p, ¬ c.own r p := fun r p ho => hlends r p ho hk
    obtain ⟨v, hv, hc⟩ := h.borrowed id hu hk
    -- The variable itself has nothing that is lent.
    have hvar : l₀.base ≠ .var id := by
      intro hvar
      obtain ⟨r, p, hhole, hr, _, hp⟩ := h.holes l₀ hl
      rcases follow_split hp with ⟨h₁, _⟩ | ⟨_, a, _, h₁, _⟩
      · rw [hvar] at h₁; cases h₁
        rcases hhole with hhole | ⟨hw, _⟩
        · exact none_ _ _ hhole
        · omega
      · rw [hvar] at h₁; cases h₁
    -- So the place is also reached from where the value comes from.
    have from_ : ∀ {r p}, c.isRoot r → Holds m r p v → m.follow false ⟨.var r, []⟩ (p ++ q) = .ok l := by
      intro r p _ hp
      rcases follow_split hf with ⟨h₁, _⟩ | ⟨q₁, a, before, h₁, h₂, h₃, h₄, _⟩
      · exact absurd (hb.trans h₁) hvar
      · obtain ⟨l₁, h₅, h₆⟩ := hp.trans hv ⟨before, h₃, h₄⟩
        rw [h₂, show p ++ (q₁ ++ .inside :: fields l.path) = (p ++ q₁) ++ .inside :: fields l.path by simp, follow_append, h₅]
        simp only [Except.bind, Mem.follow, bind, h₆, Bool.false_and, Bool.false_eq_true, if_false]
        have : ∀ (k k' : List Nat) (b : Base), m.follow false ⟨b, k⟩ (fields k') = .ok ⟨b, k ++ k'⟩ := by
          intro k k' b
          induction k' generalizing k with
          | nil => simp [fields, Mem.follow, pure, Except.pure]
          | cons n k' ih => show m.follow false ⟨b, k ++ [n]⟩ (fields k') = _; rw [ih]; simp
        rw [this]; obtain ⟨b, k⟩ := l; simp at h₁ ⊢; exact h₁.symm
    have either : l₀.path <+: l.path ∨ l.path <+: l₀.path → False := by
      intro hor
      cases hc with
      | bits h0 =>
        rcases follow_split hf with ⟨h₁, _⟩ | ⟨q₁, a, before, h₁, h₂, h₃, h₄, _⟩
        · exact hvar (hb.trans h₁)
        · have := holds_bits hv h0 ⟨before, h₃, h₄⟩ a
          simp [occ] at this
      | lent r p e₁ e₂ e₃ =>
        obtain ⟨p', hhole, h₁, h₂⟩ := holes_apart h e₁ (from_ e₁ e₃) hl hb
        rcases hhole with hhole | ⟨_, hhole⟩
        · exact none_ _ _ hhole
        · obtain ⟨n₁, n₂⟩ := e₂.clear p' hhole
          rcases hor with hor | hor
          · rcases List.prefix_or_prefix_of_prefix (h₁ hor) (List.prefix_append p q) with h' | h'
            · exact n₂ h'
            · exact n₁ h'
          · exact n₁ ((List.prefix_append p q).trans (h₂ hor))
      | place r path p e₁ e₂ e₃ e₄ e₅ e₆ =>
        obtain ⟨p', hhole, _⟩ := holes_apart h (Ctx.isRoot_own e₂ e₃) (from_ (Ctx.isRoot_own e₂ e₃) e₅) hl hb
        rcases hhole with hhole | ⟨hw, _⟩
        · exact none_ _ _ hhole
        · omega
      | left r p e₁ e₂ e₃ e₄ e₅ e₆ =>
        have hr := Ctx.isRoot_own e₁ (by rw [e₂]; nofun)
        obtain ⟨p', hhole, _⟩ := holes_apart h hr (from_ hr e₆) hl hb
        rcases hhole with hhole | ⟨hw, _⟩
        · exact none_ _ _ hhole
        · omega
    exact ⟨fun hp => (either (.inl hp)).elim, fun hp => (either (.inr hp)).elim⟩

/-- A step that the checker allows does nothing wrong. -/
theorem step_fine (h : Inv c extra m s) {id : Nat} (hu : Usable s id) {before : List Step} {whole ty : Nat} {known : Option (List Nat)} {step : Step}
    {rest : List Step} (hfree : Free c id (before ++ step :: rest))
    (hw : walk c s id before.reverse = .ok (whole, known)) (hn : next c s whole known step = .ok ty) {loc : Loc}
    (hg : m.go c false ⟨.var id, []⟩ (c.var id).ty before = .ok loc) (hf : Fine m loc.base) :
    ∀ e, m.step c false loc whole step = .error e → e ≠ .memory := by
  have hcases : ∀ f ∈ s.cases, f.1.root = some id → CaseOk c m id f.1.path f.2 := fun f hf' hr => h.cases f hf' id hr hu
  obtain ⟨q₀, hfit, hq₀⟩ := go_ok hg
  -- Nothing on the way is lent.
  have clear : ∀ {q l₁}, m.follow false ⟨.var id, []⟩ q = .ok l₁ → (∃ q', Fits anyIndex (before ++ [step]) q' ∧ q <+: q') →
      ∀ l₀, m.at? l₀ = .ok .lent → l₀.base = l₁.base → ¬ l₀.path <+: l₁.path := by
    rintro q l₁ hq ⟨q', hq', hpre⟩ l₀ hl hb hp
    obtain ⟨p, hown, h₁⟩ := (h.clear (fun r p ho => (hfree r p ho).1) hu hq hl hb).1 hp
    obtain ⟨r, hr⟩ := Fits.total rest
    have := ((hfree _ _ hown).2 rfl (q' ++ r) (by simpa using hq'.append hr)).1
    exact this ((h₁.trans hpre).trans (List.prefix_append _ _))
  obtain ⟨q₁, hq₁⟩ := Fits.total [step]
  have start : ∀ l₀, m.at? l₀ = .ok .lent → l₀.base = loc.base → ¬ l₀.path <+: loc.path :=
    clear hq₀ ⟨q₀ ++ q₁, hfit.any.append hq₁, List.prefix_append _ _⟩
  have look : ∀ {l₁ : Loc} {e}, Fine m l₁.base → (∀ l₀, m.at? l₀ = .ok .lent → l₀.base = l₁.base → ¬ l₀.path <+: l₁.path) → m.at? l₁ = .error e → e ≠ .memory := by
    rintro l₁ e hf' hc h' rfl
    obtain ⟨before', n, after, h₁, h₂⟩ := at_fine hf' h'
    exact absurd (show before' <+: l₁.path from ⟨n :: after, h₁.symm⟩) (hc _ h₂ rfl)
  have lent : m.at? loc ≠ .ok .lent := fun h' => start loc h' rfl (List.prefix_refl _)
  have deref : ∀ {e}, m.deref false loc = .error e → e ≠ .memory := by
    intro e h'
    simp only [Mem.deref, bind, Except.bind] at h'
    cases hv : m.at? loc with
    | error e' => rw [hv] at h'; cases h'; exact look hf start hv
    | ok v => rw [hv] at h'; cases v with
      | lent => exact absurd hv lent
      | ref a => simp at h'; cases h'
      | num | tag | code | nil | cons => cases h'; nofun
  have tag : ∀ {e}, m.tag c whole loc = .error e → e ≠ .memory := by
    intro e h'
    simp only [Mem.tag, bind, Except.bind] at h'
    cases hv : m.at? loc with
    | error e' => rw [hv] at h'; cases h'; exact look hf start hv
    | ok v =>
      rw [hv] at h'
      dsimp only at h'
      split at h'
      · exact absurd hv lent
      · split at h'
        · split at h' <;> cases h'; nofun
        · cases h'; nofun
  -- The case that the value has is one that the checker knows.
  have found : ∀ {k}, m.tag c whole loc = .ok k → ∀ ks, known = some ks → k ∈ ks := by
    rintro k hk ks rfl
    obtain ⟨t, h₁, h₂⟩ := tag_is hg hk
    exact known_sound hcases hw hg h₁ h₂
  intro e he
  cases step with
  | inside => exact deref he
  | field n => cases he
  | value k n =>
    simp only [Mem.step, bind, Except.bind] at he
    cases hk : m.tag c whole loc with
    | error e' => rw [hk] at he; cases he; exact tag hk
    | ok k' =>
      rw [hk] at he
      dsimp only at he
      split at he
      · cases he
      · rename_i hne
        exfalso; apply hne
        obtain ⟨t, _, h₂⟩ := tag_is hg hk
        obtain ⟨_, cases₀, case₀, h₃, h₄, _⟩ := caseOf_spec h₂
        unfold next at hn
        rw [h₃] at hn
        dsimp only at hn
        split at hn
        · rename_i field hfield
          cases known with
          | none =>
            obtain ⟨h₅, _⟩ := ok_then hn
            have h₅ : cases₀.length = 1 := by simpa using h₅
            have a₁ : k' < cases₀.length := by
              by_cases hlt : k' < cases₀.length
              · exact hlt
              · rw [List.getElem?_eq_none (by omega)] at h₄; cases h₄
            have a₂ : k < cases₀.length := by
              by_cases hlt : k < cases₀.length
              · exact hlt
              · rw [List.getElem?_eq_none (by omega)] at hfield; cases hfield
            omega
          | some ks =>
            obtain ⟨h₅, _⟩ := ok_then hn
            have := List.all_eq_true.mp h₅ k' (found hk ks rfl)
            simpa using this
        · cases hn
  | part ty₂ =>
    simp only [Mem.step, bind, Except.bind] at he
    cases hk : m.tag c whole loc with
    | error e' => rw [hk] at he; cases he; exact tag hk
    | ok k =>
      rw [hk] at he
      obtain ⟨t, h₁, h₂⟩ := tag_ok hk
      have h₁ : ∃ v, m.at? loc = .ok v ∧ v.field 0 = some (.tag t) := by
        cases hv : m.at? loc with
        | error e' => simp only [Mem.tag, bind, Except.bind, hv] at hk; cases hk
        | ok v =>
          obtain ⟨w, hw, hg⟩ := at_ok hv
          obtain ⟨w', hw', hg'⟩ := at_ok h₁
          have : w = w' := by have : m.content loc.base = some w' := hw'; rw [hw] at this; cases this; rfl
          subst this
          refine ⟨v, rfl, ?_⟩
          have : (w.get loc.path).bind (·.get [0]) = some (.tag t) := by rw [← get_append]; exact hg'
          rw [hg] at this
          cases hfield : v.field 0 with
          | none => simp [V.get, hfield] at this
          | some x => simpa [V.get, hfield] using this
      obtain ⟨v, hv, hfield⟩ := h₁
      rw [hv] at he
      simp only [hfield] at he
      split at he
      · cases he
      · rename_i hne
        exfalso; apply hne
        obtain ⟨_, cases₀, case₀, h₃, h₄, h₅⟩ := caseOf_spec h₂
        unfold next at hn
        rw [h₃] at hn
        dsimp only at hn
        split at hn
        · rename_i tag₂ parts hparts
          obtain ⟨h₆, _⟩ := ok_then hn
          have hlt : k < cases₀.length := by
            by_cases hlt : k < cases₀.length
            · exact hlt
            · rw [List.getElem?_eq_none (by omega)] at h₄; cases h₄
          have hin : k ∈ known.getD (List.range cases₀.length) := by
            cases known with
            | none => simpa using hlt
            | some ks => exact found hk ks rfl
          have h₇ := List.all_eq_true.mp h₆ k hin
          simp only [h₄, Option.any_some, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₇
          obtain ⟨part, hp, h₇, _⟩ := h₇
          unfold caseOf
          rw [hparts]
          simp only [List.findIdx?_isSome, List.any_eq_true, decide_eq_true_eq]
          exact ⟨part, hp, by rw [h₇, h₅]⟩
        · cases hn
  | element i =>
    simp only [Mem.step, bind, Except.bind] at he
    have hposition : isPosition c s i = true := by
      unfold next at hn
      split at hn <;> simp_all only [Step.element.injEq, reduceCtorEq]
      all_goals first | (obtain ⟨_, h', _⟩ := ok_bind hn; exact ok_unless h') | cases hn
    cases hi : m.index i with
    | error e' =>
      rw [hi] at he; cases he
      cases i with
      | const n => simp only [Mem.index] at hi; split at hi <;> cases hi; nofun
      | var x =>
        simp only [isPosition, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', decide_eq_true_eq] at hposition
        have hux : Usable s x := ⟨hposition.1.1.1, by simpa using hposition.1.1.2⟩
        have : ∃ v, m.loc x = some v := by
          cases hk : (c.var x).kind with
          | owned => exact h.owned x hux.1 (by rw [hk]; nofun)
          | borrowed => obtain ⟨v, hv, _⟩ := h.borrowed x hux hk; exact ⟨v, hv⟩
          | pointer => exact absurd hk hposition.2
        obtain ⟨v, hv⟩ := this
        simp only [Mem.index, hv] at hi
        cases v with
        | num n => dsimp only at hi; split at hi <;> cases hi; nofun
        | tag | code | lent | ref | nil | cons => cases hi; nofun
    | ok n =>
      rw [hi] at he
      dsimp only at he
      have element : ∀ {loc' : Loc} {e}, Fine m loc'.base → (∀ l₀, m.at? l₀ = .ok .lent → l₀.base = loc'.base → ¬ l₀.path <+: loc'.path) →
          m.element loc' n = .error e → e ≠ .memory := by
        intro loc' e hf' hc h'
        simp only [Mem.element, bind, Except.bind] at h'
        cases hv : m.at? loc' with
        | error e' => rw [hv] at h'; cases h'; exact look hf' hc hv
        | ok v =>
          rw [hv] at h'
          dsimp only at h'
          split at h'
          · exact absurd (List.prefix_refl _) (hc loc' hv rfl)
          · split at h' <;> cases h'; nofun
      split at he
      · cases hd : m.deref false loc with
        | error e' => rw [hd] at he; cases he; exact deref hd
        | ok loc' =>
          rw [hd] at he
          have hd := deref_ok hd
          refine element (follow_fine h.counts hf _ _ hd) (clear (q := q₀ ++ [.inside]) (by rw [follow_append, hq₀]; exact hd) ?_) he
          exact ⟨q₀ ++ [.inside, .field n], hfit.any.append (.vec trivial .nil), ⟨[.field n], by simp⟩⟩
      · exact element hf start he

/-- Following a place that the checker lets somebody read does nothing wrong. -/
theorem go_sound (h : Inv c extra m s) {id : Nat} (hu : Usable s id) (hf : Fine m (.var id)) {path : List Step} (hfree : Free c id path) {ty : Nat}
    {known : Option (List Nat)} (hw : walk c s id path.reverse = .ok (ty, known)) :
    (∀ e, m.go c false ⟨.var id, []⟩ (c.var id).ty path = .error e → e ≠ .memory) ∧
      ∀ l, m.go c false ⟨.var id, []⟩ (c.var id).ty path = .ok l → Fine m l.base := by
  have key : ∀ (path rest : List Step) ty known, Free c id (path.reverse ++ rest) → walk c s id path = .ok (ty, known) →
      (∀ e, m.go c false ⟨.var id, []⟩ (c.var id).ty path.reverse = .error e → e ≠ .memory) ∧
        ∀ l, m.go c false ⟨.var id, []⟩ (c.var id).ty path.reverse = .ok l → Fine m l.base := by
    intro path
    induction path with
    | nil => intro rest ty known _ _; exact ⟨fun e h' => (by cases h'), fun l h' => by cases h'; exact hf⟩
    | cons step path ih =>
      intro rest ty known hfree hw
      simp only [walk] at hw
      obtain ⟨⟨whole, before⟩, h₁, h₂⟩ := ok_bind hw
      obtain ⟨ty', h₃, _⟩ := ok_bind h₂
      have hfree : Free c id (path.reverse ++ step :: rest) := by simpa using hfree
      obtain ⟨he, hok⟩ := ih (step :: rest) whole before hfree h₁
      have hlast := go_last (m := m) false ⟨.var id, []⟩ (walk_type (by rw [List.reverse_reverse]; exact h₁)) step (next_type h₃)
      rw [List.reverse_cons, hlast]
      cases hg : m.go c false ⟨.var id, []⟩ (c.var id).ty path.reverse with
      | error e => exact ⟨fun e' h' => (by cases h'; exact he e hg), fun l h' => by cases h'⟩
      | ok loc =>
        simp only [Except.bind]
        refine ⟨step_fine h hu hfree (by rw [List.reverse_reverse]; exact h₁) h₃ hg (hok loc hg), fun l hl => ?_⟩
        obtain ⟨q, _, hq, _⟩ := step_ok hl
        exact follow_fine h.counts (hok loc hg) q l hq
  simpa using key path.reverse [] ty known (by simpa using hfree) hw

/-- What somebody finds at a place that nobody has lent is all there. -/
theorem use_sound (h : Inv c extra m s) {id : Nat} (hu : Usable s id) {path q : List Step} (hfree : Free c id path) (hfit : Fits anyIndex path q)
    {l : Loc} (hf : m.follow false ⟨.var id, []⟩ q = .ok l) (hfine : Fine m l.base) :
    (∀ e, m.use l = .error e → e ≠ .memory) ∧ ∀ v, m.use l = .ok v → m.at? l = .ok v ∧ v.whole = true := by
  have clear := fun l₀ hl hb => h.clear (l₀ := l₀) (fun r p ho => (hfree r p ho).1) hu hf hl hb
  simp only [Mem.use, bind, Except.bind]
  cases hv : m.at? l with
  | error e =>
    refine ⟨fun e' h' => ?_, fun _ h' => by cases h'⟩
    cases h'; rintro rfl
    obtain ⟨before, n, after, h₁, h₂⟩ := at_fine hfine hv
    obtain ⟨p, hown, hp⟩ := (clear _ h₂ rfl).1 ⟨n :: after, h₁.symm⟩
    exact absurd hp ((hfree _ _ hown).2 rfl q hfit).1
  | ok v =>
    dsimp only
    by_cases hw : v.whole = true
    · simp only [hw, if_true]
      exact ⟨fun _ h' => (by cases h'), fun w h' => by cases h'; exact ⟨rfl, hw⟩⟩
    · exfalso
      obtain ⟨k, hk⟩ := whole_spec (by simpa using hw)
      obtain ⟨w, hw', hg⟩ := at_ok hv
      have : m.at? ⟨l.base, l.path ++ k⟩ = .ok .lent := at_of hw' (by simp [get_append, hg, hk])
      obtain ⟨p, hown, hp⟩ := (clear _ this rfl).2 (List.prefix_append _ _)
      exact ((hfree _ _ hown).2 rfl q hfit).2 hp

theorem locate_ok {alone : Bool} {place : Place} {id : Nat} (hroot : place.root = some id) :
    m.locate c alone place = m.go c alone ⟨.var id, []⟩ (c.var id).ty place.path := by simp [Mem.locate, hroot]

/-- Reading a place that the checker lets somebody read. -/
theorem read_sound (h : Inv c extra m s) (hs : Simple c) {place : Place} {ty : Nat} (hr : Mir.read c s place = .ok ty) :
    ∃ id, place.root = some id ∧ Usable s id ∧ (∀ e, m.read c place = .error e → e ≠ .memory) ∧
      ∀ v, m.read c place = .ok v → (∃ p, Fits m.now place.path p ∧ Holds m id p v) ∧ (∀ a, 0 < occ a v → ∃ o, m.heap a = some o) ∧ v.whole = true := by
  obtain ⟨id, known, hroot, hu, hw⟩ := read_ok hr
  obtain ⟨w, hw₁, ho⟩ := h.fine hu
  obtain ⟨h₁, h₂⟩ := go_sound h hu ⟨w, hw₁, ho⟩ (hs.free id place.path) hw
  simp only [Mem.read, locate_ok hroot, bind, Except.bind]
  cases hl : m.go c false ⟨.var id, []⟩ (c.var id).ty place.path with
  | error e' => exact ⟨id, hroot, hu, fun e he => (by cases he; exact h₁ _ hl), fun v hv => by cases hv⟩
  | ok l =>
    obtain ⟨p, hfit, hp⟩ := go_ok hl
    obtain ⟨h₃, h₄⟩ := use_sound h hu (hs.free id place.path) hfit.any hp (h₂ l hl)
    refine ⟨id, hroot, hu, h₃, fun v hv => ?_⟩
    obtain ⟨hv, hwhole⟩ := h₄ v hv
    refine ⟨⟨p, hfit, l, hp, hv⟩, fun a ha => ?_, hwhole⟩
    obtain ⟨x, hx, hox⟩ := h₂ l hl
    obtain ⟨y, hy, hg⟩ := at_ok hv
    rw [hx] at hy; cases hy
    exact hox a (Nat.lt_of_lt_of_le ha (occ_get hg a))

theorem type_of_read {place : Place} {ty : Nat} (hr : Mir.read c s place = .ok ty) : placeType c place = some ty := by
  obtain ⟨id, known, hroot, _, hw⟩ := read_ok hr
  simp [placeType, hroot, walk_type hw]

/-! ## Places that are alone -/

theorem prefix_of_split {p q r : List Step} (e : p ++ [.inside] = q ++ .inside :: r) : q <+: p := by
  rcases List.append_eq_append_iff.mp e with ⟨x, h₃, h₄⟩ | ⟨x, h₃, h₄⟩
  · cases x with
    | nil => simp at h₃; subst h₃; exact List.prefix_refl _
    | cons y x => simp at h₄
  · exact ⟨x, h₃.symm⟩

/-- If all objects on the way have a single owner, it makes no difference whether somebody looks at that. -/
theorem follow_same {id : Nat} {p : List Step} (ha : ∀ q r b, p = q ++ .inside :: r → Holds m id q (.ref b) → m.count b = 1) :
    m.follow true ⟨.var id, []⟩ p = m.follow false ⟨.var id, []⟩ p := by
  have key : ∀ (p₂ p₁ : List Step) (l₁ : Loc), p = p₁ ++ p₂ → m.follow false ⟨.var id, []⟩ p₁ = .ok l₁ →
      m.follow true l₁ p₂ = m.follow false l₁ p₂ := by
    intro p₂
    induction p₂ with
    | nil => intro _ _ _ _; rfl
    | cons s p₂ ih =>
      intro p₁ l₁ e h₁
      cases s with
      | field n =>
        simp only [Mem.follow]
        exact ih (p₁ ++ [.field n]) _ (by simp [e]) (by rw [follow_append, h₁]; rfl)
      | inside =>
        simp only [Mem.follow, bind, Except.bind]
        cases hv : m.at? l₁ with
        | error e' => rfl
        | ok w =>
          cases w with
          | ref b =>
            have hc := ha p₁ p₂ b e ⟨l₁, h₁, hv⟩
            simp only [Bool.false_and, hc, Bool.true_and, ne_eq, not_true_eq_false, decide_false]
            exact ih (p₁ ++ [.inside]) ⟨.obj b, []⟩ (by simp [e])
              (by rw [follow_append, h₁]; simp [Except.bind, Mem.follow, bind, hv, pure, Except.pure])
          | num | tag | code | lent | nil | cons => rfl
      | value | part | element => rfl
  exact key p [] _ rfl rfl

theorem follow_sole {id : Nat} {p : List Step} {l : Loc} (hf : m.follow false ⟨.var id, []⟩ p = .ok l)
    (ha : ∀ q r b, p = q ++ .inside :: r → Holds m id q (.ref b) → m.count b = 1) : m.follow true ⟨.var id, []⟩ p = .ok l := by
  rw [follow_same ha, hf]

theorem Sole.follow {id : Nat} {p : List Step} (h : Sole m id p) : ∃ l a, m.follow true ⟨.var id, []⟩ p = .ok l ∧ m.at? l = .ok (.ref a) := by
  obtain ⟨⟨a, l, hf, hv⟩, h₂⟩ := h
  exact ⟨l, a, follow_sole hf fun q r b e => h₂ q (r ++ [.inside]) b (by simp [e]), hv⟩

/-- What is before a pointer on the way to `p` is alone as well. -/
theorem Sole.before {id : Nat} {p q r : List Step} (h : Sole m id p) (e : p ++ [.inside] = q ++ .inside :: r) {b : Nat}
    (hb : Holds m id q (.ref b)) : Sole m id q := by
  refine ⟨⟨b, hb⟩, fun q' r' b' e' hb' => ?_⟩
  refine h.2 q' (r' ++ r) b' ?_ hb'
  have : p ++ [Step.inside] = (q ++ [.inside]) ++ r := by simp [e]
  rw [this, e']; simp

/-- Only what `p` is a part of has a pointer to something that is alone on the way to `p`. -/
theorem sole_apart (h : Counts c m extra) {i j : Nat} (hi : c.isRoot i) (hj : c.isRoot j) {p q : List Step} (hs : Sole m i p)
    {b : Nat} {q₁ r : List Step} (e : p ++ [.inside] = q₁ ++ .inside :: r) (hb : Holds m i q₁ (.ref b))
    {v : V} (hq : Holds m j q v) (ho : 0 < occ b v) : i = j ∧ q <+: q₁ := by
  have hc := hs.2 q₁ r b e hb
  obtain ⟨l₁, a, hf₁, hv₁⟩ := (hs.before e hb).follow
  have hab : a = b := by
    have := (show Holds m i q₁ (.ref a) from ⟨l₁, follow_weaken hf₁, hv₁⟩).unique hb
    cases this; rfl
  subst hab
  obtain ⟨l₂, hf₂, hv₂⟩ := hq
  have r₁ := root_of_follow h hi hf₁ hv₁
  have r₂ := root_of_follow h hj hf₂ hv₂
  obtain ⟨w₁, hw₁, hg₁⟩ := at_ok hv₁
  obtain ⟨w₂, hw₂, hg₂⟩ := at_ok hv₂
  have hcount := h.count a
  by_cases hbase : l₁.base = l₂.base
  · have : w₁ = w₂ := by rw [hbase, hw₂] at hw₁; exact (Option.some.inj hw₁).symm
    subst this
    have hle := ownersOf_le r₁ hw₁ a
    have hpre := only_way hg₁ hg₂ ho (by omega)
    obtain ⟨hij, way, e₁, e₂⟩ := same_way h hi hj hf₁ hf₂ hbase
    refine ⟨hij, ?_⟩
    obtain ⟨x, hx⟩ := prefix_fields hpre
    exact ⟨x, by rw [e₁, e₂, ← hx]; simp⟩
  · have := ownersOf_two r₁ r₂ hw₁ hw₂ hbase a
    have h₁ : 1 ≤ occ a w₁ := by have := occ_get hg₁ a; simpa [occ] using this
    have h₂ : 1 ≤ occ a w₂ := Nat.lt_of_lt_of_le ho (occ_get hg₂ a)
    omega

/-! ## Operands -/

/-- Whoever can read a value has no pointer to anything that is known to be alone, unless that is a part of the place. -/
theorem read_apart (h : Inv c extra m s) {place : Place} {id : Nat} (hroot : place.root = some id) (hu : Usable s id)
    {p : List Step} (hp : Fits m.now place.path p) {v : V} (hv : Holds m id p v) {i : Nat} {q : List Step} (hq : Known c m (s.shared place) i q)
    {q₁ r : List Step} {b : Nat} (e : q ++ [.inside] = q₁ ++ .inside :: r) (hb : Holds m i q₁ (.ref b)) : occ b v = 0 := by
  obtain ⟨hri, _, hsole⟩ := (h.weaken (weaker_shared s place)).known hq
  by_cases ho : 0 < occ b v
  · exfalso
    rcases holder_or c id with hk | hk
    · obtain ⟨hij, hpre⟩ := sole_apart h.counts hri (Ctx.isRoot_own (h.bound id hu.1) hk) hsole e hb hv ho
      rcases hq with ⟨known, hin, hr, _, hfit, _⟩ | ⟨hi, _⟩
      · have := contains_of_prefix (p := place) (q := known) (by rw [hroot, hr, hij]) hp hfit (hpre.trans (prefix_of_split e))
        rw [shared_alone hin] at this; cases this
      · have := h.bound id hu.1; omega
    · obtain ⟨w, hw, hc⟩ := h.borrowed id hu hk
      cases hc with
      | bits h0 => rw [holds_bits hw h0 hv b] at ho; omega
      | lent x p' h₁ h₂ h₃ =>
        obtain ⟨hij, hpre⟩ := sole_apart h.counts hri h₁ hsole e hb (h₃.trans hw hv) ho
        subst hij
        rcases hq with ⟨_, _, _, hlt, _⟩ | ⟨_, hq⟩
        · have := h₂.outside; omega
        · exact h₂.apart q hq (((List.prefix_append p' p).trans hpre).trans (prefix_of_split e))
      | place x path p' h₁ h₂ h₃ h₄ h₅ h₆ =>
        obtain ⟨hij, hpre⟩ := sole_apart h.counts hri (Ctx.isRoot_own h₂ h₃) hsole e hb (h₅.trans hw hv) ho
        subst hij
        rcases hq with ⟨known, hin, hr, _, hfit, _⟩ | ⟨hq, _⟩
        · have := contains_of_prefix (p := ⟨some i, path⟩) (q := known) hr.symm h₄ hfit
            (((List.prefix_append p' p).trans hpre).trans (prefix_of_split e))
          rw [h₆ known (of_filter hin)] at this; cases this
        · omega
      | left x p' h₁ h₂ h₃ h₄ h₅ h₆ =>
        obtain ⟨hij, _⟩ := sole_apart h.counts hri (Ctx.isRoot_own h₁ (by rw [h₂]; nofun)) hsole e hb (h₆.trans hw hv) ho
        subst hij
        rcases hq with ⟨known, hin, hr, _⟩ | ⟨hq, _⟩
        · exact h₄ known (of_filter hin) hr
        · omega
  · omega

/-! ## What is known about cases -/

/-- Where the value of a borrowed variable is. -/
def Reached (c : Ctx) (s : State) (i r : Nat) (p : List Step) : Prop :=
  c.isRoot r ∧ (c.width ≤ r ∨ (r < c.width ∧ ∃ path, (i, ⟨.like, ⟨some r, path⟩⟩) ∈ s.loans ∧ Fits anyIndex path p) ∨
    (r < c.width ∧ (c.var r).kind = .pointer ∧ r ∉ s.live))

/-- The place of a value that a fact is about. -/
def From (c : Ctx) (s : State) (i r : Nat) (p : List Step) : Prop :=
  r = i ∧ p = [] ∧ i < c.width ∧ (c.var i).kind ≠ .borrowed ∨ (c.var i).kind = .borrowed ∧ Reached c s i r p

theorem From.root {i r : Nat} {p : List Step} (h : From c s i r p) : c.isRoot r := by
  rcases h with ⟨rfl, _, h, hk⟩ | ⟨_, h, _⟩
  · exact Ctx.isRoot_own h hk
  · exact h

theorem Fits.still {p q : List Step} (h : Fits m.now p q) (hi : ∀ j, .element (.var j) ∈ p → (∃ n, m.loc j = some (.num n)) → m'.loc j = m.loc j) :
    Fits m'.now p q := by
  refine h.mono fun i n hin hn => ?_
  unfold Mem.now at hn ⊢
  cases i with
  | const => exact hn
  | var j =>
    have : ∃ n, m.loc j = some (.num n) := by
      simp only [Mem.index] at hn
      split at hn
      · exact ⟨_, by assumption⟩
      · cases hn
      · cases hn
    simp only [Mem.index] at hn ⊢; rw [hi j hin this]; exact hn

theorem indexed_iff {place : Place} {j : Nat} : place.isIndexedBy j = true ↔ .element (.var j) ∈ place.path := by simp [Place.isIndexedBy]

/-- What is in a value without pointers only depends on the value. -/
theorem bits_same {i : Nat} {p : List Step} {v w : V} (hv : m.loc i = some v) (hv' : m'.loc i = some v) (h0 : ∀ a, occ a v = 0) (h : Holds m i p w) :
    Holds m' i p w := by
  obtain ⟨l, hf, hl⟩ := h
  have same : ∀ k, m'.at? ⟨.var i, k⟩ = m.at? ⟨.var i, k⟩ := by intro k; simp [Mem.at?, Mem.content, hv, hv']
  have key : ∀ (p : List Step) (k : List Nat), m.follow false ⟨.var i, k⟩ p = .ok l → m'.follow false ⟨.var i, k⟩ p = .ok l ∧ l.base = .var i := by
    intro p
    induction p with
    | nil => intro k h; refine ⟨h, ?_⟩; simp [Mem.follow, pure, Except.pure] at h; subst h; rfl
    | cons s p ih =>
      intro k h
      cases s with
      | field n => exact ih _ h
      | inside =>
        obtain ⟨a, ha, _⟩ := follow_inside h
        obtain ⟨x, hx, hg⟩ := at_ok ha
        simp only [Mem.content, hv, Option.some.injEq] at hx; subst hx
        have := occ_get hg a
        simp [occ, h0 a] at this
      | value | part | element => cases h
  obtain ⟨h₁, h₂⟩ := key p [] hf
  obtain ⟨base, k⟩ := l
  dsimp only at h₂; subst h₂
  exact ⟨_, h₁, by rw [same]; exact hl⟩

/-- A variable has the same value as a place. So whatever is further on is also there. -/
theorem Holds.untrans {i j : Nat} {p q : List Step} {v w : V} (h₁ : Holds m i p v) (h₂ : m.loc j = some v) (h₃ : Holds m i (p ++ q) w) : Holds m j q w := by
  obtain ⟨l, hf, hv⟩ := h₁
  obtain ⟨l', hf', hw⟩ := h₃
  rw [follow_append, hf] at hf'
  obtain ⟨x, hx, hg⟩ := at_ok hv
  have same : ∀ (k : List Nat) (u : V), m.at? ⟨l.base, l.path ++ k⟩ = .ok u → m.at? ⟨.var j, k⟩ = .ok u := by
    intro k u hu
    obtain ⟨y, hy, hgy⟩ := at_ok hu
    dsimp only at hy hgy
    rw [hx] at hy; cases hy
    exact at_of (w := v) (by simp [Mem.content, h₂]) (by simpa [get_append, hg] using hgy)
  have key : ∀ (q : List Step) (k : List Nat), m.follow false ⟨l.base, l.path ++ k⟩ q = .ok l' → ∃ l'', m.follow false ⟨.var j, k⟩ q = .ok l'' ∧ m.at? l'' = .ok w := by
    intro q
    induction q with
    | nil => intro k h; simp [Mem.follow, pure, Except.pure] at h; subst h; exact ⟨_, rfl, same k w hw⟩
    | cons s q ih =>
      intro k h
      cases s with
      | field n => simp only [Mem.follow] at h ⊢; exact ih (k ++ [n]) (by simpa using h)
      | inside =>
        obtain ⟨a, ha, h⟩ := follow_inside h
        exact ⟨l', by simp only [Mem.follow, bind, Except.bind]; rw [same k _ ha]; simpa using h, hw⟩
      | value | part | element => cases h
  exact key q [] (by simpa using hf')

theorem Comes.from {i : Nat} {v : V} (hk : (c.var i).kind = .borrowed) (hc : Comes c m s i v) :
    (∀ a, occ a v = 0) ∨ ∃ r p, From c s i r p ∧ Holds m r p v := by
  cases hc with
  | bits h => exact .inl h
  | lent r p h₁ h₂ h₃ => exact .inr ⟨r, p, .inr ⟨hk, h₁, .inl h₂.outside⟩, h₃⟩
  | place r path p h₁ h₂ h₃ h₄ h₅ h₆ => exact .inr ⟨r, p, .inr ⟨hk, Ctx.isRoot_own h₂ h₃, .inr (.inl ⟨h₂, path, h₁, h₄⟩)⟩, h₅⟩
  | left r p h₁ h₂ h₃ h₄ h₅ h₆ => exact .inr ⟨r, p, .inr ⟨hk, Ctx.isRoot_own h₁ (by rw [h₂]; nofun), .inr (.inr ⟨h₁, h₂, h₃⟩)⟩, h₆⟩

/-- What a variable has is still there, if the place that it comes from has not changed. -/
theorem Inv.view (h : Inv c extra m s) {i : Nat} (hu : Usable s i) (hl : (c.var i).kind = .borrowed → m'.loc i = m.loc i)
    {q : List Step} {w : V} (hh : ∀ r p, From c s i r p → (∃ v, m.loc i = some v ∧ Holds m r p v) → (∃ v, m.loc i = some v ∧ Holds m' r p v) ∧
      (Holds m r (p ++ q) w → Holds m' r (p ++ q) w)) (hv : Holds m i q w) : Holds m' i q w := by
  rcases holder_or c i with hk | hk
  · obtain ⟨v, hv'⟩ := h.owned i hu.1 hk
    exact (hh i [] (.inl ⟨rfl, rfl, h.bound i hu.1, hk⟩) ⟨v, hv', Holds.start hv'⟩).2 hv
  · obtain ⟨v, hv', hc⟩ := h.borrowed i hu hk
    rcases hc.from hk with h0 | ⟨r, p, hf, hp⟩
    · exact bits_same hv' (by rw [hl hk]; exact hv') h0 hv
    · obtain ⟨⟨v', h₁, h₂⟩, h₃⟩ := hh r p hf ⟨v, hv', hp⟩
      rw [hv'] at h₁; cases h₁
      exact h₂.untrans (by rw [hl hk]; exact hv') (h₃ (hp.trans hv' hv))

/-- Facts about cases stay true, if the numbers of the cases are still there. -/
theorem CaseOk.keep {i : Nat} {path : List Step} {possible : List Nat} (h : CaseOk c m i path possible)
    (hi : ∀ j, .element (.var j) ∈ path → (∃ n, m.loc j = some (.num n)) → m'.loc j = m.loc j)
    (hh : ∀ before q t, before <+: path → Fits m.now before q → Holds m i (q ++ [.field 0]) (.tag t) → Holds m' i (q ++ [.field 0]) (.tag t)) :
    CaseOk c m' i path possible := by
  have tag : ∀ {before t}, before <+: path → TagIs m i before t → TagIs m' i before t := by
    rintro before t hb ⟨q, h₁, h₂⟩
    exact ⟨q, h₁.still fun j hj hn => hi j (hb.subset hj) hn, hh before q t hb h₁ h₂⟩
  have seen : ∀ {before}, before <+: path → Seen c m i before → Seen c m' i before := by
    intro before hb h p ty₂ r e
    obtain ⟨ty, t, k, h₁, h₂, h₃⟩ := h p ty₂ r e
    exact ⟨ty, t, k, h₁, tag (List.IsPrefix.trans ⟨_, e.symm⟩ hb) h₂, h₃⟩
  cases h with
  | here h₁ h₂ h₃ h₄ h₅ => exact .here h₁ (tag (List.prefix_refl _) h₂) h₃ h₄ (seen (List.prefix_refl _) h₅)
  | elsewhere e h₁ h₂ h₃ h₄ h₅ => exact .elsewhere e h₁ (tag ⟨_, e.symm⟩ h₂) h₃ h₄ (seen ⟨_, e.symm⟩ h₅)

/-- The same if nothing has changed where the value comes from. -/
theorem Inv.caseKeep (h : Inv c extra m s) {f : Place × List Nat} (hf : f ∈ s.cases) {id : Nat} (hr : f.1.root = some id) (hu : Usable s id)
    (hi : ∀ j, f.1.isIndexedBy j = true → m'.loc j = m.loc j) (hl : (c.var id).kind = .borrowed → m'.loc id = m.loc id)
    (hh : ∀ r p₀ p w, From c s id r p₀ → Holds m r p w → Holds m' r p w) : CaseOk c m' id f.1.path f.2 := by
  refine (h.cases f hf id hr hu).keep (fun j hj _ => hi j (indexed_iff.mpr hj)) fun before q t _ _ hv => ?_
  refine h.view hu hl (fun r p hfrom ⟨v, h₁, h₂⟩ => ?_) hv
  exact ⟨⟨v, h₁, hh r p p v hfrom h₂⟩, hh r p _ _ hfrom⟩

theorem Inv.casesKeep (h : Inv c extra m s) (hc : ∀ f ∈ s'.cases, f ∈ s.cases) (hu : ∀ x, Usable s' x → Usable s x)
    (hi : ∀ f ∈ s'.cases, ∀ j, f.1.isIndexedBy j = true → m'.loc j = m.loc j) (hl : ∀ i, Usable s' i → (c.var i).kind = .borrowed → m'.loc i = m.loc i)
    (hh : ∀ i r p₀ p w, Usable s' i → From c s i r p₀ → Holds m r p w → Holds m' r p w) :
    ∀ fact ∈ s'.cases, ∀ id, fact.1.root = some id → Usable s' id → CaseOk c m' id fact.1.path fact.2 :=
  fun f hf id hr hux => h.caseKeep (hc f hf) hr (hu id hux) (hi f hf) (hl id hux) fun r p₀ p w => hh id r p₀ p w hux

/-- Places that are known stay where they are, if the numbers of the elements do. -/
theorem Known.of_shared {place : Place} {i : Nat} {q : List Step} (hq : Known c m (s.shared place) i q) : Known c m s i q :=
  hq.imp (fun ⟨p, h, h'⟩ => ⟨p, of_filter h, h'⟩) id

theorem Known.weaken {i : Nat} {q : List Step} (h : Known c m s' i q) (hw : Weaker c s s') : Known c m s i q :=
  h.imp (fun ⟨p, h, h'⟩ => ⟨p, hw.alone _ h, h'⟩) id

theorem Known.shared_weaken {place : Place} {i : Nat} {q : List Step} (h : Known c m (s'.shared place) i q) (hw : Weaker c s s') : Known c m (s.shared place) i q :=
  h.imp (fun ⟨p, h, h'⟩ => ⟨p, List.mem_filter.mpr ⟨hw.alone _ (of_filter h), (List.mem_filter.mp h).2⟩, h'⟩) id

/-- Everything that a caller has lent is still missing at the same place. -/
theorem Around.hole_there (h : Around c m) {r : Nat} {p : List Step} (hp : c.outer.hole r p) {l : Loc} (hl : c.outer.mem.follow true ⟨.var r, []⟩ p = .ok l) :
    m.follow true ⟨.var (c.width + r), []⟩ p = .ok (l.shift c.width) := by
  obtain ⟨hr, hs, _, hbefore⟩ := h.hole r p hp
  have fields_ : ∀ (al : Bool) (m : Mem) (k k' : List Nat) (b : Base), m.follow al ⟨b, k⟩ (fields k') = .ok ⟨b, k ++ k'⟩ := by
    intro al m k k' b
    induction k' generalizing k with
    | nil => simp [fields, Mem.follow, pure, Except.pure]
    | cons n k' ih => show m.follow al ⟨b, k ++ [n]⟩ (fields k') = _; rw [ih]; simp
  obtain ⟨base, k⟩ := l
  rcases follow_split hl with ⟨h₁, h₂⟩ | ⟨q, a, before, h₁, h₂, h₃, h₄, _⟩
  · dsimp only at h₁ h₂; subst h₁
    rw [h₂, fields_]; rfl
  · dsimp only at h₁ h₂; subst h₁
    have hholds := h.holds r q _ hr ⟨before, follow_weaken h₃, h₄⟩
    obtain ⟨l₁, a', h₅, h₆⟩ := (h.alone r q (hbefore q _ h₂)).2.2.follow
    have hone := (h.alone r q (hbefore q _ h₂)).2.2.2 q [] a rfl hholds
    have := hholds.unique ⟨l₁, follow_weaken h₅, h₆⟩
    cases this
    rw [h₂, follow_append, h₅]
    simp only [Except.bind, Mem.follow, bind, h₆, hone, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
    rw [fields_]; rfl

/-- What was lent stays lent, if nothing new is. -/
theorem Inv.holesKeep (h : Inv c extra m s) (hs : Simple c) (ha : Around c m') (hn : ∀ l, m'.at? l = .ok .lent → m.at? l = .ok .lent) :
    ∀ l, m'.at? l = .ok .lent → ∃ r p, c.hole r p ∧ c.isRoot r ∧ simple p ∧ m'.follow true ⟨.var r, []⟩ p = .ok l := by
  intro l hl
  obtain ⟨r, p, hhole, h₁, h₂, h₃⟩ := h.holes l (hn l hl)
  refine ⟨r, p, hhole, h₁, h₂, ?_⟩
  rcases hhole with hhole | ⟨hw, hhole⟩
  · exact absurd hhole (hs.none r p)
  · obtain ⟨_, _, ⟨l₀, h₄⟩, _⟩ := ha.hole _ _ hhole
    have h₅ := h.around.hole_there hhole h₄
    have h₆ := ha.hole_there hhole h₄
    rw [Nat.add_sub_cancel' hw] at h₅ h₆
    rw [h₃] at h₅; cases h₅; exact h₆

/-- The same memory with more owners, as long as nothing gets another one that is known to be alone. -/
theorem Inv.more (h : Inv c extra m s) (hs : Simple c) {extra' : Nat → Nat} (hcount : Counts c m' extra') (hcontent : ∀ base, m'.content base = m.content base)
    (ha : ∀ i q, Known c m s i q → ∀ q₁ r b, q ++ [.inside] = q₁ ++ .inside :: r → Holds m i q₁ (.ref b) → m'.count b = m.count b) : Inv c extra' m' s := by
  have hloc : ∀ id, m'.loc id = m.loc id := fun id => hcontent (.var id)
  have holds : ∀ {id p v}, Holds m id p v → Holds m' id p v := fun hv => hv.more fun base v hb => by rw [hcontent]; exact hb
  have hsame : ∀ l, m'.at? l = m.at? l := fun l => by simp [Mem.at?, hcontent]
  have haround : Around c m' := h.around.keep (fun i _ => hloc i) (fun _ _ _ _ _ => holds)
    fun i p hi hp q r b e hb hc => by rw [ha i p (.inr ⟨hi, hp⟩) q r b e hb]; exact hc
  refine ⟨⟨hcount, h.bound, fun id hl hk => by rw [hloc]; exact h.owned id hl hk, fun id hl hk => by rw [hloc]; exact h.pointers id hl hk, fun id hb ho hl => by rw [hloc]; exact h.dead id hb ho hl,
    fun id v hl hc hv => h.bits id v hl hc (by rw [← hloc]; exact hv), ?_, haround, ?_,
    h.casesKeep (fun _ h => h) (fun _ h => h) (fun _ _ j _ => hloc j) (fun i _ _ => hloc i) fun _ _ _ _ _ _ _ => holds⟩,
    h.holesKeep hs haround fun l hl => by rw [← hsame]; exact hl⟩
  · intro id hu hk
    obtain ⟨v, hv, hc⟩ := h.borrowed id hu hk
    refine ⟨v, by rw [hloc]; exact hv, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (holds h₃)
    | place r path p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r path p h₁ h₂ h₃ h₄ (holds h₅) h₆
    | left r p h₁ h₂ h₃ h₄ h₅ h₆ => exact .left r p h₁ h₂ h₃ h₄ h₅ (holds h₆)
  · intro q hq
    obtain ⟨i, p, hi, h₁, h₂, h₃, h₄⟩ := h.alone q hq
    refine ⟨i, p, hi, h₁, h₂, h₃.still fun j _ _ => hloc j, h₄.keep fun q₁ r b e hb hc => ⟨holds hb, ?_⟩⟩
    rw [ha i p (.inl ⟨q, hq, hi, h₁, h₃, h₄⟩) q₁ r b e hb]; exact hc

/-- A variable gives its value away, and nothing that is still used comes from it. -/
theorem Inv.gone (h : Inv c extra m s) (hs : Simple c) {id : Nat} (hl : id ∈ s.live) (hko : (c.var id).kind = .owned) {v : V} (hv : m.loc id = some v) :
    Inv c (fun a => extra a + occ a v) (m.setLoc id none) (gone c s id) := by
  have hk : (c.var id).kind ≠ .borrowed := by rw [hko]; nofun
  have hroot : c.isRoot id := Ctx.isRoot_own (h.bound id hl) hk
  obtain ⟨hw, hconf⟩ := touch_spec (c := c) s ⟨some id, []⟩ .write
  have usable : ∀ x, Usable (Mir.gone c s id) x → x ≠ id ∧ Usable (touch c s ⟨some id, []⟩ .write) x := by
    rintro x ⟨h₁, h₂⟩
    have h₃ := List.mem_filter.mp h₁
    have hx : x ≠ id := by simpa using h₃.2
    refine ⟨hx, h₃.1, fun h₄ => h₂ (List.mem_filter.mpr ⟨h₄, by simpa using hx⟩)⟩
  have holds : ∀ {r p w}, r ≠ id → Holds m r p w → Holds (m.setLoc id none) r p w := by
    intro r p w hr hp
    refine hp.keep (· ≠ .var id) ?_ (fun _ _ _ _ => by simp) (by simpa using hr)
    intro base w hb hw
    cases base with
    | var j => have : j ≠ id := by simpa using hb
               simpa [Mem.content, Mem.setLoc, this] using hw
    | obj b => exact hw
  -- Nothing that can still be used comes from the variable.
  have other : ∀ {x r path}, (x, ⟨.like, ⟨some r, path⟩⟩) ∈ s.loans → Usable (touch c s ⟨some id, []⟩ .write) x → r ≠ id := by
    rintro x r path h₁ hu' rfl
    have := hconf x _ h₁ hu'
    simp only [Loan.conflicts, Place.overlaps, bare_nil] at this
    cases hb : bare path <;> simp [relation, hb] at this
  have bare_index : ∀ {f : Place} {s' : State}, f ∈ (s'.forget id).alone → f.isIndexedBy id = false := by
    intro f s' hf
    have := (List.mem_filter.mp hf).2
    simp only [Place.mentions, Bool.not_eq_true', Bool.or_eq_false_iff] at this
    exact this.2
  have haround : Around c (m.setLoc id none) := by
    have := h.bound id hl
    exact h.around.keep (fun i hi => by simp only [Mem.setLoc]; rw [if_neg (by omega)]) (fun r p v hr _ => holds (by omega)) fun _ _ _ _ _ _ _ _ _ h => h
  refine ⟨⟨⟨h.counts.fresh, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, haround, ?_, ?_⟩, h.holesKeep hs haround fun l hl => ?_⟩
  · intro a
    have h₁ := h.counts.count a
    have h₂ := owners_loc (v := none) hroot hv a
    simp at h₂
    show m.count a = _
    omega
  · intro x hx; exact h.bound x (hw.live x (of_filter hx))
  · intro x hx hkx
    have h₃ := List.mem_filter.mp hx
    have hne : x ≠ id := by simpa using h₃.2
    simpa [Mem.setLoc, hne] using h.owned x (hw.live x h₃.1) hkx
  · intro x hb hkx
    have hne : x ≠ id := by rintro rfl; rw [hko] at hkx; cases hkx
    simpa [Mem.setLoc, hne] using h.pointers x hb hkx
  · intro x hb ho hx
    by_cases hne : x = id
    · simp [Mem.setLoc, hne]
    · simp only [Mem.setLoc, if_neg hne]
      refine h.dead x hb ho fun hxs => hx (List.mem_filter.mpr ⟨hw.owners x ho hxs, by simpa using hne⟩)
  · intro x w hx hcx hw'
    by_cases hne : x = id
    · simp [Mem.setLoc, hne] at hw'
    · exact h.bits x w hx hcx (by simpa [Mem.setLoc, hne] using hw')
  · intro x hu hkx
    obtain ⟨hne, hu'⟩ := usable x hu
    obtain ⟨w, hxv, hc⟩ := h.borrowed x (hw.usable x hu') hkx
    refine ⟨w, by simpa [Mem.setLoc, hne] using hxv, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p h₁ h₂ h₃ =>
      refine .lent r p h₁ h₂ (holds ?_ h₃)
      have := h₂.outside; have := h.bound id hl; omega
    | place r path p h₁ h₂ h₃ h₄ h₅ h₆ =>
      refine .place r path p (List.mem_filter.mpr ⟨hw.loans x _ hu' h₁, by simpa using hne⟩) h₂ h₃ h₄ (holds (other h₁ hu') h₅) ?_
      intro q hq
      exact h₆ q (hw.alone q (of_filter hq))
    | left r p h₁ h₂ h₃ h₄ h₅ h₆ =>
      exact .left r p h₁ h₂ (fun h' => h₃ (hw.live r (of_filter h'))) (fun q hq => h₄ q (hw.alone q (of_filter hq))) h₅
        (holds (by rintro rfl; exact h₃ hl) h₆)
  · intro q hq
    have hne := forget_alone (s := touch c s ⟨some id, []⟩ .write) hq
    obtain ⟨i, p, hi, h₁, h₂, h₃, h₄⟩ := h.alone q (hw.alone q (of_filter hq))
    refine ⟨i, p, hi, h₁, h₂, h₃.still fun j hj _ => ?_, h₄.keep fun q₁ r b _ hb hc => ⟨holds ?_ hb, hc⟩⟩
    · have : j ≠ id := by rintro rfl; rw [← indexed_iff, bare_index hq] at hj; cases hj
      simp [Mem.setLoc, this]
    · rintro rfl; exact hne hi
  · refine h.casesKeep (fun f hf => hw.cases f (of_filter hf)) (fun x hu => hw.usable x (usable x hu).2) (fun f hf j hj => ?_)
      (fun i hu _ => by simp [Mem.setLoc, (usable i hu).1]) fun i r p₀ p w hu hfrom => holds ?_
    · have := (List.mem_filter.mp hf).2
      simp only [Place.mentions, Bool.not_eq_true', Bool.or_eq_false_iff] at this
      have : j ≠ id := by rintro rfl; rw [hj] at this; cases this.2
      simp [Mem.setLoc, this]
    · obtain ⟨hne, hu'⟩ := usable i hu
      rcases hfrom with ⟨rfl, _⟩ | ⟨_, _, hr | ⟨_, path, h₁, _⟩ | ⟨_, _, h₁⟩⟩
      · exact hne
      · have := h.bound id hl; omega
      · exact other h₁ hu'
      · rintro rfl; exact h₁ hl
  · unfold Mem.at? at hl ⊢
    obtain ⟨base, k⟩ := l
    cases base with
    | var j =>
      by_cases hj : j = id
      · subst hj; simp [Mem.content, Mem.setLoc, throw, throwThe, MonadExceptOf.throw] at hl
      · simpa [Mem.content, Mem.setLoc, hj] using hl
    | obj b => exact hl

theorem bitsOnly_error {v : V} {e : Fault} (h : bitsOnly v = .error e) : e ≠ .memory := by
  unfold bitsOnly at h; split at h <;> cases h; nofun

theorem bitsOnly_ok {v : V} (h : bitsOnly v = .ok ()) : ∀ a, occ a v = 0 := by
  unfold bitsOnly at h
  split at h
  · intro a
    have : v.refs = [] := List.isEmpty_iff.mp ‹_›
    rw [← occ_refs, this]; rfl
  · cases h

/-- What an operand does: it never goes wrong, and whoever gets the value owns what is in it. -/
def OperandSound (c : Ctx) (extra : Nat → Nat) (m : Mem) (s' : State) (r : Run (Mem × V)) : Prop :=
  (∀ e, r = .error e → e ≠ .memory) ∧ ∀ m' v, r = .ok (m', v) → Inv c (fun a => extra a + occ a v) m' s' ∧ m'.pending = m.pending ∧ v.whole = true

theorem whole_ofList {vs : List V} (h : ∀ v ∈ vs, v.whole = true) : (ofList vs).whole = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [show ofList (v :: vs) = cons v (ofList vs) from rfl, whole_cons, h v (by simp), ih fun w hw => h w (by simp [hw])]; simp

theorem Counts.there_refs {v : V} (ho : ∀ a, 0 < occ a v → ∃ o, m.heap a = some o) : ∀ a ∈ v.refs, ∃ o, m.heap a = some o := by
  intro a ha
  refine ho a ?_
  rw [← occ_refs]
  exact List.count_pos_iff.mpr ha

/-- A variable of a function that runs has all of its value. -/
theorem own_whole (h : Inv c extra m s) (hs : Simple c) {id : Nat} (hid : id < c.width) (hk : (c.var id).kind ≠ .borrowed) {v : V} (hv : m.loc id = some v) :
    v.whole = true := by
  cases hw : v.whole with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨k, hg⟩ := whole_spec hw
    obtain ⟨p, hhole, _⟩ := holes_apart h (Ctx.isRoot_own hid hk) (q := []) (l := ⟨.var id, []⟩) rfl
      (at_of (m := m) (loc := ⟨.var id, k⟩) hv hg) rfl
    rcases hhole with hhole | ⟨hw, _⟩
    · exact hs.none _ _ hhole
    · omega

theorem operand_sound (h : Inv c extra m s) (hs : Simple c) {o : Operand} (hp : o.isSimple = true) (n : Int) {ty : Nat} {loans : Loans}
    (hc : Mir.operand c s o = .ok (s', ty, loans)) : OperandSound c extra m s' (m.operand c n o) := by
  cases o with
  | const k kty =>
    simp only [Mir.operand] at hc
    obtain ⟨t, _, h₂⟩ := ok_bind hc
    have := ok_pure h₂; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    refine ⟨fun e he => by simp [Mem.operand, pure, Except.pure] at he, fun m' v hv => ?_⟩
    simp only [Mem.operand, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨by simpa [occ] using h, rfl, rfl⟩
  | move id =>
    simp only [Mir.operand] at hc
    obtain ⟨t, h₁, h₂⟩ := ok_bind hc
    obtain ⟨hk, h₃⟩ := ok_if h₂
    have := ok_pure h₃; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    obtain ⟨id', _, hr, hu, _⟩ := read_ok h₁
    simp only [Option.some.injEq] at hr; subst hr
    have hk : (c.var id).kind = .owned := by simpa using hk
    obtain ⟨v, hv⟩ := h.owned id hu.1 (by rw [hk]; nofun)
    have hwhole := own_whole h hs (h.bound id hu.1) (by rw [hk]; nofun) hv
    simp only [Mem.operand, hv, hwhole, if_true]
    refine ⟨fun e he => (by cases he), fun m' w hw => ?_⟩
    cases hw
    exact ⟨h.gone hs hu.1 hk hv, rfl, hwhole⟩
  | copy place =>
    simp only [Mir.operand] at hc
    obtain ⟨t, h₁, h₂⟩ := ok_bind hc
    have hty := type_of_read h₁
    obtain ⟨id, hroot, hu, he, hv⟩ := read_sound h hs h₁
    obtain ⟨hw, _⟩ := touch_spec (c := c) s place .read
    have hread : ∀ e, m.operand c n (.copy place) = .error e → m.read c place = .error e ∨
        ∃ v, m.read c place = .ok v ∧ ((c.counted t = true ∧ (m.retain v.refs >>= fun m => pure (m, v)) = .error e) ∨ bitsOnly v = .error e) := by
      intro e h'
      simp only [Mem.operand, bind, Except.bind] at h'
      cases hr : m.read c place with
      | error e' => rw [hr] at h'; exact .inl (by cases h'; rfl)
      | ok v =>
        rw [hr] at h'
        simp only [hty, Option.map_some, Option.getD_some] at h'
        refine .inr ⟨v, rfl, ?_⟩
        split at h'
        · rename_i hcounted; exact .inl ⟨hcounted, h'⟩
        · right
          cases hb : bitsOnly v with
          | error e' => rw [hb] at h'; cases h'; rfl
          | ok u => rw [hb] at h'; cases h'
    constructor
    · intro e h'
      rcases hread e h' with h' | ⟨v, hr, h' | h'⟩
      · exact he e h'
      · obtain ⟨m', hm, _⟩ := retain_effect (Counts.there_refs (hv v hr).2.1) h.counts.fresh
        rw [hm] at h'; cases h'.2
      · exact bitsOnly_error h'
    · intro m' v h'
      simp only [Mem.operand, bind, Except.bind] at h'
      cases hr : m.read c place with
      | error e' => rw [hr] at h'; cases h'
      | ok w =>
        rw [hr] at h'
        simp only [hty, Option.map_some, Option.getD_some] at h'
        obtain ⟨hholds, hthere, hwhole⟩ := hv w hr
        by_cases hcounted : c.counted t = true
        · simp only [hcounted, if_true] at h' h₂
          obtain ⟨m₁, hm, hcontent, hcount, hsize, hpend, hloc, hfresh⟩ := retain_effect (Counts.there_refs hthere) h.counts.fresh
          rw [hm] at h'
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          simp only [Bool.not_true, Bool.false_eq_true, if_false] at h₂
          obtain ⟨_, h₃⟩ := ok_if h₂
          have := ok_pure h₃; simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, _⟩ := this
          obtain ⟨p, hp, hholds⟩ := hholds
          refine ⟨(h.weaken (hw.trans (weaker_shared _ place))).more hs ⟨by rw [hsize]; exact hfresh, fun a => ?_⟩ hcontent ?_, hpend, hwhole⟩
          · rw [hcount, h.counts.count, owners_content hcontent hsize hpend, occ_refs]; omega
          · intro i q hq q₁ r b e hb
            rw [hcount, occ_refs, read_apart h hroot hu hp hholds (hq.shared_weaken hw) e hb]
            rfl
        · simp only [hcounted, Bool.false_eq_true, if_false] at h' h₂
          have hcounted' : c.counted t = false := by simpa using hcounted
          simp only [Bool.not_false, if_true] at h₂
          have := ok_pure h₂; simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, _⟩ := this
          cases hb : bitsOnly w with
          | error e' => rw [hb] at h'; cases h'
          | ok u =>
            rw [hb] at h'
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
            obtain ⟨rfl, rfl⟩ := h'
            have h0 := bitsOnly_ok hb
            exact ⟨by simpa [h0] using h.weaken hw, rfl, hwhole⟩

theorem operands_sound (h : Inv c extra m s) (hs : Simple c) {items : List Operand} (hp : items.all (·.isSimple) = true) (n : Nat → Int)
    {types : List Nat} {loans : Loans} (hc : Mir.operands c s items types = .ok (s', loans)) :
    (∀ e, m.operands c n items = .error e → e ≠ .memory) ∧ ∀ m' vs, m.operands c n items = .ok (m', vs) →
      Inv c (fun a => extra a + occ a (ofList vs)) m' s' ∧ m'.pending = m.pending ∧ (ofList vs).whole = true := by
  induction items generalizing m s extra types loans n with
  | nil =>
    cases types with
    | cons => cases hc
    | nil =>
      have := ok_pure hc; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      refine ⟨fun e he => (by cases he), fun m' vs hv => ?_⟩
      simp only [Mem.operands, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨by simpa [ofList, occ] using h, rfl, rfl⟩
  | cons item items ih =>
    cases types with
    | nil => cases hc
    | cons ty types =>
      simp only [Mir.operands] at hc
      obtain ⟨⟨s₁, found, ls⟩, h₁, h₂⟩ := ok_bind hc
      obtain ⟨_, _, h₃⟩ := ok_bind h₂
      obtain ⟨⟨s₂, more⟩, h₄, h₅⟩ := ok_bind h₃
      have := ok_pure h₅; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      simp only [List.all_cons, Bool.and_eq_true] at hp
      obtain ⟨he, hok⟩ := operand_sound h hs hp.1 (n 0) h₁
      simp only [Mem.operands, bind, Except.bind]
      cases ho : m.operand c (n 0) item with
      | error e => exact ⟨fun e' h' => by cases h'; exact he e ho, fun _ _ h' => by cases h'⟩
      | ok r =>
        obtain ⟨m₁, v⟩ := r
        obtain ⟨hI, hpend, hwhole⟩ := hok m₁ v ho
        obtain ⟨he', hok'⟩ := ih hI (by simpa using hp.2) (fun i => n (i + 1)) h₄
        dsimp only
        cases ho' : m₁.operands c (fun i => n (i + 1)) items with
        | error e => exact ⟨fun e' h' => by cases h'; exact he' e ho', fun _ _ h' => by cases h'⟩
        | ok r =>
          obtain ⟨m₂, vs⟩ := r
          refine ⟨fun e' h' => (by cases h'), fun m' vs' h' => ?_⟩
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          obtain ⟨hI', hpend', hwhole'⟩ := hok' m₂ vs ho'
          refine ⟨?_, by rw [hpend', hpend], by rw [show ofList (v :: vs) = cons v (ofList vs) from rfl, whole_cons, hwhole, hwhole']; simp⟩
          have e : (fun a => extra a + occ a (ofList (v :: vs))) = fun a => extra a + occ a v + occ a (ofList vs) := by
            funext a; simp [ofList, occ]; omega
          rw [e]; exact hI'

theorem input_sound (h : Inv c extra m s) (hs : Simple c) {i : Input} {ty : Nat} (hc : Mir.input c s i = .ok (s', ty)) :
    (∀ e, m.input c i = .error e → e ≠ .memory) ∧ Inv c extra m s' := by
  cases i with
  | const k kty =>
    obtain ⟨t, _, h₂⟩ := ok_bind hc
    have := ok_pure h₂; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    exact ⟨fun e he => (by cases he), h⟩
  | read place =>
    obtain ⟨t, h₁, h₂⟩ := ok_bind hc
    have := ok_pure h₂; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    obtain ⟨_, _, _, he, _⟩ := read_sound h hs h₁
    refine ⟨fun e h' => ?_, h.weaken (touch_spec s place .read).1⟩
    simp only [Mem.input, bind, Except.bind] at h'
    cases hr : m.read c place with
    | error e' => rw [hr] at h'; cases h'; exact he _ hr
    | ok v => rw [hr] at h'; cases h'

end Mir
