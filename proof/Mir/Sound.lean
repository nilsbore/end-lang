import Mir.State

/-!
The invariant: what the checker knows about the variables is true about the memory. Every statement that the checker accepts keeps it, and
never does anything wrong with memory.
-/

namespace Mir
open V

variable {c : Context} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- There is a pointer to an object at the end of a path, and all objects on the way, including that one, have a single owner. -/
def Sole (m : Mem) (id : Nat) (p : List Step) : Prop :=
  (∃ a, Holds m id p (.ref a)) ∧ ∀ q r b, p ++ [.inside] = q ++ .inside :: r → Holds m id q (.ref b) → m.count b = 1

/-- Where the value of a variable that only borrows comes from. That stays as it is for as long as the variable is used. -/
inductive Comes (c : Context) (m : Mem) (s : State) (id : Nat) (v : V) : Prop where
  /-- It points at nothing. -/
  | bits : (∀ a, occ a v = 0) → Comes c m s id v
  /-- From something that the caller has lent, and that nobody changes. -/
  | lent (r : Nat) (p : List Step) : c.isRoot r → (c.var r).kind = .borrowed → Holds m r p v → Comes c m s id v
  /-- From a place that the checker knows. -/
  | place (r : Nat) (p : List Step) : (id, ⟨.like, ⟨some r, p⟩⟩) ∈ s.loans → c.isRoot r → (c.var r).kind = .owned → simple p →
      Holds m r p v → (∀ q ∈ s.alone, q.root = some r → ¬ p <+: q.path) → Comes c m s id v

structure Inv (c : Context) (extra : Nat → Nat) (m : Mem) (s : State) : Prop where
  counts : Counts c m extra
  bound : ∀ id, id ∈ s.live → id < c.function.locals.length
  owned : ∀ id, id ∈ s.live → (c.var id).kind = .owned → ∃ v, m.loc id = some v
  /-- An owner without a value has really given it up. -/
  dead : ∀ id, c.isOwner id = true → id ∉ s.live → m.loc id = none
  bits : ∀ id v, id < c.function.locals.length → c.counted (c.var id).ty = false → m.loc id = some v → ∀ a, occ a v = 0
  borrowed : ∀ id, Usable s id → (c.var id).kind = .borrowed → ∃ v, m.loc id = some v ∧ Comes c m s id v
  alone : ∀ p ∈ s.alone, ∃ id, p.root = some id ∧ c.isRoot id ∧ (c.var id).kind = .owned ∧ simple p.path ∧ Sole m id p.path

/-- Only the part of the language that the proof is about. -/
structure Simple (c : Context) : Prop where
  kinds : ∀ id, (c.var id).kind = .owned ∨ (c.var id).kind = .borrowed

theorem Comes.weaken {id : Nat} {v : V} (h : Comes c m s id v) (hw : Weaker c s s') (hu : Usable s' id) : Comes c m s' id v := by
  cases h with
  | bits h => exact .bits h
  | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ h₃
  | place r p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r p (hw.loans _ _ hu h₁) h₂ h₃ h₄ h₅ fun q hq => h₆ q (hw.alone q hq)

/-- To know less is always fine. -/
theorem Inv.weaken (h : Inv c extra m s) (hw : Weaker c s s') : Inv c extra m s' where
  counts := h.counts
  bound id hl := h.bound id (hw.live id hl)
  owned id hl := h.owned id (hw.live id hl)
  dead id ho hl := h.dead id ho fun hs => hl (hw.owners id ho hs)
  bits := h.bits
  borrowed id hu hk := by
    obtain ⟨v, hv, hc⟩ := h.borrowed id (hw.usable id hu) hk
    exact ⟨v, hv, hc.weaken hw hu⟩
  alone p hp := h.alone p (hw.alone p hp)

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
  | place r p _ h₂ _ _ h₅ _ => exact h₅.there h h₂ a ha

theorem Inv.fine (h : Inv c extra m s) (hs : Simple c) {id : Nat} (hu : Usable s id) :
    ∃ v, m.loc id = some v ∧ ∀ a, 0 < occ a v → ∃ o, m.heap a = some o := by
  rcases hs.kinds id with hk | hk
  · obtain ⟨v, hv⟩ := h.owned id hu.1 hk
    refine ⟨v, hv, fun a ha => ?_⟩
    exact (Holds.start hv).there h.counts ⟨h.bound id hu.1, .inl hk⟩ a ha
  · obtain ⟨v, hv, hc⟩ := h.borrowed id hu hk
    exact ⟨v, hv, fun a ha => hc.there h.counts a ha⟩

/-- Reading a place that the checker lets somebody read. -/
theorem read_sound (h : Inv c extra m s) (hs : Simple c) {place : Place} {ty : Nat} (hr : Mir.read c s place = .ok ty) :
    ∃ id, place.root = some id ∧ Usable s id ∧ (∀ e, m.read place = .error e → e = .types) ∧
      ∀ v, m.read place = .ok v → Holds m id place.path v ∧ ∀ a, 0 < occ a v → ∃ o, m.heap a = some o := by
  obtain ⟨id, known, hroot, hu, _⟩ := read_ok hr
  obtain ⟨w, hw, ho⟩ := h.fine hs hu
  have hf : Fine m (.var id) := ⟨w, hw, ho⟩
  obtain ⟨h₁, h₂⟩ := follow_fine h.counts (loc := ⟨.var id, []⟩) hf place.path
  refine ⟨id, hroot, hu, ?_, ?_⟩
  · intro e he
    simp only [Mem.read, Mem.locate, hroot, bind, Except.bind] at he
    cases hl : m.follow false ⟨.var id, []⟩ place.path with
    | error e' => rw [hl] at he; cases he; exact h₁ _ hl
    | ok l => rw [hl] at he; exact at_fine (h₂ l hl) he
  · intro v hv
    simp only [Mem.read, Mem.locate, hroot, bind, Except.bind] at hv
    cases hl : m.follow false ⟨.var id, []⟩ place.path with
    | error e' => rw [hl] at hv; cases hv
    | ok l =>
      rw [hl] at hv
      refine ⟨⟨l, hl, hv⟩, fun a ha => ?_⟩
      obtain ⟨x, hx, hox⟩ := h₂ l hl
      obtain ⟨y, hy, hg⟩ := at_ok hv
      rw [hx] at hy; cases hy
      exact hox a (Nat.lt_of_lt_of_le ha (occ_get hg a))

theorem type_of_read {place : Place} {ty : Nat} (hp : place.isSimple = true) (hr : Mir.read c s place = .ok ty) : placeType c place = some ty := by
  obtain ⟨id, known, hroot, _, hw⟩ := read_ok hr
  have hs : simple place.path.reverse := fun x hx => simple_steps hp x (by simpa using hx)
  obtain ⟨known', hw'⟩ := walk_type (s' := {}) hs hw
  simp [placeType, hroot, hw', Except.toOption]

/-! ## Places that are alone -/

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
            | num | nil | cons => cases hf
  obtain ⟨b', hb'⟩ := this
  obtain ⟨h₃, h₄⟩ := hk q r b' e hb' (h₂ q r b' e hb')
  have := h₃.unique hb
  cases this
  exact h₄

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
          | num | nil | cons => rfl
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

theorem contains_of_prefix {p q : Place} (hr : p.root = q.root) (h : p.path <+: q.path) : p.contains q = true := by
  obtain ⟨x, hx⟩ := h
  simp [Place.contains, hr, ← hx, relation_prefix]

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
          | num | nil | cons => cases h
      | value | part | element => cases h
  obtain ⟨x, hx, hg⟩ := at_ok hl
  rw [key p [] hf] at hx
  simp only [Mem.content, hv, Option.some.injEq] at hx; subst hx
  intro a
  have := occ_get hg a
  have := h0 a
  omega

/-- Whoever can read a value has no pointer to anything that is known to be alone, unless that is a part of the place. -/
theorem read_apart (h : Inv c extra m s) (hs : Simple c) {place : Place} {id : Nat} (hroot : place.root = some id) (hu : Usable s id)
    {v : V} (hv : Holds m id place.path v) {q : Place} (hq : q ∈ s.alone) (hn : place.contains q = false) {i : Nat} (hi : q.root = some i)
    {q₁ r : List Step} {b : Nat} (e : q.path ++ [.inside] = q₁ ++ .inside :: r) (hb : Holds m i q₁ (.ref b)) : occ b v = 0 := by
  obtain ⟨i', hi', hri, hki, _, hsole⟩ := h.alone q hq
  rw [hi] at hi'; cases hi'
  by_cases ho : 0 < occ b v
  · exfalso
    rcases hs.kinds id with hk | hk
    · obtain ⟨hij, hp⟩ := sole_apart h.counts hri ⟨h.bound id hu.1, .inl hk⟩ hsole e hb hv ho
      have := contains_of_prefix (p := place) (q := q) (by rw [hroot, hi, hij]) (hp.trans (prefix_of_split e))
      rw [hn] at this; cases this
    · obtain ⟨w, hw, hc⟩ := h.borrowed id hu hk
      cases hc with
      | bits h0 => rw [holds_bits hw h0 hv b] at ho; omega
      | lent x p h₁ h₂ h₃ =>
        obtain ⟨hij, _⟩ := sole_apart h.counts hri h₁ hsole e hb (h₃.trans hw hv) ho
        subst hij; rw [hki] at h₂; cases h₂
      | place x p h₁ h₂ h₃ h₄ h₅ h₆ =>
        obtain ⟨hij, hp⟩ := sole_apart h.counts hri h₂ hsole e hb (h₅.trans hw hv) ho
        subst hij
        exact h₆ q hq hi (((List.prefix_append p place.path).trans hp).trans (prefix_of_split e))
  · omega

/-- The same memory with more owners, as long as nothing gets another one that is known to be alone. -/
theorem Inv.more (h : Inv c extra m s) {extra' : Nat → Nat} (hcount : Counts c m' extra') (hcontent : ∀ base, m'.content base = m.content base)
    (ha : ∀ q ∈ s.alone, ∀ i, q.root = some i → ∀ q₁ r b, q.path ++ [.inside] = q₁ ++ .inside :: r → Holds m i q₁ (.ref b) →
      m'.count b = m.count b) : Inv c extra' m' s := by
  have hloc : ∀ id, m'.loc id = m.loc id := fun id => hcontent (.var id)
  have holds : ∀ {id p v}, Holds m id p v → Holds m' id p v := fun hv => hv.more fun base v hb => by rw [hcontent]; exact hb
  refine ⟨hcount, h.bound, fun id hl hk => by rw [hloc]; exact h.owned id hl hk, fun id ho hl => by rw [hloc]; exact h.dead id ho hl,
    fun id v hl hc hv => h.bits id v hl hc (by rw [← hloc]; exact hv), ?_, ?_⟩
  · intro id hu hk
    obtain ⟨v, hv, hc⟩ := h.borrowed id hu hk
    refine ⟨v, by rw [hloc]; exact hv, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (holds h₃)
    | place r p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r p h₁ h₂ h₃ h₄ (holds h₅) h₆
  · intro q hq
    obtain ⟨i, hi, h₁, h₂, h₃, h₄⟩ := h.alone q hq
    exact ⟨i, hi, h₁, h₂, h₃, h₄.keep fun q₁ r b e hb hc => ⟨holds hb, by rw [ha q hq i hi q₁ r b e hb]; exact hc⟩⟩

/-- A variable gives its value away, and nothing that is still used comes from it. -/
theorem Inv.gone (h : Inv c extra m s) (_ : Simple c) {id : Nat} (hl : id ∈ s.live) (hk : (c.var id).kind = .owned) {v : V} (hv : m.loc id = some v) :
    Inv c (fun a => extra a + occ a v) (m.setLoc id none) (gone c s id) := by
  have hroot : c.isRoot id := ⟨h.bound id hl, .inl hk⟩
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
  refine ⟨⟨h.counts.fresh, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro x ho hx
    by_cases hne : x = id
    · simp [Mem.setLoc, hne]
    · simp only [Mem.setLoc, if_neg hne]
      refine h.dead x ho fun hxs => hx (List.mem_filter.mpr ⟨hw.owners x ho hxs, by simpa using hne⟩)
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
      rintro rfl; rw [hk] at h₂; cases h₂
    | place r p h₁ h₂ h₃ h₄ h₅ h₆ =>
      have hr : r ≠ id := by
        rintro rfl
        have := hconf x _ h₁ hu'
        simp only [Loan.conflicts, Place.overlaps] at this
        cases p <;> simp [relation] at this
      refine .place r p (List.mem_filter.mpr ⟨hw.loans x _ hu' h₁, by simpa using hne⟩) h₂ h₃ h₄ (holds hr h₅) ?_
      intro q hq
      exact h₆ q (hw.alone q (of_filter hq))
  · intro q hq
    have hne := forget_alone (s := touch c s ⟨some id, []⟩ .write) hq
    obtain ⟨i, hi, h₁, h₂, h₃, h₄⟩ := h.alone q (hw.alone q (of_filter hq))
    refine ⟨i, hi, h₁, h₂, h₃, h₄.keep fun q₁ r b _ hb hc => ⟨holds ?_ hb, hc⟩⟩
    rintro rfl; exact hne hi

theorem bitsOnly_error {v : V} {e : Fault} (h : bitsOnly v = .error e) : e = .types := by
  unfold bitsOnly at h; split at h <;> cases h; rfl

theorem bitsOnly_ok {v : V} (h : bitsOnly v = .ok ()) : ∀ a, occ a v = 0 := by
  unfold bitsOnly at h
  split at h
  · intro a
    have : v.refs = [] := List.isEmpty_iff.mp ‹_›
    rw [← occ_refs, this]; rfl
  · cases h

/-- What an operand does: it never goes wrong, and whoever gets the value owns what is in it. -/
def OperandSound (c : Context) (extra : Nat → Nat) (m : Mem) (s' : State) (r : Run (Mem × V)) : Prop :=
  (∀ e, r = .error e → e = .types) ∧ ∀ m' v, r = .ok (m', v) → Inv c (fun a => extra a + occ a v) m' s' ∧ m'.pending = m.pending

theorem Counts.there_refs {v : V} (ho : ∀ a, 0 < occ a v → ∃ o, m.heap a = some o) : ∀ a ∈ v.refs, ∃ o, m.heap a = some o := by
  intro a ha
  refine ho a ?_
  rw [← occ_refs]
  exact List.count_pos_iff.mpr ha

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
    exact ⟨by simpa [occ] using h, rfl⟩
  | move id =>
    simp only [Mir.operand] at hc
    obtain ⟨t, h₁, h₂⟩ := ok_bind hc
    obtain ⟨hk, h₃⟩ := ok_if h₂
    have := ok_pure h₃; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    obtain ⟨id', _, hr, hu, _⟩ := read_ok h₁
    simp only [Option.some.injEq] at hr; subst hr
    have hk : (c.var id).kind = .owned := by simpa using hk
    obtain ⟨v, hv⟩ := h.owned id hu.1 hk
    refine ⟨fun e he => by simp [Mem.operand, hv, pure, Except.pure] at he, fun m' w hw => ?_⟩
    simp only [Mem.operand, hv, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨h.gone hs hu.1 hk hv, rfl⟩
  | copy place =>
    simp only [Mir.operand] at hc
    obtain ⟨t, h₁, h₂⟩ := ok_bind hc
    have hty := type_of_read hp h₁
    obtain ⟨id, hroot, hu, he, hv⟩ := read_sound h hs h₁
    obtain ⟨hw, _⟩ := touch_spec (c := c) s place .read
    have hread : ∀ e, m.operand c n (.copy place) = .error e → m.read place = .error e ∨
        ∃ v, m.read place = .ok v ∧ ((c.counted t = true ∧ (m.retain v.refs >>= fun m => pure (m, v)) = .error e) ∨ bitsOnly v = .error e) := by
      intro e h'
      simp only [Mem.operand, bind, Except.bind] at h'
      cases hr : m.read place with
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
      · obtain ⟨m', hm, _⟩ := retain_effect (Counts.there_refs (hv v hr).2) h.counts.fresh
        rw [hm] at h'; cases h'.2
      · exact bitsOnly_error h'
    · intro m' v h'
      simp only [Mem.operand, bind, Except.bind] at h'
      cases hr : m.read place with
      | error e' => rw [hr] at h'; cases h'
      | ok w =>
        rw [hr] at h'
        simp only [hty, Option.map_some, Option.getD_some] at h'
        obtain ⟨hholds, hthere⟩ := hv w hr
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
          refine ⟨(h.weaken (hw.trans (weaker_shared _ place))).more ⟨by rw [hsize]; exact hfresh, fun a => ?_⟩ hcontent ?_, hpend⟩
          · rw [hcount, h.counts.count, owners_content hcontent hsize hpend, occ_refs]; omega
          · intro q hq i hi q₁ r b e hb
            rw [hcount, occ_refs, read_apart h hs hroot hu hholds (hw.alone q (of_filter hq)) (shared_alone hq) hi e hb]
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
            exact ⟨by simpa [h0] using h.weaken hw, rfl⟩

theorem operands_sound (h : Inv c extra m s) (hs : Simple c) {items : List Operand} (hp : items.all (·.isSimple) = true) (n : Int)
    {types : List Nat} {loans : Loans} (hc : Mir.operands c s items types = .ok (s', loans)) :
    (∀ e, m.operands c n items = .error e → e = .types) ∧ ∀ m' vs, m.operands c n items = .ok (m', vs) →
      Inv c (fun a => extra a + occ a (ofList vs)) m' s' ∧ m'.pending = m.pending := by
  induction items generalizing m s extra types loans with
  | nil =>
    cases types with
    | cons => cases hc
    | nil =>
      have := ok_pure hc; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      refine ⟨fun e he => (by cases he), fun m' vs hv => ?_⟩
      simp only [Mem.operands, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨by simpa [ofList, occ] using h, rfl⟩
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
      obtain ⟨he, hok⟩ := operand_sound h hs hp.1 n h₁
      simp only [Mem.operands, bind, Except.bind]
      cases ho : m.operand c n item with
      | error e => exact ⟨fun e' h' => by cases h'; exact he e ho, fun _ _ h' => by cases h'⟩
      | ok r =>
        obtain ⟨m₁, v⟩ := r
        obtain ⟨hI, hpend⟩ := hok m₁ v ho
        obtain ⟨he', hok'⟩ := ih hI (by simpa using hp.2) h₄
        dsimp only
        cases ho' : m₁.operands c n items with
        | error e => exact ⟨fun e' h' => by cases h'; exact he' e ho', fun _ _ h' => by cases h'⟩
        | ok r =>
          obtain ⟨m₂, vs⟩ := r
          refine ⟨fun e' h' => (by cases h'), fun m' vs' h' => ?_⟩
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          obtain ⟨hI', hpend'⟩ := hok' m₂ vs ho'
          refine ⟨?_, by rw [hpend', hpend]⟩
          have e : (fun a => extra a + occ a (ofList (v :: vs))) = fun a => extra a + occ a v + occ a (ofList vs) := by
            funext a; simp [ofList, occ]; omega
          rw [e]; exact hI'

theorem input_sound (h : Inv c extra m s) (hs : Simple c) {i : Input} {ty : Nat} (hc : Mir.input c s i = .ok (s', ty)) :
    (∀ e, m.input i = .error e → e = .types) ∧ Inv c extra m s' := by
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
    cases hr : m.read place with
    | error e' => rw [hr] at h'; cases h'; exact he _ hr
    | ok v => rw [hr] at h'; cases h'

end Mir
