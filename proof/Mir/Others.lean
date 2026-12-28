import Mir.Begin

/-!
What is there besides a function and its callers: other threads, and what the runtime keeps, such as the messages in a channel.

All that they own is in variable 0, which no function has. So a statement leaves them alone for the same reason for which it leaves alone what a caller needs.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s : State} {extra rest : Nat → Nat} {g : V}

/-- Nobody who waits knows anything about variable 0. -/
structure Ctx.Reserved (c : Ctx) : Prop where
  off : 0 < c.off
  isVar : ¬ c.outer.isVar 0
  root : c.outer.root 0 = false

theorem Ctx.Reserved.not_root (h : c.Reserved) : ¬ c.isRoot 0 := by
  rintro (h' | h')
  · have := h.off; omega
  · rw [h.root] at h'; cases h'.2

/-- The same function, if everybody else was one more caller, who wants to find variable 0 as it is now. -/
def Ctx.beside (c : Ctx) (m : Mem) : Ctx := { c with
  outer := { c.outer with
    root := fun i => decide (i = 0) || c.outer.root i
    alone := fun w => w.root = 0 ∨ c.outer.alone w
    still := fun w => w = ⟨0, []⟩ ∨ c.outer.still w }
  mem := m }

theorem beside_root (hr : c.Reserved) {i : Nat} : (c.beside m).isRoot i ↔ i = 0 ∨ c.isRoot i := by
  have hoff := hr.off
  simp only [Ctx.isRoot, Ctx.beside, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h, h' | h'⟩)
    · exact .inr (.inl h)
    · exact .inl h'
    · exact .inr (.inr ⟨h, h'⟩)
  · rintro (rfl | h | h)
    · exact .inr ⟨hoff, .inl rfl⟩
    · exact .inl h
    · exact .inr ⟨h.1, .inr h.2⟩

/-- **Everything that is known stays true with the others in sight.** -/
theorem Inv.beside (h : Inv c extra m s) (hr : c.Reserved) (hg : m.loc 0 = some g) (hextra : ∀ a, extra a = rest a + occ a g) : Inv (c.beside m) rest m s := by
  have hoff := hr.off
  have hno := hr.not_root
  have root_ : ∀ {i}, (c.beside m).isRoot i ↔ i = 0 ∨ c.isRoot i := beside_root hr
  have points : ∀ {w a}, Points c m w a → Points (c.beside m) m w a := fun h => ⟨root_.mpr (.inr h.1), h.2⟩
  have hcounts : Counts (c.beside m) m rest := by
    refine ⟨h.counts.fresh, fun a => ?_, h.counts.data⟩
    have h₁ := h.counts.count a
    rw [hextra a] at h₁
    have h₂ : sum c.top (ownersIn (c.beside m) m a) + ownersIn c m a 0 = sum c.top (ownersIn c m a) + ownersIn (c.beside m) m a 0 :=
      sum_update (Nat.lt_of_lt_of_le hoff (Nat.le_add_right _ _)) fun j hj => by unfold ownersIn; simp only [root_, hj, false_or]
    have h₃ : ownersIn c m a 0 = 0 := by unfold ownersIn; rw [if_neg hno]
    have h₄ : ownersIn (c.beside m) m a 0 = occ a g := by unfold ownersIn; rw [if_pos (root_.mpr (.inl rfl)), hg]; rfl
    unfold owners at h₁ ⊢
    show _ = sum c.top _ + _ + _ + _
    omega
  have back : ∀ {x v a w}, Usable s x → m.loc (c.slot x) = some v → a ∈ v.addrs → Points (c.beside m) m w a → Points c m w a := by
    intro x v a w hu hv ha hp
    obtain ⟨w', ho⟩ := h.opens x v a hu hv ha
    cases (points ho.points).unique hcounts hp
    exact ho.points
  have has : ∀ {x w}, Usable s x → (Has (c.beside m) m x w ↔ Has c m x w) := fun hu =>
    ⟨fun ⟨v, a, hv, ha, hp⟩ => ⟨v, a, hv, ha, back hu hv ha hp⟩, fun ⟨v, a, hv, ha, hp⟩ => ⟨v, a, hv, ha, points hp⟩⟩
  have starts : ∀ {x w}, Usable s x → (Starts (c.beside m) m x w ↔ Starts c m x w) := by
    intro x w hu
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact .own h
      · exact .pointer h ((has hu).mp h')
    · rintro (h | ⟨h, h'⟩)
      · exact .own h
      · exact .pointer h ((has hu).mpr h')
  have spot : ∀ {q x b p}, Usable s x → (Spot (c.beside m) m q x b p ↔ Spot c m q x b p) := fun hu =>
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, (starts hu).mp h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, (starts hu).mpr h₂, h₃⟩⟩
  have fact : ∀ {q before}, IsFact (c.beside m) m s q before → IsFact c m s q before := fun h => h
  have alone_ : ∀ {w}, IsAlone (c.beside m) m s w → IsAlone c m s w := fun ⟨q, hq, x, b, p, hs, e⟩ =>
    ⟨q, hq, x, b, p, (spot (h.tidy.fact (.inl hq) hs.root)).mp hs, e⟩
  have apart0 : ∀ {w : Way}, c.isRoot w.root → ∀ {w' : Way}, w'.root = 0 → Sep w w' := fun hw _ h0 => sep_roots fun e => hno (by rw [← h0, ← e]; exact hw)
  refine ⟨⟨hcounts, h.tidy, h.bound, h.some_, h.bits, h.pointer, h.data, Respects.refl _ _, ?_, fun x v a hu hv ha => ?_, fun x w y hx hy hh hk => ?_, fun x w y b hx hy hn hw hb => ?_,
    fun x v hu hv => ?_, fun x v u hu hv hin => ?_, fun q hq => ?_, h.cases, fun q before hq x b p hs y b' hy hn hb hle => ?_, fun q before hq j hj x w hx hw => ?_, h.outerBits,
    fun x w hu hp hw => ?_⟩, h.dead, h.allBits⟩
  · refine ⟨h.rooted.isVar, h.rooted.below, ?_, fun w hw => ?_, ?_, fun w hw => ?_⟩
    · rintro w (hw | hw)
      · exact ⟨by show w.root < c.off; omega, by simp [Ctx.beside, hw]⟩
      · obtain ⟨h₁, h₂⟩ := h.rooted.alone w hw; exact ⟨h₁, by simp [Ctx.beside, h₂]⟩
    · obtain ⟨h₁, h₂⟩ := h.rooted.tag w hw; exact ⟨h₁, by simp [Ctx.beside, h₂]⟩
    · rintro w (rfl | hw)
      · exact ⟨hoff, by simp [Ctx.beside]⟩
      · obtain ⟨h₁, h₂⟩ := h.rooted.still w hw; exact ⟨h₁, by simp [Ctx.beside, h₂]⟩
    · obtain ⟨h₁, h₂⟩ := h.rooted.way w hw; exact ⟨h₁, by simp [Ctx.beside, h₂]⟩
  · obtain ⟨w, ho⟩ := h.opens x v a hu hv ha
    refine ⟨w, points ho.points, ho.usable, ho.content, ho.data, ho.var, ho.bits, ?_, ?_, ho.free.way⟩
    · rintro d ((hd | hd) | hd)
      · exact (apart0 ho.points.1 hd).1
      · exact ho.free.facts d (.inl hd)
      · exact ho.free.facts d (.inr hd)
    · rintro d (rfl | hd)
      · exact apart0 ho.points.1 rfl
      · exact ho.free.still d hd
  · exact h.own x w y hx hy ((has hx).mp hh) hk
  · exact h.pairs x w y b hx hy hn ((has hx).mp hw) ((has hy).mp hb)
  · exact (h.self x v hu hv).imp_of_mem fun ha hb h' w w' hw hw' => h' w w' (back hu hv ha hw) (back hu hv hb hw')
  · refine (h.sources x v u hu hv hin).imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, root_.mpr (.inr hs.root), hs.usable, hs.holds, hs.own, fun y b hy hn hb => hs.others y b hy hn ((has hy).mp hb),
      fun b hb => hs.self b ((has hu).mp hb), ?_, hs.outer⟩
    rintro d ((hd | hd) | hd)
    · exact (apart0 hs.root hd).1
    · exact hs.alone d (.inl hd)
    · exact hs.alone d (.inr (alone_ hd))
  · obtain ⟨x, b, p, hs, hsole⟩ := h.alone q hq
    exact ⟨x, b, p, (spot (h.tidy.fact (.inl hq) hs.root)).mpr hs, hsole⟩
  · have hx := h.tidy.fact (fact hq).mem hs.root
    exact h.apt q before (fact hq) x b p ((spot hx).mp hs) y b' hy hn ((has hy).mp hb) hle
  · exact h.numbers q before (fact hq) j hj x w hx ((has hx).mp hw)
  · exact h.given x w hu hp ((has hu).mp hw)

/-! ## What others see on the heap -/

theorem Unseen.refl (as : List Nat) (m : Mem) : Unseen as m m := ⟨fun _ _ _ _ h => h, fun _ _ h => ⟨h, fun _ _ _ _ h => h⟩⟩

theorem Unseen.trans {as : List Nat} {m₁ m₂ m₃ : Mem} (h₁ : Unseen as m₁ m₂) (h₂ : Unseen as m₂ m₃) : Unseen as m₁ m₃ where
  still a ha p v h := h₂.still a ha p v (h₁.still a ha p v h)
  alone a ha hc := by
    obtain ⟨h₃, h₄⟩ := h₁.alone a ha hc
    obtain ⟨h₅, h₆⟩ := h₂.alone a ha h₃
    refine ⟨h₅, fun p b hall hb hone => h₆ p b (fun q r d e hd => ?_) (h₁.still a ha p _ hb) (h₄ p b hall hb hone)⟩
    -- What is on the way was there before.
    subst e
    obtain ⟨l, hl, hv⟩ := hb
    have hsplit := hl
    rw [follow_append] at hsplit
    cases hq : m₁.follow false ⟨.obj a, []⟩ q with
    | error e => rw [hq] at hsplit; cases hsplit
    | ok lq =>
      rw [hq] at hsplit
      simp only [Except.bind, Mem.follow, bind] at hsplit
      cases hat : m₁.at? lq with
      | error e => rw [hat] at hsplit; cases hsplit
      | ok u =>
        rw [hat] at hsplit
        cases u with
        | ref d' =>
          have hd' : Holds m₁ ⟨.obj a, []⟩ q (.ref d') := ⟨lq, hq, hat⟩
          have := (h₁.still a ha q _ hd').unique hd
          cases this
          exact h₄ q d (fun q' r' d' e' h' => hall q' (r' ++ .inside :: r) d' (by rw [e']; simp) h') hd' (hall q r d rfl hd')
        | _ => cases hsplit

theorem Unseen.fewer {as bs : List Nat} (h : Unseen as m m') (hs : ∀ a ∈ bs, a ∈ as) : Unseen bs m m' :=
  ⟨fun a ha => h.still a (hs a ha), fun a ha => h.alone a (hs a ha)⟩

/-- Only the heap matters. -/
theorem Unseen.of_heap {as : List Nat} {m₁ m₁' : Mem} (h : Unseen as m m') (h₁ : m₁.heap = m.heap) (h₂ : m₁'.heap = m'.heap) : Unseen as m₁ m₁' := by
  have move : ∀ {m₁ m : Mem}, m₁.heap = m.heap → ∀ {a p v}, Holds m ⟨.obj a, []⟩ p v → Holds m₁ ⟨.obj a, []⟩ p v := by
    intro m₁ m e a p v hh
    refine hh.keep (fun b => ∃ a, b = .obj a) ?_ (fun _ a _ _ => ⟨a, rfl⟩) ⟨a, rfl⟩
    rintro base v ⟨a, rfl⟩ hv
    simp only [Mem.content] at hv ⊢; rw [e]; exact hv
  have count_ : ∀ {m₁ m : Mem}, m₁.heap = m.heap → ∀ a, m₁.count a = m.count a := fun e a => by simp only [Mem.count, e]
  refine ⟨fun a ha p v hh => move h₂ (h.still a ha p v (move h₁.symm hh)), fun a ha hc => ?_⟩
  rw [count_ h₁] at hc
  obtain ⟨h₃, h₄⟩ := h.alone a ha hc
  refine ⟨by rw [count_ h₂]; exact h₃, fun p b hall hb hone => ?_⟩
  rw [count_ h₂]
  exact h₄ p b (fun q r d e hd => by rw [← count_ h₁]; exact hall q r d e (move h₁ hd)) (move h₁.symm hb) (by rw [← count_ h₁]; exact hone)

/-- What a pointer leads to, seen from where it is. -/
theorem holds_through {o : Loc} {q : List Step} {a : Nat} (h : Holds m o q (.ref a)) {p : List Step} {v : V} : Holds m o (q ++ .inside :: p) v ↔ Holds m ⟨.obj a, []⟩ p v := by
  obtain ⟨l, hl, hv⟩ := h
  have : m.follow false o (q ++ .inside :: p) = m.follow false ⟨.obj a, []⟩ p := by
    rw [follow_append, hl]
    show m.follow false l (.inside :: p) = _
    simp only [Mem.follow, hv]
    rfl
  unfold Holds At
  rw [this]

theorem split_fields {ks : List Nat} {t q r : List Step} (h : fields ks ++ .inside :: t = q ++ .inside :: r) :
    (q = fields ks ∧ r = t) ∨ ∃ q', q = fields ks ++ .inside :: q' ∧ t = q' ++ .inside :: r := by
  induction ks generalizing q with
  | nil =>
    cases q with
    | nil => simp [fields] at h; exact .inl ⟨rfl, h.symm⟩
    | cons x q => simp [fields] at h; obtain ⟨rfl, h⟩ := h; exact .inr ⟨q, rfl, h⟩
  | cons k ks ih =>
    cases q with
    | nil => simp [fields] at h
    | cons x q =>
      simp only [fields, List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases ih h with ⟨rfl, rfl⟩ | ⟨q', rfl, e⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨q', rfl, e⟩

/-- A chain of pointers without other owners, from the first one in a variable on. -/
theorem sole_of {i : Nat} {ks : List Nat} {a : Nat} (hq : Holds m (home i) (fields ks) (.ref a)) (hc : m.count a = 1) {p : List Step} {b : Nat}
    (hall : ∀ q r d, p = q ++ .inside :: r → Holds m ⟨.obj a, []⟩ q (.ref d) → m.count d = 1) (hb : Holds m ⟨.obj a, []⟩ p (.ref b)) (hone : m.count b = 1) :
    Sole m ⟨i, fields ks ++ .inside :: p⟩ := by
  refine ⟨⟨b, (holds_through hq).mpr hb⟩, fun q r d e hd => ?_⟩
  have e : fields ks ++ .inside :: (p ++ [.inside]) = q ++ .inside :: r := by simpa using e
  rcases split_fields e with ⟨rfl, _⟩ | ⟨q', rfl, e'⟩
  · cases hd.unique hq; exact hc
  · have hd' := (holds_through hq).mp hd
    rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
    · obtain ⟨rfl, _⟩ := List.append_inj' e' rfl
      cases hd'.unique hb; exact hone
    · have : p ++ [.inside] = (q' ++ .inside :: r') ++ [x] := by simpa using e'
      obtain ⟨rfl, _⟩ := List.append_inj' this rfl
      exact hall q' r' d rfl hd'

@[simp] theorem bag_refs (as : List Nat) : (bag as).refs = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [bag, List.map_cons, V.ofList, V.refs] at ih ⊢; rw [ih]; rfl

theorem bag_occ (as : List Nat) (a : Nat) : occ a (bag as) = as.count a := by rw [← occ_refs, bag_refs]

theorem bag_data (as : List Nat) : (bag as).isData = true := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [bag, List.map_cons, V.ofList, V.isData] at ih ⊢; rw [ih]; rfl

theorem bag_field {as : List Nat} {a : Nat} (h : a ∈ as) : ∃ i, (bag as).field i = some (.ref a) := by
  induction as with
  | nil => cases h
  | cons b as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := ih h; exact ⟨i + 1, hi⟩

theorem crowd_occ (others kept : List Nat) (a : Nat) : occ a (crowd others kept) = others.count a + kept.count a := by
  simp only [crowd, occ, bag_occ]

theorem crowd_place {others kept : List Nat} (hg : m.loc 0 = some (crowd others kept)) {a : Nat} (ha : a ∈ others ++ kept) : ∃ ks, Holds m (home 0) (fields ks) (.ref a) := by
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i, hi⟩ := bag_field ha
    exact ⟨[0, i], ((Holds.start hg).field_ (n := 0) (u := bag others) rfl).field_ hi⟩
  · obtain ⟨i, hi⟩ := bag_field ha
    exact ⟨[i + 1], (Holds.start hg).field_ (n := i + 1) (u := .ref a) hi⟩

/-- **Whoever leaves alone what a caller needs also leaves alone what others need.** -/
theorem unseen_of (h : Respects (c.beside m).outer m m') {others kept : List Nat} (hg : m.loc 0 = some (crowd others kept)) :
    m'.loc 0 = some (crowd others kept) ∧ Unseen (others ++ kept) m m' := by
  have still : ∀ p v, Holds m (home 0) p v → Holds m' (home 0) p v := fun p v hh => h.still ⟨0, []⟩ p v (.inl rfl) hh
  have h₀ : m'.loc 0 = some (crowd others kept) := by
    obtain ⟨l, hl, hv⟩ := still [] _ (Holds.start hg)
    cases hl
    obtain ⟨w, hw, e⟩ := at_ok hv
    cases e; exact hw
  have place := fun a ha => crowd_place (a := a) hg ha
  refine ⟨h₀, fun a ha p v hh => ?_, fun a ha hc => ?_⟩
  · obtain ⟨q, hq⟩ := place a ha
    exact (holds_through (still _ _ hq)).mp (still _ v ((holds_through hq).mpr hh))
  · obtain ⟨q, hq⟩ := place a ha
    have sole : ∀ w : Way, w.root = 0 → Sole m w → Sole m' w := fun w hw => h.alone w (.inl hw)
    have first : Sole m ⟨0, fields q⟩ := by
      refine ⟨⟨a, hq⟩, fun q' r d e hd => ?_⟩
      have e : fields q ++ .inside :: [] = q' ++ .inside :: r := e
      rcases split_fields e with ⟨rfl, _⟩ | ⟨q'', _, e'⟩
      · cases hd.unique hq; exact hc
      · simp at e'
    have hq' := still _ _ hq
    refine ⟨(sole _ rfl first).2 (fields q) [] a rfl hq', fun p b hall hb hone => ?_⟩
    have := sole _ rfl (sole_of hq hc hall hb hone)
    exact this.2 (fields q ++ .inside :: p) [] b (by simp) (still _ _ ((holds_through hq).mpr hb))

/-- **Somebody else's step is no reason to know less**, if it has left alone what is on the heap for this thread. -/
theorem unseen_respects {I : Interest} {isRoot : Nat → Prop} (hI : I.On isRoot) (h0 : ¬ isRoot 0) (h1 : ¬ I.isVar 0) (hloc : ∀ i, i ≠ 0 → m'.loc i = m.loc i) (hsome : m.loc 0 ≠ none)
    {as : List Nat} (hu : Unseen as m m') (has : ∀ i v, isRoot i → m.loc i = some v → ∀ a ∈ v.refs, a ∈ as) : Respects I m m' := by
  have nz : ∀ {i}, isRoot i → i ≠ 0 := fun h e => h0 (e ▸ h)
  -- Either only the variable matters, or it leads to an object.
  have cases_ : ∀ {i p v}, Holds m (home i) p v → (∃ ks, p = fields ks ∧ ∃ u, m.loc i = some u ∧ u.get ks = some v) ∨
      ∃ ks r a, p = fields ks ++ .inside :: r ∧ Holds m (home i) (fields ks) (.ref a) ∧ Holds m ⟨.obj a, []⟩ r v := by
    intro i p v hh
    have first : (∃ ks, p = fields ks) ∨ ∃ ks x r, p = fields ks ++ x :: r ∧ ∀ n, x ≠ .field n := by
      clear hh
      induction p with
      | nil => exact .inl ⟨[], rfl⟩
      | cons x p ih =>
        by_cases hx : ∃ n, x = .field n
        · obtain ⟨n, rfl⟩ := hx
          rcases ih with ⟨ks, rfl⟩ | ⟨ks, y, r, rfl, hy⟩
          · exact .inl ⟨n :: ks, rfl⟩
          · exact .inr ⟨n :: ks, y, r, rfl, hy⟩
        · exact .inr ⟨[], x, p, rfl, fun n e => hx ⟨n, e⟩⟩
    rcases first with ⟨ks, rfl⟩ | ⟨ks, x, r, rfl, hx⟩
    · obtain ⟨l, hl, hv⟩ := hh
      rw [follow_fields] at hl; cases hl
      obtain ⟨u, hu, hg⟩ := at_ok hv
      exact .inl ⟨ks, rfl, u, hu, by simpa using hg⟩
    · obtain ⟨l, hl, hv⟩ := hh
      have hl' := hl
      rw [follow_append, follow_fields] at hl'
      cases x with
      | field n => exact absurd rfl (hx n)
      | inside =>
        simp only [Except.bind, Mem.follow, bind] at hl'
        cases hat : m.at? ⟨(home i).base, (home i).path ++ ks⟩ with
        | error e => rw [hat] at hl'; cases hl'
        | ok u =>
          rw [hat] at hl'
          cases u with
          | ref a =>
            have ha : Holds m (home i) (fields ks) (.ref a) := ⟨_, follow_fields _ _ _ _, hat⟩
            exact .inr ⟨ks, r, a, rfl, ha, (holds_through ha).mp ⟨l, hl, hv⟩⟩
          | _ => cases hl'
      | _ => cases hl'
  have near : ∀ {i ks v}, isRoot i → Holds m (home i) (fields ks) v → Holds m' (home i) (fields ks) v ∧ ∀ a, v = .ref a → a ∈ as := by
    rintro i ks v hi ⟨l, hl, hv⟩
    rw [follow_fields] at hl; cases hl
    obtain ⟨u, hu, hg⟩ := at_ok hv
    have hu : m.loc i = some u := hu
    refine ⟨⟨_, follow_fields _ _ _ _, ?_⟩, ?_⟩
    · have : m'.content (home i).base = some u := by show m'.loc i = _; rw [hloc i (nz hi)]; exact hu
      simp only [Mem.at?, this, hg]
      rfl
    · rintro a rfl
      refine has i u hi hu a (List.count_pos_iff.mp ?_)
      rw [occ_refs]
      have := occ_get hg a
      simp only [occ, if_pos] at this
      omega
  have there : ∀ {i p v}, isRoot i → Holds m (home i) p v → Holds m' (home i) p v := by
    intro i p v hi hh
    rcases cases_ hh with ⟨ks, rfl, _⟩ | ⟨ks, r, a, rfl, ha, hr⟩
    · exact (near hi hh).1
    · obtain ⟨h₁, h₂⟩ := near hi ha
      exact (holds_through h₁).mpr (hu.still a (h₂ a rfl) r v hr)
  -- What has no other owners still has none.
  have count_ : ∀ {i p b}, isRoot i → (∀ q r d, p = q ++ .inside :: r → Holds m (home i) q (.ref d) → m.count d = 1) → Holds m (home i) p (.ref b) → m.count b = 1 → m'.count b = 1 := by
    intro i p b hi hall hb hone
    rcases cases_ hb with ⟨ks, rfl, _⟩ | ⟨ks, r, a, rfl, ha, hr⟩
    · exact (hu.alone b ((near hi hb).2 b rfl) hone).1
    · have h₁ := hall _ r a rfl ha
      exact (hu.alone a ((near hi ha).2 a rfl) h₁).2 r b (fun q r' d e hd => hall (fields ks ++ .inside :: q) r' d (by rw [e]; simp) ((holds_through ha).mpr hd)) hr hone
  refine ⟨fun i _ hn => ?_, fun i hi _ => hloc i ?_, fun i hi => ?_, fun i v hi _ hv hd => ⟨v, ?_, hd⟩, fun i v hi _ hv hd => ⟨v, ?_, hd⟩, fun w e v hw hh => there (hI.still w hw) hh,
    fun w l v hw hf hv hd ht => ?_, fun w hw hs => ?_, fun w t hw hh => there (hI.tag w hw) hh⟩
  · by_cases e : i = 0
    · subst e; exact absurd hn hsome
    · rw [hloc i e]; exact hn
  · rintro rfl; exact h1 hi
  · rw [hloc i (fun e => h1 (e ▸ hi))]
  · rw [hloc i (fun e => h1 (e ▸ hi))]; exact hv
  · rw [hloc i (fun e => h1 (e ▸ hi))]; exact hv
  · have hr := hI.way w hw
    have hcounts := follow_counts hf
    have hf' : m'.follow true (home w.root) w.path = .ok l := follow_refs hf fun q r b e hb =>
      ⟨there hr hb, fun hone => count_ hr (fun q' r' d e' hd => hcounts q' (r' ++ .inside :: r) d (by rw [e, e']; simp) hd) hb hone⟩
    obtain ⟨l', hl', hv'⟩ := there hr ⟨l, follow_weaken hf, hv⟩
    rw [follow_weaken hf'] at hl'; cases hl'
    exact ⟨hf', v, hv', hd, ht⟩
  · have hr := hI.alone w hw
    refine Sole.keep (id := w.root) (p := w.path) hs fun q r b e hb hone => ⟨there hr hb, count_ hr (fun q' r' d e' hd => ?_) hb hone⟩
    exact hs.2 q' (r' ++ .inside :: r) d (by rw [e, e']; simp) hd

end Mir
