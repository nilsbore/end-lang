import Mir.Paths

/-!
What each operation on memory does to the owners, and which places it leaves alone.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {extra : Nat → Nat}

/-! ## Places that stay as they are -/

/-- Following a path from something that stays as it is, over things that do so too. -/
theorem follow_keep (P : Base → Prop) (hP : ∀ base v, P base → m.content base = some v → m'.content base = some v)
    (ho : ∀ l a, P l.base → m.at? l = .ok (.ref a) → P (.obj a)) {loc l : Loc} {p : List Step} (hl : P loc.base)
    (hf : m.follow false loc p = .ok l) : m'.follow false loc p = .ok l ∧ P l.base := by
  have keep : ∀ (l : Loc) (v : V), P l.base → m.at? l = .ok v → m'.at? l = .ok v := by
    intro l v hl h
    obtain ⟨w, hw, hg⟩ := at_ok h
    exact at_of (hP _ _ hl hw) hg
  induction p generalizing loc with
  | nil => simp [Mem.follow, pure, Except.pure] at hf ⊢; subst hf; exact ⟨rfl, hl⟩
  | cons s p ih =>
    cases s with
    | field n => simp only [Mem.follow] at hf ⊢; exact ih (loc := ⟨loc.base, loc.path ++ [n]⟩) hl hf
    | inside =>
      simp only [Mem.follow, bind, Except.bind] at hf ⊢
      cases hv : m.at? loc with
      | error e => simp [hv] at hf
      | ok w =>
        rw [hv] at hf; rw [keep _ _ hl hv]
        cases w with
        | ref a => simp only [Bool.false_and] at hf ⊢; exact ih (loc := ⟨.obj a, []⟩) (ho _ _ hl hv) hf
        | num | tag | code | addr | view | nil | cons => cases hf
    | value | part | element => cases hf

theorem at_keep (P : Base → Prop) (hP : ∀ base v, P base → m.content base = some v → m'.content base = some v) {l : Loc} {v : V}
    (hl : P l.base) (h : m.at? l = .ok v) : m'.at? l = .ok v := by
  obtain ⟨w, hw, hg⟩ := at_ok h
  exact at_of (hP _ _ hl hw) hg

/-- The value that is at a place, starting from a variable. -/
def At (m : Mem) (o : Loc) (p : List Step) (l : Loc) (v : V) : Prop := m.follow false o p = .ok l ∧ m.at? l = .ok v

def Holds (m : Mem) (o : Loc) (p : List Step) (v : V) : Prop := ∃ l, At m o p l v

theorem At.keep (P : Base → Prop) (hP : ∀ base v, P base → m.content base = some v → m'.content base = some v)
    (ho : ∀ l a, P l.base → m.at? l = .ok (.ref a) → P (.obj a)) {o l : Loc} {p : List Step} {v : V} (hid : P o.base)
    (h : At m o p l v) : At m' o p l v := by
  obtain ⟨hf', hl⟩ := follow_keep P hP ho hid h.1
  exact ⟨hf', at_keep P hP hl h.2⟩

theorem At.more (hP : ∀ base v, m.content base = some v → m'.content base = some v) {o l : Loc} {p : List Step} {v : V}
    (h : At m o p l v) : At m' o p l v :=
  h.keep (fun _ => True) (fun b v _ => hP b v) (fun _ _ _ _ => trivial) trivial

/-- The place of a variable. -/
abbrev home (i : Nat) : Loc := ⟨.var i, []⟩

theorem Holds.keep (P : Base → Prop) (hP : ∀ base v, P base → m.content base = some v → m'.content base = some v)
    (ho : ∀ l a, P l.base → m.at? l = .ok (.ref a) → P (.obj a)) {o : Loc} {p : List Step} {v : V} (hid : P o.base)
    (h : Holds m o p v) : Holds m' o p v := by
  obtain ⟨l, hf, hv⟩ := h
  obtain ⟨hf', hl⟩ := follow_keep P hP ho hid hf
  exact ⟨l, hf', at_keep P hP hl hv⟩

/-- Nothing that was there has changed. -/
theorem Holds.more (hP : ∀ base v, m.content base = some v → m'.content base = some v) {o : Loc} {p : List Step} {v : V}
    (h : Holds m o p v) : Holds m' o p v :=
  h.keep (fun _ => True) (fun b v _ => hP b v) (fun _ _ _ _ => trivial) trivial

theorem Holds.unique {o : Loc} {p : List Step} {v w : V} (h₁ : Holds m o p v) (h₂ : Holds m o p w) : v = w := by
  obtain ⟨l, hf, hv⟩ := h₁
  obtain ⟨l', hf', hv'⟩ := h₂
  rw [hf] at hf'; cases hf'; rw [hv] at hv'; cases hv'; rfl

theorem Holds.start {id : Nat} {v : V} (h : m.loc id = some v) : Holds m (home id) [] v :=
  ⟨⟨.var id, []⟩, rfl, by simp [Mem.at?, Mem.content, h, V.get, pure, Except.pure]⟩

/-- A path from a variable whose value is that of another place. -/
theorem Holds.trans {o : Loc} {j : Nat} {p q : List Step} {v w : V} (h₁ : Holds m o p v) (h₂ : m.loc j = some v) (h₃ : Holds m (home j) q w) :
    Holds m o (p ++ q) w := by
  obtain ⟨l, hf, hv⟩ := h₁
  obtain ⟨l', hf', hw⟩ := h₃
  obtain ⟨x, hx, hg⟩ := at_ok hv
  -- The same path leads to the same value from `l` and from the variable.
  have key : ∀ (q : List Step) (k : List Nat) (l' : Loc), m.follow false ⟨.var j, k⟩ q = .ok l' → m.at? l' = .ok w →
      ∃ l'', m.follow false ⟨l.base, l.path ++ k⟩ q = .ok l'' ∧ m.at? l'' = .ok w := by
    have same : ∀ (k : List Nat) (u : V), m.at? ⟨.var j, k⟩ = .ok u → m.at? ⟨l.base, l.path ++ k⟩ = .ok u := by
      intro k u hu
      obtain ⟨y, hy, hgy⟩ := at_ok hu
      simp only [Mem.content] at hy
      rw [h₂] at hy; cases hy
      exact at_of hx (by simp [get_append, hg, hgy])
    intro q
    induction q with
    | nil => intro k l' hf' hw; simp [Mem.follow, pure, Except.pure] at hf'; subst hf'; exact ⟨_, rfl, same k w hw⟩
    | cons s q ih =>
      intro k l' hf' hw
      cases s with
      | field n => simp only [Mem.follow] at hf' ⊢; simpa using ih (k ++ [n]) l' hf' hw
      | inside =>
        simp only [Mem.follow, bind, Except.bind] at hf' ⊢
        cases hu : m.at? ⟨.var j, k⟩ with
        | error e => simp [hu] at hf'
        | ok u =>
          rw [hu] at hf'; rw [same k u hu]
          cases u with
          | ref a => exact ⟨l', hf', hw⟩
          | num | tag | code | addr | view | nil | cons => cases hf'
      | value | part | element => cases hf'
  obtain ⟨l'', h₄, h₅⟩ := key q [] l' hf' hw
  refine ⟨l'', ?_, h₅⟩
  rw [follow_append, hf]
  simpa using h₄

/-! ## Owners -/

theorem owners_loc {id : Nat} {v w : Option V} (hr : c.isRoot id) (hw : m.loc id = w) (a : Nat) :
    owners c (m.setLoc id v) a + (w.map (occ a)).getD 0 = owners c m a + (v.map (occ a)).getD 0 := by
  have h := sum_update (f := ownersIn c m a) (g := ownersIn c (m.setLoc id v) a) (Ctx.isRoot_lt hr)
    (by intro j hj; simp [ownersIn, Mem.setLoc, hj])
  have h₁ : ownersIn c m a id = (w.map (occ a)).getD 0 := by simp [ownersIn, hr, hw]
  have h₂ : ownersIn c (m.setLoc id v) a id = (v.map (occ a)).getD 0 := by simp [ownersIn, hr, Mem.setLoc]
  have h₃ : ownersAt (m.setLoc id v) a = ownersAt m a := rfl
  unfold owners
  rw [h₃, show (m.setLoc id v).size = m.size from rfl, show (m.setLoc id v).pending = m.pending from rfl]
  omega

theorem owners_loc_other {id : Nat} {v : Option V} (hr : ¬ c.isRoot id) (a : Nat) : owners c (m.setLoc id v) a = owners c m a := by
  have : ownersIn c (m.setLoc id v) a = ownersIn c m a := by
    funext j
    by_cases hj : j = id
    · subst hj; simp [ownersIn, hr]
    · simp [ownersIn, Mem.setLoc, hj]
  unfold owners
  rw [this]; rfl

theorem owners_obj {b : Nat} {o : Option Obj} (hb : b < m.size) (a : Nat) :
    owners c (m.setObj b o) a + ((m.heap b).map fun o => occ a o.val).getD 0 = owners c m a + (o.map fun o => occ a o.val).getD 0 := by
  have h := sum_update (f := ownersAt m a) (g := ownersAt (m.setObj b o) a) hb
    (by intro j hj; simp [ownersAt, Mem.setObj, hj])
  have h₂ : ownersAt (m.setObj b o) a b = (o.map fun o => occ a o.val).getD 0 := by simp [ownersAt, Mem.setObj]
  have h₃ : ownersIn c (m.setObj b o) a = ownersIn c m a := rfl
  unfold owners
  rw [h₃, show (m.setObj b o).size = m.size from rfl, show (m.setObj b o).pending = m.pending from rfl]
  simp only [ownersAt] at h h₂ ⊢
  omega

/-- Put something else into a place. -/
theorem put_effect (hf : ∀ a, m.size ≤ a → m.heap a = none) {loc : Loc} {old new : V} (hr : IsRoot c m loc.base)
    (hv : m.at? loc = .ok old) :
    ∃ m', m.put loc new = .ok m' ∧ Changed m m' loc new ∧ (∀ a, owners c m' a + occ a old = owners c m a + occ a new) ∧
      (∀ a, m'.count a = m.count a) ∧ m'.size = m.size ∧ m'.pending = m.pending ∧ (∀ a, m.size ≤ a → m'.heap a = none) ∧
      (∀ id, loc.base ≠ .var id → m'.loc id = m.loc id) ∧ (∀ id, (m'.loc id).isSome = (m.loc id).isSome) := by
  obtain ⟨w, hw, hg⟩ := at_ok hv
  obtain ⟨base, path⟩ := loc
  cases base with
  | var id =>
    simp only [Mem.content] at hw
    refine ⟨m.setLoc id (some (w.set path new)), by simp [Mem.put, hw, pure, Except.pure], ?_, ?_, fun a => rfl, rfl, rfl, hf, ?_, ?_⟩
    · constructor
      · intro base hb
        cases base with
        | var j => simp only [Mem.content, Mem.setLoc]; rw [if_neg]; intro e; exact hb (by rw [e])
        | obj b => rfl
      · intro v hv; simp only [Mem.content] at hv; rw [hw] at hv; cases hv; simp [Mem.content, Mem.setLoc]
      · intro v hn; simp [Mem.content, hw] at hn
    · intro a
      have h₁ := owners_loc (v := some (w.set path new)) hr hw a
      have h₂ := occ_set hg new a
      simp at h₁
      dsimp only at h₂ ⊢
      omega
    · intro j hj; simp only [Mem.setLoc]; rw [if_neg]; intro e; exact hj (by rw [e])
    · intro j; simp only [Mem.setLoc]; split
      · next e => rw [e, hw]; rfl
      · rfl
  | obj b =>
    simp only [Mem.content, Option.map_eq_some_iff] at hw
    obtain ⟨o, ho, rfl⟩ := hw
    refine ⟨m.setObj b (some { o with val := o.val.set path new }), by simp [Mem.put, ho, pure, Except.pure], ?_, ?_, ?_, rfl, rfl, ?_, fun _ _ => rfl, fun _ => rfl⟩
    · constructor
      · intro base hb
        cases base with
        | var j => rfl
        | obj j =>
          have hj : j ≠ b := by intro e; exact hb (by rw [e])
          simp [Mem.content, Mem.setObj, hj]
      · intro v hv; simp [Mem.content, ho] at hv; subst hv; simp [Mem.content, Mem.setObj]
      · intro v hn; simp [Mem.content, ho] at hn
    · intro a
      have h₁ := owners_obj (c := c) (o := some { o with val := o.val.set path new }) hr a
      have h₂ := occ_set hg new a
      simp [ho] at h₁
      dsimp only at h₂ ⊢
      omega
    · intro a; by_cases h : a = b
      · subst h; simp [Mem.count, Mem.setObj, ho]
      · simp [Mem.count, Mem.setObj, h]
    · intro a ha
      have : a ≠ b := by intro e; subst e; rw [hf a ha] at ho; cases ho
      simp [Mem.setObj, this, hf a ha]

/-- Add owners to objects that are there. -/
theorem retain_effect {l : List Nat} (h : ∀ a ∈ l, ∃ o, m.heap a = some o) (hf : ∀ a, m.size ≤ a → m.heap a = none) :
    ∃ m', m.retain l = .ok m' ∧ (∀ base, m'.content base = m.content base) ∧ (∀ a, m'.count a = m.count a + l.count a) ∧
      m'.size = m.size ∧ m'.pending = m.pending ∧ m'.loc = m.loc ∧ (∀ a, m.size ≤ a → m'.heap a = none) := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl, fun _ => rfl, fun a => by simp, rfl, rfl, rfl, hf⟩
  | cons b l ih =>
    obtain ⟨o, ho⟩ := h b (by simp)
    have hcontent : ∀ base, (m.setObj b (some { o with count := o.count + 1 })).content base = m.content base := by
      intro base
      cases base with
      | var j => rfl
      | obj j => by_cases hj : j = b
                 · subst hj; simp [Mem.content, Mem.setObj, ho]
                 · simp [Mem.content, Mem.setObj, hj]
    obtain ⟨m', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih (m := m.setObj b (some { o with count := o.count + 1 }))
      (by
        intro a ha
        obtain ⟨p, hp⟩ := h a (by simp [ha])
        by_cases hab : a = b
        · subst hab; exact ⟨{ o with count := o.count + 1 }, by simp [Mem.setObj]⟩
        · exact ⟨p, by simp [Mem.setObj, hab, hp]⟩)
      (by
        intro a ha
        have : a ≠ b := by intro e; subst e; rw [hf a ha] at ho; cases ho
        simp [Mem.setObj, this, hf a ha])
    refine ⟨m', by simp [Mem.retain, ho, h₁], fun base => by rw [h₂, hcontent], ?_, h₄, h₅, h₆, h₇⟩
    intro a
    rw [h₃]
    by_cases hab : a = b
    · subst hab; simp [Mem.count, Mem.setObj, ho]; omega
    · simp [Mem.count, Mem.setObj, hab, Ne.symm hab]

theorem ownersAt_content (h : ∀ base, m'.content base = m.content base) : ∀ a b, ownersAt m' a b = ownersAt m a b := by
  intro a b
  have := h (.obj b)
  simp only [Mem.content] at this
  simp only [ownersAt]
  have e : ∀ x : Option Obj, (x.map fun o => occ a o.val) = (x.map (·.val)).map (occ a) := by intro x; cases x <;> rfl
  rw [e, e, this]

theorem owners_content (h : ∀ base, m'.content base = m.content base) (hs : m'.size = m.size) (hp : m'.pending = m.pending) (a : Nat) :
    owners c m' a = owners c m a := by
  have h₁ : ownersIn c m' a = ownersIn c m a := by
    funext j; have := h (.var j); simp only [Mem.content] at this; simp [ownersIn, this]
  have h₂ : ownersAt m' a = ownersAt m a := by funext j; exact ownersAt_content h a j
  unfold owners
  rw [h₁, h₂, hs, hp]

/-- A new object, whose only owner is whoever has asked for it. -/
theorem alloc_effect (h : Counts c m fun a => extra a + occ a v) (hd : v.isData = true) :
    Counts c (m.alloc v).1 (fun a => extra a + occ a (.ref (m.alloc v).2)) ∧
      (∀ base w, m.content base = some w → (m.alloc v).1.content base = some w) ∧ (∀ a, a < m.size → (m.alloc v).1.heap a = m.heap a) ∧
      (m.alloc v).1.heap m.size = some ⟨1, v⟩ := by
  have hn := h.fresh m.size (Nat.le_refl _)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Mem.alloc, Mem.setObj] at ha ⊢
    rw [if_neg (by omega)]; exact h.fresh a (by omega)
  · intro a
    have hc := h.count a
    have hsum : sum (m.size + 1) (ownersAt (m.alloc v).1 a) = sum m.size (ownersAt m a) + occ a v := by
      simp only [sum]
      rw [sum_congr (g := ownersAt m a) (by intro i hi; simp [ownersAt, Mem.alloc, Mem.setObj, show i ≠ m.size by omega])]
      simp [ownersAt, Mem.alloc, Mem.setObj]
    have ho : owners c (m.alloc v).1 a = owners c m a + occ a v := by
      have : ownersIn c (m.alloc v).1 a = ownersIn c m a := rfl
      unfold owners
      rw [this, show (m.alloc v).1.size = m.size + 1 from rfl, hsum, show (m.alloc v).1.pending = m.pending from rfl]
      omega
    rw [ho]
    by_cases ha : a = m.size
    · subst ha
      have : m.count m.size = 0 := by simp [Mem.count, hn]
      simp [Mem.count, Mem.alloc, Mem.setObj, occ]
      omega
    · have : (m.alloc v).1.count a = m.count a := by simp [Mem.count, Mem.alloc, Mem.setObj, ha]
      rw [this, hc]
      simp [occ, Mem.alloc, ha]
      omega
  · intro a o ho
    by_cases ha : a = m.size
    · subst ha; simp [Mem.alloc, Mem.setObj] at ho; subst ho; exact hd
    · exact h.data a o (by simpa [Mem.alloc, Mem.setObj, ha] using ho)
  · intro base w hw
    cases base with
    | var j => exact hw
    | obj j =>
      have : j ≠ m.size := by intro e; subst e; simp [Mem.content, hn] at hw
      simpa [Mem.content, Mem.alloc, Mem.setObj, this] using hw
  · intro a ha; simp [Mem.alloc, Mem.setObj, show a ≠ m.size by omega]
  · simp [Mem.alloc, Mem.setObj]

theorem owners_pending (l : List Nat) (a : Nat) :
    owners c (m.setPending l) a + m.pending.count a = owners c m a + l.count a := by
  show sum _ (ownersIn c m a) + sum m.size (ownersAt m a) + l.count a + _ = _
  unfold owners
  omega

/-- Counting one that has given up. -/
theorem settle_effect (h : Counts c m extra) {b : Nat} {rest : List Nat} (hp : m.pending = b :: rest) :
    ∃ m', m.settle = .ok m' ∧ Counts c m' extra ∧ m'.loc = m.loc ∧
      (∀ id p l v, c.isRoot id → At m (home id) p l v → At m' (home id) p l v) ∧
      (∀ a, a ≠ b → m'.count a = m.count a) := by
  have hcb := h.count b
  have hpos : 1 ≤ m.pending.count b := by rw [hp]; simp
  have hown : m.pending.count b ≤ owners c m b := by unfold owners; omega
  obtain ⟨o, ho⟩ := h.there (a := b) (by omega)
  have hbs := h.inside ho
  have hob : m.count b = o.count := by simp [Mem.count, ho]
  by_cases hle : o.count ≤ 1
  · refine ⟨(m.setObj b none).setPending (o.val.refs ++ rest), by simp [Mem.settle, hp, ho, hle, pure, Except.pure], ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩
    · intro a ha
      have ha' : m.size ≤ a := ha
      simp only [Mem.setObj, Mem.setPending]; split
      · rfl
      · exact h.fresh a ha'
    · intro a
      have h₁ := owners_obj (c := c) (o := none) hbs a
      simp [ho] at h₁
      have h₂ := owners_pending (c := c) (m := m.setObj b none) (o.val.refs ++ rest) a
      rw [List.count_append, occ_refs, show (m.setObj b none).pending = m.pending from rfl] at h₂
      have hc := h.count a
      by_cases hab : a = b
      · subst hab
        have h₃ : m.pending.count a = rest.count a + 1 := by rw [hp]; simp
        have : ((m.setObj a none).setPending (o.val.refs ++ rest) : Mem).count a = 0 := by simp [Mem.count, Mem.setObj, Mem.setPending]
        rw [this]
        omega
      · have h₃ : m.pending.count a = rest.count a := by rw [hp]; simp [Ne.symm hab]
        have : ((m.setObj b none).setPending (o.val.refs ++ rest) : Mem).count a = m.count a := by simp [Mem.count, Mem.setObj, Mem.setPending, hab]
        rw [this]
        omega
    · intro a o' ho'
      by_cases hab : a = b
      · subst hab; simp [Mem.setObj, Mem.setPending] at ho'
      · exact h.data a o' (by simpa [Mem.setObj, Mem.setPending, hab] using ho')
    · -- Nobody else has it, so no path leads there.
      intro id p l v hid hv
      refine hv.keep (fun base => IsRoot c m base ∧ base ≠ .obj b) ?_ ?_ ⟨hid, by simp⟩
      · intro base w hb hw
        cases base with
        | var j => exact hw
        | obj j =>
          have : j ≠ b := by intro e; exact hb.2 (by rw [e])
          simpa [Mem.content, Mem.setObj, Mem.setPending, this] using hw
      · intro l a hl hr
        obtain ⟨w, hw, hg⟩ := at_ok hr
        have h₁ := ownersOf_le' hl.1 hw a
        have h₂ : 1 ≤ occ a w := by have := occ_get hg a; simpa [occ] using this
        have hc := h.count a
        constructor
        · obtain ⟨p, hp⟩ := h.there (a := a) (by omega)
          exact h.inside hp
        · intro e; cases e; omega
    · intro a ha; simp [Mem.count, Mem.setObj, Mem.setPending, ha]
  · refine ⟨(m.setObj b (some { o with count := o.count - 1 })).setPending rest, by simp [Mem.settle, hp, ho, hle, pure, Except.pure], ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩
    · intro a ha
      have : a ≠ b := by intro e; subst e; have : m.size ≤ a := ha; omega
      simp only [Mem.setObj, Mem.setPending]; rw [if_neg this]; exact h.fresh a ha
    · intro a
      have hsame : ∀ x, ownersAt (m.setObj b (some { o with count := o.count - 1 })) a x = ownersAt m a x := by
        intro x; by_cases hx : x = b
        · subst hx; simp [ownersAt, Mem.setObj, ho]
        · simp [ownersAt, Mem.setObj, hx]
      have h₂ := owners_pending (c := c) (m := m.setObj b (some { o with count := o.count - 1 })) rest a
      have h₄ : owners c (m.setObj b (some { o with count := o.count - 1 })) a = owners c m a := by
        show sum _ (ownersIn c m a) + sum m.size (ownersAt (m.setObj b (some { o with count := o.count - 1 })) a) + _ = _
        rw [funext hsame]; rfl
      rw [h₄, show (m.setObj b (some { o with count := o.count - 1 })).pending = m.pending from rfl] at h₂
      have hc := h.count a
      by_cases hab : a = b
      · subst hab
        have h₃ : m.pending.count a = rest.count a + 1 := by rw [hp]; simp
        have : ((m.setObj a (some { o with count := o.count - 1 })).setPending rest : Mem).count a = o.count - 1 := by simp [Mem.count, Mem.setObj, Mem.setPending]
        rw [this]; omega
      · have h₃ : m.pending.count a = rest.count a := by rw [hp]; simp [Ne.symm hab]
        have : ((m.setObj b (some { o with count := o.count - 1 })).setPending rest : Mem).count a = m.count a := by simp [Mem.count, Mem.setObj, Mem.setPending, hab]
        rw [this]; omega
    · intro a o' ho'
      by_cases hab : a = b
      · subst hab; simp [Mem.setObj, Mem.setPending] at ho'; subst ho'; exact h.data a o ho
      · exact h.data a o' (by simpa [Mem.setObj, Mem.setPending, hab] using ho')
    · intro id p l v _ hv
      refine hv.more ?_
      intro base w hw
      cases base with
      | var j => exact hw
      | obj j => by_cases hj : j = b
                 · subst hj; simpa [Mem.content, Mem.setObj, Mem.setPending, ho] using hw
                 · simpa [Mem.content, Mem.setObj, Mem.setPending, hj] using hw
    · intro a ha; simp [Mem.count, Mem.setObj, Mem.setPending, ha]

end Mir
