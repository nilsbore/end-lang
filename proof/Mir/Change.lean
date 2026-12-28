import Mir.Sound

/-!
What respects everything of interest: a change at a free way, more owners of what nobody relies on, and something new on the heap.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat} {I : Interest}

/-- `Sole` holds in another memory, if it still has the same pointers on the way, and those objects still have one owner. -/
theorem Sole.keep {id : Nat} {p : List Step} (h : Sole m ⟨id, p⟩)
    (hk : ∀ q r b, p ++ [.inside] = q ++ .inside :: r → Holds m (home id) q (.ref b) → m.count b = 1 →
      Holds m' (home id) q (.ref b) ∧ m'.count b = 1) : Sole m' ⟨id, p⟩ := by
  obtain ⟨⟨a, ha⟩, h₂⟩ := h
  refine ⟨⟨a, (hk p [] a rfl ha (h₂ p [] a rfl ha)).1⟩, ?_⟩
  intro q r b e hb
  -- The path goes through the same pointers in both.
  have : ∃ b', Holds m (home id) q (.ref b') := by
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
        cases hl : m.follow false (home id) q with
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
            | num | tag | code | addr | view | nil | cons => cases hf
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

theorem follow_same {id : Nat} {p : List Step} (ha : ∀ q r b, p = q ++ .inside :: r → Holds m (home id) q (.ref b) → m.count b = 1) :
    m.follow true (home id) p = m.follow false (home id) p := by
  have key : ∀ (p₂ p₁ : List Step) (l₁ : Loc), p = p₁ ++ p₂ → m.follow false (home id) p₁ = .ok l₁ →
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
          | num | tag | code | addr | view | nil | cons => rfl
      | value | part | element => rfl
  exact key p [] _ rfl rfl

theorem follow_sole {id : Nat} {p : List Step} {l : Loc} (hf : m.follow false (home id) p = .ok l)
    (ha : ∀ q r b, p = q ++ .inside :: r → Holds m (home id) q (.ref b) → m.count b = 1) : m.follow true (home id) p = .ok l := by
  rw [follow_same ha, hf]

theorem Sole.follow {id : Nat} {p : List Step} (h : Sole m ⟨id, p⟩) : ∃ l a, m.follow true (home id) p = .ok l ∧ m.at? l = .ok (.ref a) := by
  obtain ⟨⟨a, l, hf, hv⟩, h₂⟩ := h
  exact ⟨l, a, follow_sole hf fun q r b e => h₂ q (r ++ [.inside]) b (by simp [e]), hv⟩

/-- What is before a pointer on the way to `p` is alone as well. -/
theorem Sole.before {id : Nat} {p q r : List Step} (h : Sole m ⟨id, p⟩) (e : p ++ [.inside] = q ++ .inside :: r) {b : Nat}
    (hb : Holds m (home id) q (.ref b)) : Sole m ⟨id, q⟩ := by
  refine ⟨⟨b, hb⟩, fun q' r' b' e' hb' => ?_⟩
  refine h.2 q' (r' ++ r) b' ?_ hb'
  have : p ++ [Step.inside] = (q ++ [.inside]) ++ r := by simp [e]
  rw [this, e']; simp

/-- Only what `p` is a part of has a pointer to something that is alone on the way to `p`. -/
theorem sole_apart (h : Counts c m extra) {i j : Nat} (hi : c.isRoot i) (hj : c.isRoot j) {p q : List Step} (hs : Sole m ⟨i, p⟩)
    {b : Nat} {q₁ r : List Step} (e : p ++ [.inside] = q₁ ++ .inside :: r) (hb : Holds m (home i) q₁ (.ref b))
    {v : V} (hq : Holds m (home j) q v) (ho : 0 < occ b v) : i = j ∧ q <+: q₁ := by
  have hc := hs.2 q₁ r b e hb
  obtain ⟨l₁, a, hf₁, hv₁⟩ := (hs.before e hb).follow
  have hab : a = b := by
    have := (show Holds m (home i) q₁ (.ref a) from ⟨l₁, follow_weaken hf₁, hv₁⟩).unique hb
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

/-- There is nothing in the number of a case. -/
theorem tag_end {id : Nat} {q r : List Step} {x : Step} {t : Int} {w : V} (hr : simple (x :: r)) (h₁ : Holds m (home id) q (.tag t)) (h₂ : Holds m (home id) (q ++ x :: r) w) : False := by
  obtain ⟨l, hf, hv⟩ := h₁
  obtain ⟨l', hf', hw⟩ := h₂
  rw [follow_append, hf] at hf'
  simp only [Except.bind] at hf'
  obtain ⟨y, hy, hg⟩ := at_ok hv
  have none_ : ∀ n ks u, m.at? ⟨l.base, l.path ++ n :: ks⟩ ≠ .ok u := by
    intro n ks u hu
    obtain ⟨x, hx, hg'⟩ := at_ok hu
    dsimp only at hx hg'
    rw [hx] at hy; cases hy
    simp [get_append, hg, V.get, V.field] at hg'
  rcases hr x (by simp) with rfl | ⟨n, rfl⟩
  · obtain ⟨a, ha, _⟩ := follow_inside hf'
    rw [hv] at ha; cases ha
  · have key : ∀ (r : List Step) (ks : List Nat), simple r → m.follow false ⟨l.base, l.path ++ n :: ks⟩ r = .ok l' → False := by
      intro r
      induction r with
      | nil => intro ks _ h; simp [Mem.follow, pure, Except.pure] at h; subst h; exact none_ _ _ _ hw
      | cons s r ih =>
        intro ks hs h
        rcases hs s (by simp) with rfl | ⟨j, rfl⟩
        · obtain ⟨a, ha, _⟩ := follow_inside h; exact none_ _ _ _ ha
        · simp only [Mem.follow] at h; exact ih (ks ++ [j]) (fun x hx => hs x (by simp [hx])) (by simpa using h)
    exact key r [] (fun x hx => hr x (by simp [hx])) (by simpa [Mem.follow] using hf')

/-- Everything of interest is in variables that somebody owns. -/
structure Interest.On (I : Interest) (isRoot : Nat → Prop) : Prop where
  root : ∀ i, I.isVar i → (I.root i = true ↔ isRoot i)
  alone : ∀ w, I.alone w → isRoot w.root
  tag : ∀ w, I.tag w → isRoot w.root
  still : ∀ w, I.still w → isRoot w.root
  way : ∀ w, I.way w → isRoot w.root

/-- The way to a place only depends on the pointers on it. -/
theorem follow_refs {alone : Bool} {o l : Loc} {p : List Step} (hf : m.follow alone o p = .ok l)
    (hh : ∀ q r b, p = q ++ .inside :: r → Holds m o q (.ref b) → Holds m' o q (.ref b) ∧ (m.count b = 1 → m'.count b = 1)) : m'.follow alone o p = .ok l := by
  induction hn : p.length generalizing p l alone with
  | zero => have : p = [] := List.length_eq_zero_iff.mp hn
            subst this; exact hf
  | succ n ih =>
    obtain ⟨q, st, rfl⟩ : ∃ q st, p = q ++ [st] := by
      rcases List.eq_nil_or_concat p with rfl | ⟨q, st, rfl⟩
      · simp at hn
      · exact ⟨q, st, by simp⟩
    rw [follow_append] at hf ⊢
    cases hq : m.follow alone o q with
    | error e => rw [hq] at hf; cases hf
    | ok l' =>
      rw [ih hq (fun q' r b e => hh q' (r ++ [st]) b (by simp [e])) (by simpa using hn)]
      rw [hq] at hf
      simp only [Except.bind] at hf ⊢
      cases st with
      | field k => exact hf
      | inside =>
        simp only [Mem.follow, bind, Except.bind] at hf ⊢
        cases hv : m.at? l' with
        | error e => rw [hv] at hf; cases hf
        | ok v =>
          rw [hv] at hf
          cases v with
          | ref b =>
            have hq' : m.follow false o q = .ok l' := by cases alone with | false => exact hq | true => exact follow_weaken hq
            have hthere := ih (alone := false) hq' (fun q' r b e => hh q' (r ++ [.inside]) b (by simp [e])) (by simpa using hn)
            obtain ⟨⟨l'', h₁, h₂⟩, h₃⟩ := hh q [] b rfl ⟨l', hq', hv⟩
            rw [hthere] at h₁; cases h₁
            rw [h₂]
            dsimp only at hf ⊢
            split at hf
            · cases hf
            · rename_i hc
              rw [if_neg]
              · exact hf
              · cases alone with
                | false => simp
                | true =>
                  simp only [Bool.true_and, decide_eq_true_eq, Classical.not_not] at hc ⊢
                  exact h₃ hc
          | num | tag | code | addr | view | nil | cons => cases hf
      | value | part | element => cases hf

/-- On the way to something that can be changed, there is one owner each. -/
theorem follow_counts {o : Loc} {p : List Step} {l : Loc} (hf : m.follow true o p = .ok l) :
    ∀ q r b, p = q ++ .inside :: r → Holds m o q (.ref b) → m.count b = 1 := by
  rintro q r b rfl ⟨l', h₁, h₂⟩
  rw [follow_append] at hf
  cases hq : m.follow true o q with
  | error e => rw [hq] at hf; cases hf
  | ok l'' =>
    have := follow_weaken hq; rw [h₁] at this; cases this
    rw [hq] at hf
    simp only [Except.bind, Mem.follow, bind, h₂] at hf
    split at hf
    · cases hf
    · rename_i hn; simpa using hn

theorem way_sole {i : Nat} {q r : List Step} {b : Nat} {l : Loc} (hf : m.follow true (home i) (q ++ .inside :: r) = .ok l) (hb : Holds m (home i) q (.ref b)) : Sole m ⟨i, q⟩ := by
  refine ⟨⟨b, hb⟩, fun q' r' b' e hb' => ?_⟩
  refine follow_counts hf q' (r' ++ r) b' ?_ hb'
  have : q ++ .inside :: r = (q ++ [.inside]) ++ r := by simp
  rw [this, e]; simp

/-- Everything is where it was, and what somebody relies on to have one owner still has. -/
theorem respects_more (hI : I.On c.isRoot) (hloc : m'.loc = m.loc) (hat : ∀ i p l v, c.isRoot i → At m (home i) p l v → At m' (home i) p l v)
    (halone : ∀ w, I.alone w → Sole m w → ∀ q r b, w.path ++ [.inside] = q ++ .inside :: r → Holds m (home w.root) q (.ref b) → m'.count b = 1)
    (hway : ∀ w l, I.way w → m.follow true (home w.root) w.path = .ok l → ∀ q r b, w.path = q ++ .inside :: r → Holds m (home w.root) q (.ref b) → m'.count b = 1) :
    Respects I m m' where
  none_ i _ h := by rw [hloc]; exact h
  loc i _ _ := by rw [hloc]
  some_ i _ := by rw [hloc]
  data i v _ _ h hd := ⟨v, by rw [hloc]; exact h, hd⟩
  bits i v _ _ h hd := ⟨v, by rw [hloc]; exact h, hd⟩
  still w e v hw h := by obtain ⟨l, hl⟩ := h; exact ⟨l, hat _ _ _ _ (hI.still w hw) hl⟩
  way w l v hw hf hv hd ht := by
    have hr := hI.way w hw
    refine ⟨follow_refs hf fun q r b e hb => ⟨?_, fun _ => hway w l hw hf q r b e hb⟩, v, (hat _ _ _ _ hr ⟨follow_weaken hf, hv⟩).2, hd, ht⟩
    obtain ⟨l', hl'⟩ := hb; exact ⟨l', hat _ _ _ _ hr hl'⟩
  alone w hw h := by
    refine Sole.keep (id := w.root) (p := w.path) h fun q r b e hb _ => ⟨?_, halone w hw h q r b e hb⟩
    obtain ⟨l', hl'⟩ := hb; exact ⟨l', hat _ _ _ _ (hI.alone w hw) hl'⟩
  tag w t hw h := by obtain ⟨l, hl⟩ := h; exact ⟨l, hat _ _ _ _ (hI.tag w hw) hl⟩

theorem fields_inj {a b : List Nat} (h : fields a <+: fields b) : a <+: b := by
  induction a generalizing b with
  | nil => exact List.nil_prefix
  | cons n a ih =>
    cases b with
    | nil => simp [fields] at h
    | cons k b =>
      simp only [fields, List.map_cons, List.cons_prefix_cons, Step.field.injEq] at h ⊢
      exact ⟨h.1, ih h.2⟩

theorem get_prefix_set {v x new : V} {p r : List Nat} (h : v.get p = some x) : (v.set (p ++ r) new).get p = some (x.set r new) := by
  induction p generalizing v with
  | nil => simp [V.get] at h; subst h; rfl
  | cons n p ih =>
    simp only [V.get, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, h⟩ := h
    simp only [List.cons_append, V.set, hy, V.get]
    rw [field_setField hy]; exact ih h

theorem noTag_set {v new : V} {r : List Nat} (h : NoTag v) (hn : NoTag new) : NoTag (v.set r new) := by
  cases r with
  | nil => exact hn
  | cons n r =>
    simp only [V.set]
    split
    · cases v with
      | cons a b => cases n <;> (intro t; simp [V.setField])
      | _ => simpa [V.setField] using h
    · exact h

/-- **A change at a free way respects everything of interest.** -/
theorem change_respects (h : Counts c m extra) (hI : I.On c.isRoot) {w : Way} (hfree : I.Free w) (hw : c.isRoot w.root) {loc : Loc}
    (hf : m.follow true (home w.root) w.path = .ok loc) {old new : V} (hold : m.at? loc = .ok old) (hnt : NoTag old) (hd : new.isData = true) (hnt' : NoTag new)
    (hbits : I.bits w.root → new.isBits = true) (hc : Changed m m' loc new) (hcount : ∀ a, m'.count a = m.count a)
    (hother : ∀ i, loc.base ≠ .var i → m'.loc i = m.loc i) (hsome : ∀ i, (m'.loc i).isSome = (m.loc i).isSome) : Respects I m m' := by
  have hroot := root_of_follow h hw hf hold
  -- Pointers that are not in what changes.
  have refs : ∀ {i q b}, c.isRoot i → Holds m (home i) q (.ref b) → ¬ w.le ⟨i, q⟩ → Holds m' (home i) q (.ref b) := by
    rintro i q b hi ⟨l, hl, hv⟩ hn
    by_cases hir : w.root = i
    · subst hir
      by_cases hpre : q <+: w.path
      · obtain ⟨r, hr⟩ := hpre
        cases r with
        | nil => simp at hr; exact absurd ⟨rfl, by rw [hr]; exact List.prefix_refl _⟩ hn
        | cons st r =>
          have hst : st = .inside := by
            have hf' := follow_weaken hf
            rw [← hr, follow_append, hl] at hf'
            cases st with
            | inside => rfl
            | field n => exact (no_fields (base := l.base) (k := l.path) hv n [] r hf' hold).elim
            | value | part | element => cases hf'
          subst hst
          obtain ⟨h₁, h₂⟩ := follow_before h hw hf hc hl hv hr.symm
          exact ⟨l, h₁, h₂⟩
      · obtain ⟨h₁, h₂⟩ := follow_change h hw hw hf hc hold hl hv fun _ => ⟨hpre, fun hp => hn ⟨rfl, hp⟩⟩
        exact ⟨l, h₁, h₂⟩
    · obtain ⟨h₁, h₂⟩ := follow_change h hw hi hf hc hold hl hv fun h' => absurd h' hir
      exact ⟨l, h₁, h₂⟩
  have far : ∀ {i q l v}, c.isRoot i → At m (home i) q l v → Sep w ⟨i, q⟩ → At m' (home i) q l v := by
    intro i q l v hi hl hs
    refine follow_change h hw hi hf hc hold hl.1 hl.2 fun e => ?_
    subst e
    exact ⟨fun hp => hs.2 ⟨rfl, hp⟩, fun hp => hs.1 ⟨rfl, hp⟩⟩
  refine ⟨fun i _ hn => ?_, ?_, fun i _ => hsome i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hsome i; rw [hn] at this; cases hv : m'.loc i with
    | none => rfl
    | some v => rw [hv] at this; cases this
  · intro i hi hr
    refine hother i fun hb => ?_
    rw [hb] at hroot
    rw [(hI.root i hi).mpr hroot] at hr; cases hr
  · intro i v _ _ hv hdv
    by_cases hb : loc.base = .var i
    · have := hc.here v (by rw [hb]; exact hv)
      rw [hb] at this
      exact ⟨_, this, set_data hdv hd⟩
    · exact ⟨v, by rw [hother i hb]; exact hv, hdv⟩
  · intro i v _ hi hv hb'
    by_cases hb : loc.base = .var i
    · have hthis := hc.here v (by rw [hb]; exact hv)
      rw [hb] at hthis
      have hwi : w.root = i := by
        rcases follow_split hf with ⟨h₁, _⟩ | ⟨_, _, _, h₁, _⟩
        · rw [hb] at h₁; cases h₁; rfl
        · rw [hb] at h₁; cases h₁
      obtain ⟨h₁, h₂⟩ := isBits_spec (hbits (by rw [hwi]; exact hi))
      obtain ⟨h₃, h₄⟩ := isBits_spec hb'
      refine ⟨_, hthis, isBits_of (set_data h₃ h₁) fun a => ?_⟩
      obtain ⟨x, hx, hg⟩ := at_ok hold
      rw [hb] at hx; simp only [Mem.content, hv, Option.some.injEq] at hx; subst hx
      have := occ_set hg new a
      have := h₂ a; have := h₄ a
      omega
    · exact ⟨v, by rw [hother i hb]; exact hv, hb'⟩
  · rintro a e v ha ⟨l, hl⟩
    exact ⟨l, far (hI.still a ha) hl ((hfree.still a ha).mono (Way.le_refl w) (a.le_more e))⟩
  · intro a l v ha hfa hv hdv htv
    have hi := hI.way a ha
    have hrel := hfree.way a ha
    refine ⟨follow_refs hfa fun q r b e hb => ⟨refs hi hb fun hle => ?_, fun h' => by rw [hcount]; exact h'⟩, ?_⟩
    · have hqa : Way.le ⟨a.root, q⟩ a := ⟨rfl, by rw [e]; exact List.prefix_append _ _⟩
      rcases hrel with h₁ | h₁
      · have := (h₁.le_trans hle).2
        rw [e] at this
        have := this.length_le; simp at this; omega
      · exact h₁.1 (hle.le_trans hqa)
    · rcases hrel with h₁ | h₁
      · by_cases hb : l.base = loc.base
        · obtain ⟨_, way, e₁, e₂⟩ := same_way h hw hi hf (follow_weaken hfa) hb.symm
          have hpre : l.path <+: loc.path := by
            have := h₁.2
            rw [e₁, e₂, List.prefix_append_right_inj] at this
            exact fields_inj this
          obtain ⟨r, hr⟩ := hpre
          obtain ⟨x, hx, hg⟩ := at_ok hv
          rw [hb] at hx
          refine ⟨_, at_of (by rw [hb]; exact hc.here x hx) (by rw [← hr]; exact get_prefix_set hg), set_data hdv hd, noTag_set htv hnt'⟩
        · obtain ⟨x, hx, hg⟩ := at_ok hv
          exact ⟨v, at_of (by rw [hc.same _ hb]; exact hx) hg, hdv, htv⟩
      · exact ⟨v, (far hi ⟨follow_weaken hfa, hv⟩ h₁).2, hdv, htv⟩
  · intro a ha hs
    refine Sole.keep (id := a.root) (p := a.path) hs fun q r b e hb h' => ⟨refs (hI.alone a ha) hb fun hle => ?_, by rw [hcount]; exact h'⟩
    exact hfree.facts a (.inl ha) (hle.le_trans ⟨rfl, prefix_of_split e⟩)
  · rintro a t ha ⟨l, hl⟩
    refine ⟨l, far (hI.tag a ha) hl ⟨fun hle => ?_, fun hle => ?_⟩⟩
    · obtain ⟨hr, x, hx⟩ := hle
      rcases List.eq_nil_or_concat x with rfl | ⟨x, y, rfl⟩
      · simp only [List.append_nil] at hx
        rw [← hx, ← hr] at hl
        have := hl.1; rw [follow_weaken hf] at this; cases this
        have := hl.2; rw [hold] at this; cases this
        exact hnt t rfl
      · refine hfree.facts a (.inr ha) ⟨hr, ⟨x, ?_⟩⟩
        have : (w.path ++ x) ++ [y] = a.path ++ [.field 0] := by simpa using hx
        exact (List.append_inj' this rfl).1
    · obtain ⟨hr, x, hx⟩ := hle
      dsimp only at hr hx
      cases x with
      | nil =>
        simp only [List.append_nil] at hx
        rw [hx, hr] at hl
        have := hl.1; rw [follow_weaken hf] at this; cases this
        have := hl.2; rw [hold] at this; cases this
        exact hnt t rfl
      | cons y x =>
        have hsim : simple (y :: x) := by
          have : simple w.path := follow_simple hf
          intro z hz; exact this z (by rw [← hx]; exact List.mem_append_right _ hz)
        exact tag_end hsim ⟨l, hl⟩ ⟨loc, by rw [hx, hr]; exact follow_weaken hf, hold⟩

end Mir
