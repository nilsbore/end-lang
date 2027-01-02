import Mir.Statements

/-!
Changing what is in a place, and making sure before that nobody else has it.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

theorem setPending_at (l : List Nat) {o l' : Loc} {p : List Step} {v : V} : At (m.setPending l) o p l' v ↔ At m o p l' v := by
  have h : ∀ base, (m.setPending l).content base = m.content base := by intro base; cases base <;> rfl
  exact ⟨fun ha => ha.more fun b v hb => by rw [← h]; exact hb, fun ha => ha.more fun b v hb => by rw [h]; exact hb⟩

/-- An owner that somebody has given up is counted later. -/
theorem Inv.giveUp {v : V} (h : Inv c (fun a => extra a + occ a v) m s) : Inv c extra (m.setPending (v.refs ++ m.pending)) s := by
  refine h.counted (respects_more h.on rfl (fun _ _ _ _ _ hl => (setPending_at _).mpr hl) (fun w _ hs q r b e hb => hs.2 q r b e hb)
    fun w l _ hf q r b e hb => follow_counts hf q r b e hb) rfl ⟨h.counts.fresh, fun a => ?_, h.counts.data⟩
  have h₁ := owners_pending (c := c) (m := m) (v.refs ++ m.pending) a
  have h₂ := h.counts.count a
  rw [List.count_append, occ_refs] at h₁
  show m.count a = _
  omega

/-- To count an owner that was given up earlier. -/
theorem settle_sound (h : Inv c extra m s) : (∀ e, m.settle = .error e → e ≠ .memory) ∧ ∀ m', m.settle = .ok m' → Inv c extra m' s ∧ Respects (c.interest m s) m m' := by
  cases hp : m.pending with
  | nil =>
    have : m.settle = .ok m := by simp [Mem.settle, hp, pure, Except.pure]
    rw [this]; exact ⟨nofun, fun m' h' => by cases h'; exact ⟨h, Respects.refl _ _⟩⟩
  | cons b rest =>
    obtain ⟨m', h₁, h₂, h₃, h₄, h₅⟩ := settle_effect h.counts hp
    rw [h₁]
    refine ⟨nofun, fun m'' h' => ?_⟩
    cases h'
    -- What somebody else has given up as well has more than one owner.
    have two : ∀ {i q a}, c.isRoot i → Holds m (home i) q (.ref a) → m.count a = 1 → m'.count a = 1 := by
      intro i q a hi hh hone
      rw [h₅ a ?_]; exact hone
      rintro rfl
      obtain ⟨l, hf, hv⟩ := hh
      obtain ⟨w, hw, hg⟩ := at_ok hv
      have e₁ := ownersOf_le' (root_of_follow h.counts hi hf hv) hw a
      have e₂ : 1 ≤ occ a w := by have := occ_get hg a; simpa [occ] using this
      have e₃ : 1 ≤ m.pending.count a := by rw [hp]; simp
      have := h.counts.count a
      omega
    have hr : Respects (c.interest m s) m m' := respects_more h.on h₃ (fun i p l v hi hl => h₄ i p l v hi hl)
      (fun w hw hs q r a e hb => two (h.on.alone w hw) hb (hs.2 q r a e hb)) fun w l hw hf q r a e hb => two (h.on.way w hw) hb (follow_counts hf q r a e hb)
    exact ⟨h.counted hr h₃ h₂, hr⟩

theorem release_sound (h : Inv c extra m s) {id : Nat} (n : Nat → Int) (hc : Mir.op c s (.release id) = .ok s') :
    (∀ e, m.op c n (.release id) = .error e → e ≠ .memory) ∧ ∀ m', m.op c n (.release id) = .ok m' → Inv c extra m' s' := by
  obtain ⟨hn, h₁⟩ := ok_if hc
  obtain ⟨_, _, h₁⟩ := ok_bind h₁
  obtain ⟨_, _, h₁⟩ := ok_bind h₁
  cases ok_pure h₁
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, ne_eq, Classical.not_not, Bool.not_eq_false, List.contains_iff_mem] at hn
  obtain ⟨v, hv⟩ := h.some_ id hn.2
  simp only [Mem.op, hv]
  refine ⟨nofun, fun m' h' => ?_⟩
  cases run_pure h'
  exact (h.gone hn.2 hn.1 hv).giveUp

theorem noTag_iff {v : V} : v.isTag = false ↔ NoTag v := by cases v <;> simp [V.isTag, NoTag]

/-- Only bits go where nobody can count anything. -/
theorem Spots.bits (h : Inv₀ c extra m s) {place : Place} {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p) :
    (c.interest m s).bits b.root → m.isBitsAt c place = true := by
  intro hb
  simp only [Mem.isBitsAt, hs.root, Option.any_some]
  rcases hs.starts with hkx | ⟨hp, u, a, hu, ha, hpt⟩
  · rw [not_pointer hkx]
    rcases hb with ⟨_, hb⟩ | ⟨_, _, hb⟩
    · simp only [Site.slot] at hb; omega
    · simpa [Site.slot] using hb
  · obtain ⟨w, ho⟩ := h.opens x u a hs.usable hu ha
    cases ho.points.unique h.counts hpt
    obtain ⟨base, k, fl, hu'⟩ := h.pointer x hs.usable hp
    rw [hu] at hu'; cases hu'
    simp only [V.addrs, List.mem_singleton] at ha; subst ha
    rw [hp, hu]
    exact ho.bits (hb.imp (fun h => h) fun ⟨h₁, _, h₂⟩ => ⟨h₁, h₂⟩)

theorem put_dead {id : Nat} (h : (m'.loc id).isSome = (m.loc id).isSome) (hn : m.loc id = none) : m'.loc id = none := by
  rw [hn] at h; cases hv : m'.loc id with
  | none => rfl
  | some v => rw [hv] at h; cases h

theorem replace_sound (h : Inv c extra m s) {place : Place} {o : Operand} (n : Nat → Int) (hc : Mir.op c s (.replace place o) = .ok s') :
    (∀ e, m.op c n (.replace place o) = .error e → e ≠ .memory) ∧ ∀ m', m.op c n (.replace place o) = .ok m' → Inv c extra m' s' := by
  obtain ⟨⟨s₁, ty, loans⟩, h₁, h₂⟩ := ok_bind hc
  obtain ⟨ty', hw, h₃⟩ := ok_bind h₂
  obtain ⟨_, _, h₄⟩ := ok_bind h₃
  obtain ⟨hl, h₅⟩ := ok_if h₄
  obtain ⟨hcar, h₆⟩ := ok_if h₅
  have hl : loans = [] := by simpa using hl
  subst hl
  obtain ⟨he, hok⟩ := operand_sound h (n 0) h₁
  obtain ⟨hless, hclear, husable⟩ := change_ok h₆
  -- Everything after the new value is there.
  have key : ∀ m₁ new, m.operand c (n 0) o = .ok (m₁, new) → ∀ r, (do
      let loc ← m₁.locate c true place
      let old ← m₁.at? loc
      need (!new.isTag && !old.isTag) .types
      fits (m₁.isBitsAt c place) new
      let m ← m₁.put loc new
      pure (m.setPending (old.refs ++ m.pending)) : Run Mem) = r → (∀ e, r = .error e → e ≠ .memory) ∧ ∀ m', r = .ok m' → Inv c extra m' s' := by
    intro m₁ new hnew r hr
    obtain ⟨hI, _, hd, _⟩ := hok m₁ new hnew
    obtain ⟨x, b, hroot, hu, hs, hbr, _, hlerr, hlok⟩ := write_sound hI.toInv₀ hw
    have hI' := hI.less hless
    have rest : ∀ loc old, m₁.locate c true place = .ok loc → m₁.at? loc = .ok old → new.isTag = false → old.isTag = false → (m₁.isBitsAt c place = true → new.isBits = true) →
        ∃ m₂, m₁.put loc new = .ok m₂ ∧ Inv c extra (m₂.setPending (old.refs ++ m₂.pending)) s' := by
      intro loc old hloc hold ht₁ ht₂ hbits
      obtain ⟨_, _, p, hfit, hf⟩ := hlok loc hloc
      have hspots : Spots c m₁ s' place x b p := ⟨⟨hroot, hs, hfit⟩, husable x (mentions_root hroot),
        fun hp v hv => hI'.toInv₀.is_data hroot (hless.carries (by simpa using hcar)) (write_lent hw) (husable x (mentions_root hroot)) hp hv⟩
      obtain ⟨m₂, hput, hchanged, howners, hcount, hsize, hpend, hfresh, hother, hsome⟩ :=
        put_effect (c := c) (new := new) hI.counts.fresh (root_of_follow hI.counts (p := b.path ++ p) hbr hf hold) hold
      have hresp := change_respects hI.counts hI'.toInv₀.on (hspots.free hI'.toInv₀ hclear) (w := b.more p) hbr hf hold (noTag_iff.mp ht₂) hd (noTag_iff.mp ht₁)
        (fun hb => hbits (hspots.bits hI'.toInv₀ hb)) hchanged hcount hother hsome
      refine ⟨m₂, hput, Inv.giveUp ?_⟩
      refine hI'.respected hresp ⟨fun a ha => hfresh a (by omega), fun a => ?_, fun a o' ho' => ?_⟩
      · have := howners a; have := hI.counts.count a; rw [hcount]; omega
      · -- Only data was put into an object.
        by_cases hb : loc.base = .obj a
        · obtain ⟨y, hy, _⟩ := at_ok hold
          have h₁ := hchanged.here y hy
          rw [hb] at hy h₁
          simp only [Mem.content, ho', Option.map_some, Option.some.injEq] at h₁
          simp only [Mem.content, Option.map_eq_some_iff] at hy
          obtain ⟨o₀, ho₀, rfl⟩ := hy
          rw [h₁]; exact set_data (hI.counts.data a o₀ ho₀) hd
        · have h₁ := hchanged.same (.obj a) (Ne.symm hb)
          simp only [Mem.content, ho', Option.map_some] at h₁
          obtain ⟨o₀, ho₀, h₂⟩ := Option.map_eq_some_iff.mp h₁.symm
          rw [← h₂]; exact hI.counts.data a o₀ ho₀
    subst hr
    constructor
    · intro e h'
      rcases run_error h' with h' | ⟨loc, hloc, h'⟩
      · exact hlerr e h'
      · rcases run_error h' with h' | ⟨old, hold, h'⟩
        · rintro rfl; exact at_fine (hlok loc hloc).2.1 h'
        · rcases run_error h' with h' | ⟨_, ht, h'⟩
          · rw [(need_error h').2]; nofun
          · have ht := need_ok ht
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
            rcases run_error h' with h' | ⟨_, hb, h'⟩
            · exact fits_error h'
            · obtain ⟨m₂, hput, _⟩ := rest loc old hloc hold ht.1 ht.2 (fits_ok hb)
              rcases run_error h' with h' | ⟨_, _, h'⟩
              · rw [hput] at h'; cases h'
              · exact (run_no_error h').elim
    · intro m' h'
      obtain ⟨loc, hloc, h'⟩ := run_ok h'
      obtain ⟨old, hold, h'⟩ := run_ok h'
      obtain ⟨_, ht, h'⟩ := run_ok h'
      obtain ⟨_, hb, h'⟩ := run_ok h'
      have ht := need_ok ht
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
      obtain ⟨m₂, hput, hdone⟩ := rest loc old hloc hold ht.1 ht.2 (fits_ok hb)
      obtain ⟨_, h₁, h'⟩ := run_ok h'
      rw [hput] at h₁; cases h₁; cases run_pure h'; exact hdone
  constructor
  · intro e h'
    rcases run_error h' with h' | ⟨⟨m₁, new⟩, hnew, h'⟩
    · exact he e h'
    · exact (key m₁ new hnew _ rfl).1 e h'
  · intro m' h'
    obtain ⟨⟨m₁, new⟩, hnew, h'⟩ := run_ok h'
    exact (key m₁ new hnew _ rfl).2 m' h'


theorem follow_fields (m : Mem) (alone : Bool) (loc : Loc) (k : List Nat) :
    m.follow alone loc (fields k) = .ok ⟨loc.base, loc.path ++ k⟩ := by
  induction k generalizing loc with
  | nil => simp [fields, Mem.follow, pure, Except.pure]
  | cons n k ih =>
    show m.follow alone ⟨loc.base, loc.path ++ [n]⟩ (fields k) = _
    rw [ih]; simp

/-- The way to a place that has changed is still the same. -/
theorem still_way (h : Counts c m extra) {id : Nat} (hid : c.isRoot id) {p : List Step} {loc : Loc} {old new : V}
    (hf : m.follow true (home id) p = .ok loc) (hv : m.at? loc = .ok old) (hc : Changed m m' loc new) : Holds m' (home id) p new := by
  refine ⟨loc, ?_, ?_⟩
  · rcases follow_split hf with ⟨h₁, h₂⟩ | ⟨q, a, before, h₁, h₂, h₃, h₄, _⟩
    · rw [h₂, follow_fields]; cases loc; simp at h₁ ⊢; exact h₁.symm
    · obtain ⟨e₁, e₂⟩ := follow_before h hid hf hc (follow_weaken h₃) h₄ h₂
      rw [h₂, follow_append, e₁]
      simp only [Except.bind, Mem.follow, bind, e₂, Bool.false_and, Bool.false_eq_true, if_false]
      rw [follow_fields]; cases loc; simp at h₁ ⊢; exact h₁.symm
  · obtain ⟨w, hw, hg⟩ := at_ok hv
    exact at_of (hc.here w hw) (get_set hg new)

/-- After a pointer was replaced by one to a copy, what was behind it is found in the copy. -/
theorem behind_copy (h : Counts c m extra) {id : Nat} (hid : c.isRoot id) {p r : List Step} {loc : Loc} {a b : Nat} {val w : V}
    (hf : m.follow true (home id) p = .ok loc) (hv : m.at? loc = .ok (.ref a)) (ha : m.content (.obj a) = some val)
    (hb : m.content (.obj b) = some val) (hne : loc.base ≠ .obj b) (hc : Changed m m' loc (.ref b))
    (hw : Holds m (home id) (p ++ .inside :: r) w) : Holds m' (home id) (p ++ .inside :: r) w := by
  obtain ⟨l, hl, hlv⟩ := hw
  have hsplit : ∀ (n : Mem) (q : List Step) (l₀ : Loc) (d : Nat), n.follow false (home id) p = .ok l₀ → n.at? l₀ = .ok (.ref d) →
      n.follow false (home id) (p ++ .inside :: q) = n.follow false ⟨.obj d, []⟩ q := by
    intro n q l₀ d h₁ h₂
    rw [follow_append, h₁]
    simp [Except.bind, Mem.follow, bind, h₂]
  -- Nothing behind the pointer leads back to where that is.
  have away : ∀ (r₁ : List Step) (l₁ : Loc), m.follow false ⟨.obj a, []⟩ r₁ = .ok l₁ → l₁.base ≠ loc.base := by
    intro r₁ l₁ h₁ hbase
    have h₂ : m.follow false (home id) (p ++ .inside :: r₁) = .ok l₁ := by rw [hsplit m r₁ loc a (follow_weaken hf) hv]; exact h₁
    obtain ⟨_, way, e₁, e₂⟩ := same_way h hid hid hf h₂ hbase.symm
    rw [e₁, List.append_assoc, List.append_cancel_left_eq] at e₂
    have : Step.inside ∈ fields l₁.path := by rw [← e₂]; simp
    simp [fields] at this
  rw [hsplit m r loc a (follow_weaken hf) hv] at hl
  obtain ⟨loc', hf', hv'⟩ := still_way h hid hf hv hc
  -- As long as there are only fields, both paths are in the two copies. After the next pointer, they are the same.
  have later : ∀ (r₂ r₁ : List Step) (l₁ : Loc), m.follow false ⟨.obj a, []⟩ r₁ = .ok l₁ → m.follow false l₁ r₂ = .ok l →
      m'.follow false l₁ r₂ = .ok l := by
    intro r₂
    induction r₂ with
    | nil => intro _ _ _ h; exact h
    | cons s r₂ ih =>
      intro r₁ l₁ h₁ h₂
      cases s with
      | field n =>
        simp only [Mem.follow] at h₂ ⊢
        exact ih (r₁ ++ [.field n]) _ (by rw [follow_append, h₁]; rfl) h₂
      | inside =>
        have hsame : m'.at? l₁ = m.at? l₁ := by unfold Mem.at?; rw [hc.same _ (away r₁ l₁ h₁)]
        simp only [Mem.follow, bind, Except.bind] at h₂ ⊢
        rw [hsame]
        cases hu : m.at? l₁ with
        | error e => rw [hu] at h₂; cases h₂
        | ok u =>
          rw [hu] at h₂
          cases u with
          | ref d =>
            simp only [Bool.false_and] at h₂ ⊢
            exact ih (r₁ ++ [.inside]) ⟨.obj d, []⟩ (by rw [follow_append, h₁]; simp [Except.bind, Mem.follow, bind, hu, pure, Except.pure]) h₂
          | num | tag | code | addr | view | nil | cons => cases h₂
      | value | part | element => cases h₂
  have hbv : m'.content (.obj b) = some val := by rw [hc.same _ (Ne.symm hne), hb]
  have first : ∀ (r₂ : List Step) (k : List Nat), m.follow false ⟨.obj a, k⟩ r₂ = .ok l →
      ∃ l', m'.follow false ⟨.obj b, k⟩ r₂ = .ok l' ∧ m'.at? l' = .ok w := by
    intro r₂
    induction r₂ with
    | nil =>
      intro k h₂
      simp [Mem.follow, pure, Except.pure] at h₂; subst h₂
      refine ⟨⟨.obj b, k⟩, rfl, ?_⟩
      obtain ⟨x, hx, hg⟩ := at_ok hlv
      rw [ha] at hx; cases hx
      exact at_of hbv hg
    | cons s r₂ ih =>
      intro k h₂
      cases s with
      | field n => simp only [Mem.follow] at h₂ ⊢; exact ih _ h₂
      | inside =>
        simp only [Mem.follow, bind, Except.bind] at h₂ ⊢
        cases hu : m.at? ⟨.obj a, k⟩ with
        | error e => rw [hu] at h₂; cases h₂
        | ok u =>
          rw [hu] at h₂
          obtain ⟨x, hx, hg⟩ := at_ok hu
          rw [ha] at hx; cases hx
          rw [at_of (m := m') (loc := ⟨.obj b, k⟩) hbv hg]
          cases u with
          | ref d =>
            simp only [Bool.false_and] at h₂ ⊢
            have h₃ : m.follow false ⟨.obj a, []⟩ (fields k ++ [.inside]) = .ok ⟨.obj d, []⟩ := by
              rw [follow_append, follow_fields]; simp [Except.bind, Mem.follow, bind, hu, pure, Except.pure]
            have h₄ := later r₂ _ _ h₃ (by simpa using h₂)
            refine ⟨l, by simpa using h₄, ?_⟩
            have h₅ : m.follow false ⟨.obj a, []⟩ ((fields k ++ [.inside]) ++ r₂) = .ok l := by
              rw [follow_append, h₃]; simpa [Except.bind] using h₂
            have : m'.at? l = m.at? l := by unfold Mem.at?; rw [hc.same _ (away _ l h₅)]
            rw [this]; exact hlv
          | num | tag | code | addr | view | nil | cons => cases h₂
      | value | part | element => cases h₂
  obtain ⟨l', h₁, h₂⟩ := first r [] hl
  exact ⟨l', by rw [hsplit m' r loc' b hf' hv']; exact h₁, h₂⟩


end Mir
