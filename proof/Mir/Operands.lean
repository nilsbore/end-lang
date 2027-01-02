import Mir.Give

/-!
Values that are copied, moved or only looked at, and owners that give up what they have.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- More owners of something that nobody knows to have only one. -/
theorem retain_respects (h : Inv₀ c extra m s) {v : V}
    (hv : v.refs = [] ∨ ∃ w : Way, c.isRoot w.root ∧ Holds m (home w.root) w.path v ∧ (∀ a, (c.interest m s).alone a → ¬ w.le a) ∧
      ∀ a, (c.interest m s).way a → a.le w ∨ Sep w a)
    (hloc : m'.loc = m.loc) (hcontent : ∀ base, m'.content base = m.content base) (hcount : ∀ a, m'.count a = m.count a + occ a v) :
    Respects (c.interest m s) m m' := by
  have hon := h.on
  have key : ∀ {i q b}, c.isRoot i → Sole m ⟨i, q⟩ → Holds m (home i) q (.ref b) → (∀ w : Way, (∀ a, (c.interest m s).alone a → ¬ w.le a) →
      (∀ a, (c.interest m s).way a → a.le w ∨ Sep w a) → ¬ w.le ⟨i, q⟩) → m'.count b = 1 := by
    intro i q b hi hs hb hn
    have hone := hs.2 q [] b rfl hb
    rw [hcount, hone]
    suffices occ b v = 0 by omega
    refine Classical.byContradiction fun hne => ?_
    rcases hv with h0 | ⟨w, hr, hh, h₁, h₂⟩
    · rw [← occ_refs, h0] at hne; simp at hne
    · obtain ⟨e, hpre⟩ := sole_apart h.counts hi hr hs rfl hb hh (by omega)
      exact hn w h₁ h₂ ⟨e.symm, hpre⟩
  refine respects_more hon hloc (fun i p l v _ hl => hl.more fun base v hb => by rw [hcontent]; exact hb) ?_ ?_
  · intro a ha hs q r b e hb
    refine key (hon.alone a ha) (Sole.before (id := a.root) hs e hb) hb fun w h₁ _ hle => h₁ a ha (hle.le_trans ⟨rfl, prefix_of_split e⟩)
  · intro a l ha hf q r b e hb
    refine key (hon.way a ha) (way_sole (by rw [← e]; exact hf) hb) hb fun w _ h₂ hle => ?_
    have hqa : Way.le ⟨a.root, q⟩ a := ⟨rfl, by rw [e]; exact List.prefix_append _ _⟩
    rcases h₂ a ha with h' | h'
    · have := (h'.le_trans hle).2.length_le
      rw [e] at this; simp at this; omega
    · exact h'.1 (hle.le_trans hqa)

/-- What somebody can own as well. -/
theorem NewSource.shares {loans : List Loan} {all v : V} {w : Way} (h : NewSource c m s loans all v w) :
    c.isRoot w.root ∧ Holds m (home w.root) w.path v ∧ (∀ a, (c.interest m s).alone a → ¬ w.le a) ∧ ∀ a, (c.interest m s).way a → a.le w ∨ Sep w a := by
  refine ⟨h.root, h.holds, h.alone, ?_⟩
  rintro a (ha | ⟨y, hy, hh⟩)
  · exact h.outer a ha
  · rcases h.others y a hy hh with h' | ⟨h', _⟩
    · exact .inr h'
    · exact .inl h'

theorem Inv.counted (h : Inv c extra m s) {extra' : Nat → Nat} (hr : Respects (c.interest m s) m m') (_ : m'.loc = m.loc) (hc : Counts c m' extra') : Inv c extra' m' s :=
  h.respected hr hc

theorem Counts.there_refs {v : V} (ho : ∀ a, 0 < occ a v → ∃ o, m.heap a = some o) : ∀ a ∈ v.refs, ∃ o, m.heap a = some o := by
  intro a ha
  refine ho a ?_
  rw [← occ_refs]
  exact List.count_pos_iff.mpr ha

/-- To count one more owner of a value. -/
theorem retain_sound (h : Inv c extra m s) {v : V}
    (hv : v.refs = [] ∨ ∃ w : Way, c.isRoot w.root ∧ Holds m (home w.root) w.path v ∧ (∀ a, (c.interest m s).alone a → ¬ w.le a) ∧
      ∀ a, (c.interest m s).way a → a.le w ∨ Sep w a) :
    ∃ m', m.retain v.refs = .ok m' ∧ Inv c (fun a => extra a + occ a v) m' s ∧ m'.pending = m.pending ∧ m'.loc = m.loc ∧ (∀ base, m'.content base = m.content base) := by
  have hthere : ∀ a ∈ v.refs, ∃ o, m.heap a = some o := by
    rcases hv with h0 | ⟨w, hr, hh, _⟩
    · rw [h0]; intro a ha; cases ha
    · exact Counts.there_refs fun a ha => hh.there h.counts hr a ha
  obtain ⟨m', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := retain_effect hthere h.counts.fresh
  have h₃ : ∀ a, m'.count a = m.count a + occ a v := fun a => by rw [h₃, occ_refs]
  refine ⟨m', h₁, h.counted (retain_respects h.toInv₀ hv h₆ h₂ h₃) h₆ ⟨fun a ha => h₇ a (by omega), fun a => ?_, fun a o ho => ?_⟩, h₅, h₆, h₂⟩
  · rw [h₃, owners_content h₂ h₄ h₅]; have := h.counts.count a; omega
  · have := h₂ (.obj a)
    simp only [Mem.content, ho, Option.map_some] at this
    cases ho' : m.heap a with
    | none => rw [ho'] at this; cases this
    | some o' => rw [ho'] at this; simp only [Option.map_some, Option.some.injEq] at this; rw [this]; exact h.counts.data a o' ho'

/-! ## Giving up a variable -/

theorem without_weaker (s : State) (id : Nat) : Weaker₀ s (s.without id) :=
  ⟨fun _ h => of_filter h, fun _ h => (usable_without.mp h).2, fun x l hx hl => List.mem_filter.mpr ⟨hl, by simpa using (usable_without.mp hx).1⟩, fun _ h => h, fun _ h => h⟩

/-- After everything has ended that comes from a variable. -/
theorem without_tidy {s : State} {id : Nat} (h : Tidy s) (hc : ∀ x l, Usable s x → (x, l) ∈ s.loans → l.place.root ≠ some id)
    (hf : ∀ q, q ∈ s.alone ∨ q ∈ s.cases.map (·.1) → q.mentions id = false) : Tidy (s.without id) := by
  refine ⟨fun x l z hx hl hz => ?_, fun q hq j hj => ?_⟩
  · obtain ⟨_, hx'⟩ := usable_without.mp hx
    have hl' := of_filter hl
    refine usable_without.mpr ⟨?_, h.linked x l z hx' hl' hz⟩
    rintro rfl; exact hc x l hx' hl' hz
  · refine usable_without.mpr ⟨?_, h.valid q hq j hj⟩
    rintro rfl; rw [hf q hq] at hj; cases hj

theorem forget_mentions {s : State} {id : Nat} : ∀ q, q ∈ (s.forget id).alone ∨ q ∈ (s.forget id).cases.map (·.1) → q.mentions id = false := by
  rintro q (hq | hq)
  · simpa using (List.mem_filter.mp hq).2
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    simpa using (List.mem_filter.mp hf).2

theorem gone_tidy {s : State} (h : Tidy s) (id : Nat) : Tidy (gone c s id) := by
  rw [gone_without]
  have h₁ := (less_touch (c := c) s ⟨some id, []⟩ .write).trans (less_forget _ id)
  refine without_tidy (h₁.tidy h) (fun x l hx hl hr => ?_) forget_mentions
  have := (touch_spec (c := c) s ⟨some id, []⟩ .write).2 x l (invalidate_loans _ _ _ _ hl) hx
  rw [conflicts_all hr] at this; cases this

theorem gone_weaker (s : State) (id : Nat) : Weaker₀ s (gone c s id) := by
  rw [gone_without]
  have h₁ := ((less_touch (c := c) s ⟨some id, []⟩ .write).trans (less_forget _ id)).toWeaker₀
  have h₂ := without_weaker ((touch c s ⟨some id, []⟩ .write).forget id) id
  exact ⟨fun x h => h₁.live x (h₂.live x h), fun x h => h₁.usable x (h₂.usable x h), fun x l hx hl => h₂.loans x l hx (h₁.loans x l (h₂.usable x hx) hl),
    fun x h => h₁.alone x (h₂.alone x h), fun x h => h₁.cases x (h₂.cases x h)⟩

theorem gone_live {s : State} {id x : Nat} (h : x ∈ (gone c s id).live) : x ≠ id := by simpa using (List.mem_filter.mp h).2

theorem gone_owners {s : State} {id x : Nat} (ho : c.isOwner x = true) (h : x ∈ s.live) (hx : x ≠ id) : x ∈ (gone c s id).live :=
  List.mem_filter.mpr ⟨(touch_spec (c := c) s ⟨some id, []⟩ .write).1.owners x ho h, by simpa using hx⟩

/-- A variable gives its value away, and nothing that is still used comes from it. -/
theorem Inv.gone (h : Inv c extra m s) {id : Nat} (hl : id ∈ s.live) (hk : (c.var id).kind = .owned) {v : V} (hv : m.loc (c.slot id) = some v) :
    Inv c (fun a => extra a + occ a v) (m.setLoc (c.slot id) none) (gone c s id) := by
  have h₀ := h.toInv₀.weaken (gone_weaker (c := c) s id) (gone_tidy h.tidy id)
  have hn : id ∉ (Mir.gone c s id).live := fun h' => gone_live h' rfl
  refine ⟨h₀.keep (setLoc_respects h₀ hn none) ⟨h.counts.fresh, fun a => ?_, h.counts.data⟩, ?_, ?_⟩
  · have := owners_loc (v := none) (Ctx.isRoot_own (h.bound id hl) hk) hv a
    have hc := h.counts.count a
    show m.count a = _
    simp at this; omega
  · intro x hb ho hx
    by_cases e : x = id
    · subst e; exact setLoc_same
    · rw [setLoc_other fun e' => e (slot_inj e')]
      exact h.dead x hb ho fun hs => hx (gone_owners ho hs e)
  · intro x u hb hp hc hu
    by_cases e : x = id
    · subst e; rw [setLoc_same] at hu; cases hu
    · rw [setLoc_other fun e' => e (slot_inj e')] at hu; exact h.allBits x u hb hp hc hu

theorem isData_num (n : Int) : (V.num n).isData = true := rfl

theorem expect_ok {found expected : Nat} {c : Context} (h : c.expect found expected = .ok ()) : c.counted found = c.counted expected := by
  unfold Context.expect at h
  split at h
  · rename_i hs
    simp only [Context.same, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with rfl | hs
    · rfl
    · unfold Context.alike at hs
      split at hs
      · rename_i h'; simp only [List.contains_nil, Bool.or_false, decide_eq_true_eq] at h'; rw [h']
      · split at hs
        · cases hs
        · rename_i h'; simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or, Classical.not_not] at h'; exact h'.2
  · cases h

/-- An operand, unless a function that changes something is moved. -/
theorem operand_sound (h : Inv c extra m s) {o : Operand} (n : Int) {ty : Nat} (hc : Mir.operand c s o = .ok (s', ty, [])) :
    (∀ e, m.operand c n o = .error e → e ≠ .memory) ∧ ∀ m' v, m.operand c n o = .ok (m', v) → Inv c (fun a => extra a + occ a v) m' s' ∧ m'.pending = m.pending ∧
      v.isData = true ∧ ((∀ id, o ≠ .move id) → c.counted ty = false → v.isBits = true) := by
  cases o with
  | const k ty' =>
    obtain ⟨_, _, h₂⟩ := ok_bind hc
    cases ok_pure h₂
    refine ⟨fun e he => (run_no_error he).elim, fun m' v he => ?_⟩
    cases run_pure he
    exact ⟨by simpa [occ] using h, rfl, rfl, fun _ _ => rfl⟩
  | copy place =>
    obtain ⟨ty', h₁, h₂⟩ := ok_bind hc
    obtain ⟨x, o, hr, hu, ho, _, he, hok⟩ := read_sound h.toInv₀ h₁
    have done : Less c s s' ∧ ty' = ty ∧ ∀ v, m.read c place = .ok v → v.isData = true ∧ (v.refs = [] ∨ ∃ w, NewSource c m s' (seenLoans c s' place) v v w ∧ Sight c m s' place x w) := by
      split at h₂
      · rename_i hcn
        obtain ⟨s₁, h₃, h₄⟩ := ok_bind h₂
        cases ok_pure h₄
        refine ⟨(use_ok h₃).1, rfl, fun v hv => ?_⟩
        have hb := (hok v hv).2 (by simpa using hcn)
        exact ⟨(isBits_spec hb).1, .inl (isBits_refs hb)⟩
      · obtain ⟨hcar, h₂⟩ := ok_if h₂
        obtain ⟨s₁, h₃, h₄⟩ := ok_bind h₂
        cases ok_pure h₄
        obtain ⟨h₅, h₆, h₇, _⟩ := look_ok h₃
        refine ⟨h₅, rfl, fun v hv => ?_⟩
        obtain ⟨p, hfit, hh⟩ := (hok v hv).1
        exact read_source (h.less h₅).toInv₀ hr (h₇ x (mentions_root hr)) ho hfit hh h₆ (h₅.carries (by simp at hcar; exact hcar.1)) (by simp at hcar; exact hcar.2)
    obtain ⟨hless, rfl, hdone⟩ := done
    have hI := h.less hless
    constructor
    · intro e h'
      rcases run_error h' with h' | ⟨v, hv, h'⟩
      · exact he e h'
      · obtain ⟨hd, hs⟩ := hdone v hv
        rw [if_pos hd] at h'
        obtain ⟨m', h₃, _⟩ := retain_sound hI (hs.imp (fun h => h) fun ⟨w, hw⟩ => ⟨w, hw.1.shares⟩)
        rw [h₃] at h'; cases h'
    · intro m' v' h'
      obtain ⟨v, hv, h'⟩ := run_ok h'
      obtain ⟨hd, hs⟩ := hdone v hv
      rw [if_pos hd] at h'
      obtain ⟨m₁, h₃, h₄, h₅, _⟩ := retain_sound hI (hs.imp (fun h => h) fun ⟨w, hw⟩ => ⟨w, hw.1.shares⟩)
      rw [h₃] at h'; cases run_pure h'
      exact ⟨h₄, h₅, hd, fun _ hcn => (hok _ hv).2 hcn⟩
  | move id =>
    obtain ⟨ty', h₁, h₂⟩ := ok_bind hc
    obtain ⟨hk, h₂⟩ := ok_if h₂
    have hk : (c.var id).kind = .owned := by simpa using hk
    obtain ⟨_, _, h₂⟩ := ok_bind h₂
    obtain ⟨_, hnl, h₂⟩ := ok_bind h₂
    have hnl := ok_unless hnl
    obtain ⟨s₁, h₃, h₄⟩ := ok_bind h₂
    have h₄ := ok_pure h₄
    simp only [Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl, hl⟩ := h₄
    obtain ⟨h₅, _, h₆⟩ := use_ok h₃
    have hI := h.less h₅
    have hu := h₆ id (by simp [Place.mentions])
    obtain ⟨v, hv⟩ := hI.some_ id hu.1
    have hd : v.isData = true := by
      rcases hI.data id v hu (not_pointer hk) hv with (h' | ⟨h', _⟩) | ⟨p, hp⟩
      · exact h'
      · simp [h'] at hnl
      · have : (⟨.changes, p⟩ : Loan) ∈ (s₁.loans.filter (·.1 = id)).map (·.2) := List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hp, by simp⟩, rfl⟩
        rw [hl] at this; cases this
    refine ⟨fun e he => by simp [Mem.operand, hv, pure, Except.pure] at he, fun m' v' he => ?_⟩
    simp only [Mem.operand, hv] at he
    cases run_pure he
    exact ⟨hI.gone hu.1 hk hv, rfl, hd, fun hn => absurd rfl (hn id)⟩

theorem whole_ok {o : Operand} {ty : Nat} (h : Mir.whole c s o ty = .ok s') : ∃ found, Mir.operand c s o = .ok (s', found, []) ∧ c.counted found = c.counted ty := by
  unfold Mir.whole at h
  obtain ⟨⟨s₁, found, loans⟩, h₁, h₂⟩ := ok_bind h
  obtain ⟨_, h₃, h₄⟩ := ok_bind h₂
  obtain ⟨h₅, h₆⟩ := ok_if h₄
  cases ok_pure h₆
  have : loans = [] := by simpa using h₅
  subst this
  exact ⟨found, h₁, expect_ok h₃⟩

theorem data_ofList {vs : List V} (h : ∀ v ∈ vs, v.isData = true) : (ofList vs).isData = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ofList, V.isData, h v (by simp), ih fun v hv => h v (by simp [hv])]

theorem operands_sound (h : Inv c extra m s) {items : List Operand} (n : Nat → Int) {types : List Nat} (hc : Mir.operands c s items types = .ok s') :
    (∀ e, m.operands c n items = .error e → e ≠ .memory) ∧ ∀ m' vs, m.operands c n items = .ok (m', vs) →
      Inv c (fun a => extra a + occ a (ofList vs)) m' s' ∧ m'.pending = m.pending ∧ (ofList vs).isData = true := by
  induction items generalizing m s extra n types with
  | nil =>
    cases types with
    | nil =>
      cases ok_pure hc
      refine ⟨fun e he => (run_no_error he).elim, fun m' vs he => ?_⟩
      cases run_pure he; exact ⟨by simpa [ofList, occ] using h, rfl, rfl⟩
    | cons => cases hc
  | cons item items ih =>
    cases types with
    | nil => cases hc
    | cons ty types =>
      obtain ⟨s₁, h₁, h₂⟩ := ok_bind hc
      obtain ⟨_, h₃, _⟩ := whole_ok h₁
      obtain ⟨he, hok⟩ := operand_sound h (n 0) h₃
      constructor
      · intro e h'
        rcases run_error h' with h' | ⟨⟨m₁, v⟩, hv, h'⟩
        · exact he e h'
        · obtain ⟨hI, _⟩ := hok m₁ v hv
          rcases run_error h' with h' | ⟨_, _, h'⟩
          · exact (ih hI (fun i => n (i + 1)) h₂).1 e h'
          · exact (run_no_error h').elim
      · intro m' vs h'
        obtain ⟨⟨m₁, v⟩, hv, h'⟩ := run_ok h'
        obtain ⟨hI, hp, hd, _⟩ := hok m₁ v hv
        obtain ⟨⟨m₂, vs'⟩, hvs, h'⟩ := run_ok h'
        cases run_pure h'
        obtain ⟨hI', hp', hd'⟩ := (ih hI (fun i => n (i + 1)) h₂).2 _ _ hvs
        refine ⟨?_, hp'.trans hp, by simp [ofList, V.isData, hd, hd']⟩
        have : (fun a => extra a + occ a (ofList (v :: vs'))) = fun a => extra a + occ a v + occ a (ofList vs') := by funext a; simp [ofList, occ]; omega
        rw [this]; exact hI'

theorem input_sound (h : Inv c extra m s) {i : Input} {ty : Nat} (hc : Mir.input c s i = .ok (s', ty)) : (∀ e, m.input c i = .error e → e ≠ .memory) ∧ Inv c extra m s' := by
  cases i with
  | const k ty' =>
    obtain ⟨_, _, h₂⟩ := ok_bind hc
    cases ok_pure h₂
    exact ⟨fun e he => (run_no_error he).elim, h⟩
  | read place =>
    obtain ⟨ty', h₁, h₂⟩ := ok_bind hc
    obtain ⟨_, h₃, h₄⟩ := ok_bind h₂
    cases ok_pure h₄
    obtain ⟨_, _, _, _, _, _, he, _⟩ := read_sound h.toInv₀ h₁
    refine ⟨fun e h' => ?_, h.less (use_ok h₃).1⟩
    rcases run_error h' with h' | ⟨_, _, h'⟩
    · exact he e h'
    · exact (run_no_error h').elim

end Mir
