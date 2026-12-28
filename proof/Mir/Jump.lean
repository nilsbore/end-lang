import Mir.Assignment

/-!
From one block to the next: some variables are left out, and a `switch` tells which case a value has.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-! ## Leaving out variables -/

theorem leaveOut_loans {id : Nat} (hk : (c.var id).kind ≠ .owned) {x : Nat} (hx : x ≠ id) {l : Loan} (hl : (x, l) ∈ s.loans) :
    (l.place.root ≠ some id → (x, l) ∈ (leaveOut c s id).loans) ∧
    (l.place.root = some id → ∀ l', (id, l') ∈ s.loans → ∃ k, k ≠ .like ∧ (x, { l' with kind := k }) ∈ (leaveOut c s id).loans) := by
  have hin : (x, l) ∈ s.loans.filter (·.1 ≠ id) := List.mem_filter.mpr ⟨hl, by simpa using hx⟩
  constructor
  · intro hr
    simp only [leaveOut, hk, if_false]
    exact List.mem_flatMap.mpr ⟨(x, l), hin, by simp [hr]⟩
  · intro hr l' hl'
    have hown : l' ∈ (s.loans.filter (·.1 = id)).map (·.2) := List.mem_map.mpr ⟨(id, l'), List.mem_filter.mpr ⟨hl', by simp⟩, rfl⟩
    have hne : ((s.loans.filter (·.1 = id)).map (·.2)).isEmpty = false := by
      cases h : (s.loans.filter (·.1 = id)).map (·.2) with
      | nil => rw [h] at hown; cases hown
      | cons => rfl
    by_cases hkl : l.kind = .changes
    · refine ⟨.changes, by nofun, ?_⟩
      simp only [leaveOut, hk, if_false]
      exact List.mem_flatMap.mpr ⟨(x, l), hin, by simp only [hr, if_true, hkl, ne_eq, not_true_eq_false, if_false, hne, Bool.false_eq_true]; exact List.mem_map.mpr ⟨l', hown, rfl⟩⟩
    · refine ⟨.at, by nofun, ?_⟩
      simp only [leaveOut, hk, if_false]
      exact List.mem_flatMap.mpr ⟨(x, l), hin, by simp only [hr, if_true, ne_eq, hkl, not_false_eq_true]; exact List.mem_map.mpr ⟨l', hown, rfl⟩⟩

theorem leaveOut_changes {id : Nat} {x : Nat} (hx : x ≠ id) {p : Place} (hl : (x, ⟨.changes, p⟩) ∈ s.loans) : ∃ p', (x, ⟨.changes, p'⟩) ∈ (leaveOut c s id).loans := by
  have hin : (x, (⟨.changes, p⟩ : Loan)) ∈ s.loans.filter (·.1 ≠ id) := List.mem_filter.mpr ⟨hl, by simpa using hx⟩
  by_cases hk : (c.var id).kind = .owned
  · exact ⟨p, by simp only [leaveOut, hk, if_true]; exact hin⟩
  · simp only [leaveOut, hk, if_false]
    by_cases hr : p.root = some id
    · cases h : (s.loans.filter (·.1 = id)).map (·.2) with
      | nil => exact ⟨⟨none, []⟩, List.mem_flatMap.mpr ⟨_, hin, by simp [hr]⟩⟩
      | cons l ls => exact ⟨l.place, List.mem_flatMap.mpr ⟨_, hin, by simp [hr]⟩⟩
    · exact ⟨p, List.mem_flatMap.mpr ⟨_, hin, by simp [hr]⟩⟩

/-- What came from something else still does, maybe without the one between them. -/
theorem From.leaveOut {id : Nat} (hk : (c.var id).kind ≠ .owned) {f g : Bool} {x y : Nat} {w b : Way} (h : From s f x w y g b) (hx : x ≠ id) (hy : y ≠ id) :
    From (Mir.leaveOut c s id) f x w y g b := by
  rcases h with h | ⟨hle, z, k, p, h₁, h₂, h₃, h₄⟩
  · exact .inl h
  · -- Either the last one is the same, or it was left out.
    have key : ∀ {u z}, Star s u z → (z, ⟨k, ⟨some y, p⟩⟩) ∈ s.loans → (u ≠ id → ∃ z' k', Star (Mir.leaveOut c s id) u z' ∧ (z', ⟨k', ⟨some y, p⟩⟩) ∈ (Mir.leaveOut c s id).loans ∧ (k' = .like → k = .like ∧ z' = z) ∧
        (k ≠ .like → k' ≠ .like)) ∧ (u = id → ∀ v l, v ≠ id → (v, l) ∈ s.loans → l.place.root = some id →
          ∃ z' k', Star (Mir.leaveOut c s id) v z' ∧ (z', ⟨k', ⟨some y, p⟩⟩) ∈ (Mir.leaveOut c s id).loans ∧ (k' = .like → k = .like ∧ z' = z) ∧ (k ≠ .like → k' ≠ .like)) := by
      intro u z hs h₂
      clear h₁ h₄
      induction hs with
      | @refl u =>
        constructor
        · intro hu
          exact ⟨u, k, .refl, (leaveOut_loans hk hu h₂).1 (by simpa using hy), fun h => ⟨h, rfl⟩, fun h => h⟩
        · rintro rfl v l hv hl hr
          obtain ⟨k', hk', hmem⟩ := (leaveOut_loans hk hv hl).2 hr _ h₂
          exact ⟨v, k', .refl, hmem, fun h => absurd h hk', fun _ => hk'⟩
      | @step u l u' z hl hr _ ih =>
        obtain ⟨ih₁, ih₂⟩ := ih h₂
        constructor
        · intro hu
          by_cases hu' : u' = id
          · subst hu'; exact ih₂ rfl u l hu hl hr
          · obtain ⟨z', k', e₁, e₂, e₃⟩ := ih₁ hu'
            exact ⟨z', k', .step ((leaveOut_loans hk hu hl).1 (by rw [hr]; simpa using hu')) hr e₁, e₂, e₃⟩
        · rintro rfl v l' hv hl' hr'
          by_cases hu' : u' = u
          · subst hu'; exact ih₂ rfl v l' hv hl' hr'
          · obtain ⟨z', k', e₁, e₂, e₃⟩ := ih₁ hu'
            obtain ⟨k₂, _, hmem⟩ := (leaveOut_loans hk hv hl').2 hr' _ hl
            exact ⟨z', k', .step hmem hr e₁, e₂, e₃⟩
    obtain ⟨z', k', e₁, e₂, e₃, e₄⟩ := (key h₁ h₂).1 hx
    refine .inr ⟨hle, z', k', p, e₁, e₂, fun h => e₄ (h₃ h), fun hg => ?_⟩
    obtain ⟨q, h₅, h₆, h₇⟩ := h₄ hg
    exact ⟨q, h₅, h₆, fun hk hz => h₇ (e₃ hk).1 ((e₃ hk).2.symm.trans hz)⟩

/-- **What holds at the end of a block is enough for the next one, if the checker says so.** -/
theorem enough_sound {known needed : State} (h : Inv c extra m known) (hc : enough c known needed = .ok ()) : Inv c extra m needed := by
  simp only [enough] at hc
  -- First, some variables are left out.
  have hfold : ∀ (l : List Nat) (s : State), (∀ x ∈ l, (c.var x).kind ≠ .owned) → let k := l.foldl (Mir.leaveOut c) s
      (∀ x, x ∈ k.live ↔ x ∈ s.live ∧ x ∉ l) ∧ k.stale = s.stale ∧ (∀ q ∈ k.alone, q ∈ s.alone) ∧ (∀ f ∈ k.cases, f ∈ s.cases) ∧
        (∀ {f g x y w b}, x ∉ l → y ∉ l → From s f x w y g b → From k f x w y g b) ∧ ∀ x p, x ∉ l → (x, ⟨.changes, p⟩) ∈ s.loans → ∃ p', (x, ⟨.changes, p'⟩) ∈ k.loans := by
    intro l
    induction l with
    | nil => intro s _; exact ⟨by simp, rfl, fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ p _ h => ⟨p, h⟩⟩
    | cons z l ih =>
      intro s hl
      obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ := ih (Mir.leaveOut c s z) fun y hy => hl y (by simp [hy])
      refine ⟨fun x => ?_, i₂, fun q hq => of_filter (i₃ q hq), fun f hf => of_filter (i₄ f hf), ?_, ?_⟩
      · rw [List.foldl_cons, i₁]
        simp only [Mir.leaveOut, List.mem_filter, List.mem_cons, not_or, decide_eq_true_eq]
        exact ⟨fun ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩⟩
      · intro f g x y w b hx hy hf
        simp only [List.mem_cons, not_or] at hx hy
        exact i₅ hx.2 hy.2 (hf.leaveOut (hl z (by simp)) hx.1 hy.1)
      · intro x p hx hp
        simp only [List.mem_cons, not_or] at hx
        obtain ⟨p', hp'⟩ := leaveOut_changes (c := c) hx.1 hp
        exact i₆ x p' hx.2 hp'
  have hleft : ∀ x ∈ known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id, (c.var x).kind ≠ .owned ∧ x ∉ needed.live := by
    intro x hx
    have := (List.mem_filter.mp hx).2
    simpa using this
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hfold _ known fun x hx => (hleft x hx).1
  have hnot : ∀ {x}, x ∈ needed.live → x ∉ known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id := fun hx h => (hleft _ h).2 hx
  generalize ((known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id).foldl (Mir.leaveOut c) known) = k at hc k₁ k₂ k₃ k₄ k₅ k₆
  obtain ⟨_, h₁, hc⟩ := ok_bind hc
  obtain ⟨_, h₂, hc⟩ := ok_bind hc
  obtain ⟨_, hroots, hc⟩ := ok_bind hc
  obtain ⟨_, h₃, hc⟩ := ok_bind hc
  obtain ⟨_, h₄, hc⟩ := ok_bind hc
  obtain ⟨_, h₅, hc⟩ := ok_bind hc
  obtain ⟨_, hvalid, h₆⟩ := ok_bind hc
  have h₁ : ∀ x ∈ needed.live, x ∈ known.live := fun x hx => ((k₁ x).mp (by simpa using ok_unless (ok_forAll h₁ x hx))).1
  have h₂ : ∀ x ∈ needed.live, x ∉ needed.stale → x ∉ known.stale := fun x hx hn => by
    have := ok_unless (ok_forAll h₂ x hx); rw [k₂] at this; simpa [hn] using this
  have h₃ : ∀ l ∈ k.loans, l.1 ∈ needed.live → l ∈ needed.loans := fun l hl hx => by
    have := ok_unless (ok_forAll h₃ l hl); simpa [hx] using this
  have h₄ : ∀ x ∈ known.live, c.isOwner x = true → x ∈ needed.live := fun x hx ho => by
    have hxk : x ∈ k.live := (k₁ x).mpr ⟨hx, fun h => (hleft x h).1 (by simp only [Context.isOwner, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.1)⟩
    have := ok_unless (ok_forAll h₄ x hxk); simpa [ho] using this
  have h₅ : ∀ p ∈ needed.alone, p ∈ known.alone := fun p hp => k₃ p (by simpa using ok_unless (ok_forAll h₅ p hp))
  have hu : ∀ {x}, Usable needed x → Usable known x := fun hu => ⟨h₁ _ hu.1, h₂ _ hu.1 hu.2⟩
  have tidy : Tidy needed := by
    constructor
    · intro x l z hx hl hz
      have := ok_unless (ok_forAll hroots (x, l) hl)
      simpa [hz, hx.1, hx.2, Usable] using this
    · intro q hq j hj
      have hq' : q ∈ needed.alone ++ needed.cases.map (·.1) := List.mem_append.mpr hq
      have := ok_unless (ok_forAll hvalid q hq')
      exact valid_ok (place := q) (by simpa [valid] using this) hj
  have from_ : ∀ {f g x y w b}, Usable needed x → Usable needed y → From known f x w y g b → From needed f x w y g b := by
    intro f g x y w b hx hy hf
    refine (k₅ (hnot hx.1) (hnot hy.1) hf).imp (fun h => h) fun ⟨hle, z, k', p, e₁, e₂, e₃⟩ => ?_
    have star : ∀ {u z}, Star k u z → Usable needed u → Star needed u z ∧ Usable needed z := by
      intro u z hs
      induction hs with
      | refl => intro hu; exact ⟨.refl, hu⟩
      | step hl hr _ ih =>
        intro hu
        have hl' := h₃ _ hl hu.1
        obtain ⟨i₁, i₂⟩ := ih (tidy.linked _ _ _ hu hl' hr)
        exact ⟨.step hl' hr i₁, i₂⟩
    obtain ⟨e₄, e₅⟩ := star e₁ hx
    exact ⟨hle, z, k', p, e₄, h₃ _ e₂ e₅.1, e₃⟩
  have usable_ : ∀ {f : Bool} {x : Nat} {w : Way}, Usable needed x → c.isRoot w.root → From known f x w (w.root - c.off) true ⟨c.slot (w.root - c.off), []⟩ → c.off ≤ w.root →
      Usable known (w.root - c.off) → Usable needed (w.root - c.off) := by
    intro f x w hx hr hf ho hur
    -- An owner is never left out. So the way there is still known.
    have hko := root_kind hr ho
    have hnotleft : (w.root - c.off) ∉ known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id := fun h => (hleft _ h).1 hko
    rcases k₅ (hnot hx.1) hnotleft hf with h' | ⟨_, z, k', p, e₁, e₂, _⟩
    · exact absurd ⟨slot_sub ho, List.nil_prefix⟩ h'.2
    · have star : ∀ {u z}, Star k u z → Usable needed u → Usable needed z := by
        intro u z hs
        induction hs with
        | refl => intro hu; exact hu
        | step hl hr _ ih => intro hu; exact ih (tidy.linked _ _ _ hu (h₃ _ hl hu.1) hr)
      have := star e₁ hx
      exact tidy.linked _ _ _ this (h₃ _ e₂ this.1) rfl
  -- A fact is one that was known before, or it is about a value that cannot be there. Then only its start matters.
  have fact : ∀ {q before}, IsFact c m needed q before → ∃ q', q'.root = q.root ∧ IsFact c m known q' before := by
    intro q before hq
    rcases hq with ⟨hq, rfl⟩ | ⟨hq, hb, hreal⟩
    · exact ⟨q, rfl, .inl ⟨h₅ q hq, rfl⟩⟩
    · obtain ⟨⟨q', cs⟩, hf, rfl⟩ := List.mem_map.mp hq
      have hthis := ok_unless (ok_forAll h₆ _ hf)
      dsimp only at hthis hb hreal ⊢
      rcases Bool.or_eq_true _ _ ▸ hthis with h₇ | h₇
      · cases hl : k.cases.lookup q' with
        | none => rw [hl] at h₇; cases h₇
        | some found => exact ⟨q', rfl, .inr ⟨List.mem_map.mpr ⟨_, k₄ _ (mem_of_lookup hl), rfl⟩, hb, hreal⟩⟩
      · obtain ⟨p, k₀, n, r, possible, e₁, e₂, e₃⟩ := excluded_spec (before := []) h₇
        simp only [List.nil_append] at e₂
        have hin := k₄ _ (mem_of_lookup e₂)
        refine ⟨⟨q'.root, p⟩, rfl, .inr ⟨List.mem_map.mpr ⟨_, hin, rfl⟩, ?_, hreal⟩⟩
        -- Whatever is behind that is in the wrong case.
        obtain ⟨x, hroot⟩ := Option.isSome_iff_exists.mp hreal.1
        rcases List.prefix_or_prefix_of_prefix hb (⟨.value k₀ n :: r, e₁.symm⟩ : p <+: q'.path) with h' | ⟨t, rfl⟩
        · exact h'
        · cases t with
          | nil => simp
          | cons st t =>
            exfalso
            have hst : st = .value k₀ n := by
              obtain ⟨t', ht'⟩ := hb
              rw [e₁] at ht'; simp at ht'; exact ht'.1
            subst hst
            have hxu := h.tidy.fact (.inr (List.mem_map.mpr ⟨_, hin, rfl⟩)) hroot
            obtain ⟨o, ho, _⟩ := h.start hxu
            refine hreal.2 x o hroot ho ?_
            cases h.cases _ hin x o hroot ho with
            | here f₁ f₂ f₃ f₄ f₅ => exact ⟨p, k₀, n, t, _, _, _, rfl, f₁, f₂, f₃, fun h => e₃ (h ▸ f₄), f₅⟩
            | elsewhere e f₁ f₂ f₃ f₄ f₅ => exact Wrong.more ⟨_, _, _, _, _, _, _, e, f₁, f₂, f₃, f₄, f₅⟩ _
  have spot_ : ∀ {q q' : Place} {before x b p}, q'.root = q.root → Spot c m ⟨q.root, before⟩ x b p → Spot c m ⟨q'.root, before⟩ x b p :=
    fun e hs => ⟨by simpa [e] using hs.root, hs.starts, hs.fits⟩
  refine ⟨⟨h.counts, tidy, fun x hx => h.bound x (h₁ x hx), fun x hx => h.some_ x (h₁ x hx), fun x v hx => h.bits x v (h₁ x hx), fun x hx => h.pointer x (hu hx), ?_,
    h.around, h.rooted, ?_, ?_, ?_, fun x v hx => h.self x v (hu hx), ?_, fun q hq => h.alone q (h₅ q hq), ?_, ?_, ?_, h.outerBits, fun x w hx => h.given x w (hu hx)⟩,
    fun x hb ho hx => h.dead x hb ho fun hs => hx (h₄ x hs ho), h.allBits⟩
  · intro x v hx hp hv
    refine (h.data x v (hu hx) hp hv).imp (fun h => h) fun ⟨p, hp⟩ => ?_
    obtain ⟨p', hp'⟩ := k₆ x p (hnot hx.1) hp
    exact ⟨p', h₃ _ hp' hx.1⟩
  · intro x v a hx hv ha
    obtain ⟨w, ho⟩ := h.opens x v a (hu hx) hv ha
    refine ⟨w, ho.points, fun hr => ?_, ho.content, ho.data, ho.var, ho.bits, ho.free⟩
    exact usable_ hx ho.points.1 (h.own x w _ (hu hx) (ho.usable hr) ⟨v, a, hv, ha, ho.points⟩ (root_kind ho.points.1 hr)) hr (ho.usable hr)
  · exact fun x w y hx hy hh hk => from_ hx hy (h.own x w y (hu hx) (hu hy) hh hk)
  · exact fun x w y b hx hy hn hh hb => (h.pairs x w y b (hu hx) (hu hy) hn hh hb).imp (from_ hx hy) fun h => ⟨from_ hy hx h.1, h.2⟩
  · intro x v u hx hv hu'
    refine (h.sources x v u (hu hx) hv hu').imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs.root, fun hr => ?_, hs.holds, fun y hy hk => from_ hx hy (hs.own y (hu hy) hk),
      fun y b hy hn hb => from_ hx hy (hs.others y b (hu hy) hn hb), hs.self, fun a ha => hs.alone a (ha.imp (fun h => h) fun ⟨q, hq, h'⟩ => ⟨q, h₅ q hq, h'⟩), hs.outer⟩
    exact usable_ hx hs.root (hs.own _ (hs.usable hr) (root_kind hs.root hr)) hr (hs.usable hr)
  · -- What is known about the case is enough, or the value cannot be there.
    intro f hf x l hr hl
    have facts : ∀ f ∈ k.cases, f.1.root = some x → CaseOk c m l x f.1.path f.2 := fun f hf hr => h.cases f (k₄ f hf) x l hr hl
    have := ok_unless (ok_forAll h₆ f hf)
    obtain ⟨⟨root, path⟩, cases₀⟩ := f
    dsimp only at hr this ⊢
    subst hr
    rcases Bool.or_eq_true _ _ ▸ this with h₇ | h₇
    · cases hl : k.cases.lookup ⟨some x, path⟩ with
      | none => rw [hl] at h₇; cases h₇
      | some found =>
        rw [hl] at h₇
        have hall : ∀ y ∈ found, y ∈ cases₀ := by simpa using h₇
        cases facts _ (mem_of_lookup hl) rfl with
        | here e₁ e₂ e₃ e₄ e₅ => exact .here e₁ e₂ e₃ (hall _ e₄) e₅
        | elsewhere e₀ e₁ e₂ e₃ e₄ e₅ => exact .elsewhere e₀ e₁ e₂ e₃ e₄ e₅
    · obtain ⟨_, _, _, _, _, _, _, e₀, e₁, e₂, e₃, e₄, e₅⟩ := excluded_wrong facts h₇
      exact .elsewhere e₀ e₁ e₂ e₃ e₄ e₅
  · intro q before hq x b p hs y b' hy hn hb hle
    obtain ⟨q', e, hq'⟩ := fact hq
    refine (h.apt q' before hq' x b p (spot_ e hs) y b' (hu hy) hn hb hle).imp (fun h => h) fun h => from_ (tidy.fact hq.mem hs.root) hy h
  · intro q before hq j hj x w hx hh
    obtain ⟨q', _, hq'⟩ := fact hq
    exact h.numbers q' before hq' j hj x w (hu hx) hh

/-! ## Where a block ends -/

theorem contains_overlaps {a b : Place} (h : a.contains b = true) : a.overlaps b = true := by
  simp only [Place.contains, Place.overlaps, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, fun hd => by rcases h.2 with h | h <;> rw [hd] at h <;> cases h⟩

/-- Nobody who can change what is on the way to a place comes from there, after it was read. -/
theorem quiet_apt (h : Inv₀ c extra m s) {place : Place} {u : Use} (hq : Quiet s place u) {before : List Step} (hb : before <+: place.path) {x : Nat} (hx : Usable s x) {b : Way}
    {p : List Step} (hs : Spot c m ⟨place.root, before⟩ x b p) : Apt c m s x b (b.more p) := by
  intro y b' hy hn hh hle
  have apart : From s true y b' x true b → False := by
    rintro (h' | ⟨_, z, k, q, h₁, h₂, h₃, h₄⟩)
    · rcases Way.le.or hle (b.le_more p) with h'' | h''
      · exact h'.1 h''
      · exact h'.2 h''
    · obtain ⟨q', h₅, h₆, _⟩ := h₄ rfl
      have hpre := Way.more_le_more.mp (h₆.le_trans hle)
      have hr : place.root = some x := hs.root
      have hc := contains_of_prefix (p := ⟨some x, q⟩) (q := ⟨some x, before⟩) rfl h₅ hs.fits hpre
      obtain ⟨t, ht⟩ := hb
      have hc := contains_overlaps (contains_more (t := t) hc)
      have := hq z _ (h₁.usable h.tidy.linked hy) h₂
      rw [conflicts_of (l := ⟨k, ⟨some x, q⟩⟩) (by obtain ⟨r, path⟩ := place; dsimp only at hr ht; subst hr; rw [ht] at hc; exact hc) (.inr (h₃ rfl))] at this
      cases this
  rcases hs.starts with hk | ⟨hp, hh'⟩
  · exact (apart (h.own y b' x hy hx hh hk)).elim
  · refine ⟨hp, ?_⟩
    rcases h.pairs x b y b' hx hy (Ne.symm hn) hh' hh with h' | ⟨h', _⟩
    · exact h'
    · rw [hp] at h'; exact (apart h').elim

theorem quiet_numbers (h : Inv₀ c extra m s) {place : Place} {u : Use} (hq : Quiet s place u) {j : Nat} (huj : Usable s j) (hj : place.isIndexedBy j = true) {x : Nat} {w : Way}
    (hx : Usable s x) (hh : Has c m x w) : w.root ≠ c.slot j := by
  intro e
  have hk : (c.var j).kind = .owned := by
    obtain ⟨_, _, _, _, hp⟩ := hh
    have := hp.1; rw [e] at this; exact Ctx.isRoot_slot this
  rcases h.own x w j hx huj hh hk with h' | ⟨_, z, k, q', h₁, h₂, h₃, _⟩
  · exact h'.2 ⟨e.symm, List.nil_prefix⟩
  · have := hq z _ (h₁.usable h.tidy.linked hx) h₂
    have h₃ := h₃ rfl
    cases u <;> cases k <;> simp_all [Loan.conflicts]

/-- To learn which case a value has. -/
theorem Inv.learn (h : Inv c extra m s) {place : Place} {u : Use} (hq : Quiet s place u) (hvars : ∀ j, place.mentions j = true → Usable s j) {possible : List Nat}
    (hc : ∀ x l, place.root = some x → m.start c x = .ok l → CaseOk c m l x place.path possible) :
    Inv c extra m { s with cases := (place, possible) :: s.cases.filter (·.1 ≠ place) } := by
  have star : ∀ {y z}, Star s y z → Star { s with cases := (place, possible) :: s.cases.filter (·.1 ≠ place) } y z := by
    intro y z hst
    induction hst with
    | refl => exact .refl
    | step h₁ h₂ _ ih => exact .step h₁ h₂ ih
  have from_ : ∀ {f y w x' g b'}, From s f y w x' g b' → From { s with cases := (place, possible) :: s.cases.filter (·.1 ≠ place) } f y w x' g b' :=
    fun h => h.imp (fun h => h) fun ⟨h₀, z, k, q, h₁, h₂⟩ => ⟨h₀, z, k, q, star h₁, h₂⟩
  have fact : ∀ {q before}, IsFact c m { s with cases := (place, possible) :: s.cases.filter (·.1 ≠ place) } q before → IsFact c m s q before ∨ q = place ∧ before <+: place.path := by
    rintro q before (hq | ⟨hq, hb, hr⟩)
    · exact .inl (.inl hq)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .inr ⟨rfl, hb⟩
      · exact .inl (.inr ⟨List.mem_map.mpr ⟨f, of_filter hf, rfl⟩, hb, hr⟩)
  refine ⟨⟨h.counts, ⟨h.tidy.linked, ?_⟩, h.bound, h.some_, h.bits, h.pointer, h.data, h.around, h.rooted, ?_, ?_, ?_, h.self, ?_, h.alone, ?_, ?_, ?_, h.outerBits, h.given⟩, h.dead, h.allBits⟩
  · rintro q (hq' | hq') j hj
    · exact h.tidy.valid q (.inl hq') j hj
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq'
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hvars j hj
      · exact h.tidy.valid f.1 (.inr (List.mem_map.mpr ⟨f, of_filter hf, rfl⟩)) j hj
  · intro id v a hid hv ha
    obtain ⟨w, ho⟩ := h.opens id v a hid hv ha
    exact ⟨w, ho.points, ho.usable, ho.content, ho.data, ho.var, ho.bits, ho.free⟩
  · exact fun y w z hy hz hh hk => from_ (h.own y w z hy hz hh hk)
  · exact fun y w z b' hy hz hn hh hb => (h.pairs y w z b' hy hz hn hh hb).imp from_ fun h => ⟨from_ h.1, h.2⟩
  · intro y v u hy hv hu
    exact (h.sources y v u hy hv hu).imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs.root, hs.usable, hs.holds, fun z hz hk => from_ (hs.own z hz hk),
      fun z b' hz hn hb => from_ (hs.others z b' hz hn hb), hs.self, hs.alone, hs.outer⟩
  · intro f hf x l hr hl
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hc x l hr hl
    · exact h.cases f (of_filter hf) x l hr hl
  · intro q before hq' x b p hs y b' hy hn hb hle
    rcases fact hq' with hq' | ⟨rfl, hbf⟩
    · exact (h.apt q before hq' x b p hs y b' hy hn hb hle).imp (fun h => h) from_
    · exact (quiet_apt h.toInv₀ hq hbf (hvars x (mentions_root hs.root)) hs y b' hy hn hb hle).imp (fun h => h) from_
  · intro q before hq' j hj x w hx hh
    rcases fact hq' with hq' | ⟨rfl, hbf⟩
    · exact h.numbers q before hq' j hj x w hx hh
    · have hj := indexed_iff.mpr (hbf.subset hj)
      exact quiet_numbers h.toInv₀ hq (hvars j (by simp [Place.mentions, hj])) hj hx hh

theorem switch_sound (h : Inv c extra m s) {yes no : Nat} {place : Place} {cases₀ : List Nat} {last : Option Op} {next : List (Nat × State)}
    (hc : ending c s last (.switch yes no place cases₀) = .ok next) :
    (∀ e, m.caseAt c place = .error e → e ≠ .memory) ∧ ∀ found, m.caseAt c place = .ok found →
      ∃ s₂, Inv c extra m s₂ ∧ (if cases₀.contains found then yes else no, s₂) ∈ next := by
  obtain ⟨ty, h₁, h₂⟩ := ok_bind hc
  obtain ⟨id, known, hroot, hu, _, hw⟩ := read_ok h₁
  obtain ⟨o, ho, hfine⟩ := h.start hu
  obtain ⟨he, hok⟩ := go_sound h.toInv₀ ho hfine hw
  have hty := walk_type hw
  have hloc : m.locate c false place = m.go c false o (c.var id).ty place.path := by simp [Mem.locate, hroot, ho, bind, Except.bind]
  have hplace : placeType c place = some ty := type_of_read h₁
  split at h₂
  · rename_i tag all hshape
    rw [hroot, Option.getD_some, hw] at h₂
    obtain ⟨_, hk, h₂⟩ := ok_bind h₂
    cases hk
    obtain ⟨s₁, h₃, h₂⟩ := ok_bind h₂
    have h₂ := ok_pure h₂
    obtain ⟨hless, hquiet, hvars⟩ := use_ok h₃
    constructor
    · intro e h'
      rcases run_error h' with h' | ⟨loc, hg, h'⟩
      · rw [hloc] at h'; exact he e h'
      · rw [hloc] at hg
        simp only [hplace] at h'
        rcases run_error h' with h' | ⟨v, hv, h'⟩
        · rintro rfl; exact at_fine (hok loc hg) h'
        · split at h'
          · split at h' <;> cases h'; nofun
          · cases h'; nofun
    · intro found hf
      obtain ⟨loc, hg, hf⟩ := run_ok hf
      rw [hloc] at hg
      simp only [hplace] at hf
      obtain ⟨t, h₄, h₅⟩ := tag_is hg hf
      have facts : ∀ f ∈ s.cases, f.1.root = some id → CaseOk c m o id f.1.path f.2 := fun f hf hr => h.cases f hf id o hr ho
      have hin : found ∈ known.getD (List.range all.length) := by
        cases known with
        | some ks => exact known_sound facts hw hg h₄ h₅
        | none =>
          obtain ⟨_, _, _, e₁, e₂, _⟩ := caseOf_spec h₅
          rw [hshape] at e₁; cases e₁
          by_cases hlt : found < all.length
          · simpa using hlt
          · rw [List.getElem?_eq_none (by omega)] at e₂; cases e₂
      have learn : ∀ possible, found ∈ possible → Inv c extra m { s₁ with cases := (place, possible) :: s₁.cases.filter (·.1 ≠ place) } := by
        intro possible hp
        refine (h.less hless).learn hquiet hvars fun x l hr hl => ?_
        rw [hroot] at hr; cases hr
        rw [ho] at hl; cases hl
        exact .here hty h₄ h₅ hp (go_seen hg)
      subst h₂
      by_cases hcon : cases₀.contains found = true
      · refine ⟨_, learn _ (List.mem_filter.mpr ⟨hin, hcon⟩), ?_⟩
        rw [if_pos hcon]; simp
      · refine ⟨_, learn ((known.getD (List.range all.length)).filter (!cases₀.contains ·)) (List.mem_filter.mpr ⟨hin, by simp only [Bool.not_eq_true] at hcon; rw [hcon]; rfl⟩), ?_⟩
        rw [if_neg hcon]; simp
  · cases h₂

/-- What contradicts itself is never true. -/
theorem no_contradiction (h : Inv c extra m s) : (s.cases.any fun (place, cases) => cases.isEmpty && (Mir.read c s place).isOk) = false := by
  cases hany : s.cases.any fun (place, cases) => cases.isEmpty && (Mir.read c s place).isOk with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨⟨place, cases₀⟩, hf, h₁⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h₁
    obtain ⟨rfl, h₂⟩ := h₁
    cases hr : Mir.read c s place with
    | error e => rw [hr] at h₂; cases h₂
    | ok ty =>
      obtain ⟨id, known, hroot, hu, _, hw⟩ := read_ok hr
      obtain ⟨o, ho, _⟩ := h.start hu
      have facts : ∀ f ∈ s.cases, f.1.root = some id → CaseOk c m o id f.1.path f.2 := fun f hf hr => h.cases f hf id o hr ho
      cases facts _ hf hroot with
      | here _ _ _ h₄ _ => cases h₄
      | elsewhere e₀ e₁ e₂ e₃ e₄ e₅ => exact never_in_wrong facts hw ⟨_, _, _, _, _, _, _, e₀, e₁, e₂, e₃, e₄, e₅⟩

end Mir
