import Mir.Unique

/-!
The values that a variable can get, except for what others give.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat} {loans : List Loan}

theorem Via.mono {f g : Bool} {w b : Way} {y : Nat} (h : Via s loans f w y g b) {loans' : List Loan} (hl : ∀ l ∈ loans, l ∈ loans') : Via s loans' f w y g b :=
  h.imp (fun h => h) fun ⟨h₀, h⟩ => ⟨h₀, h.imp (fun ⟨k, p, h₁, h₂⟩ => ⟨k, p, hl _ h₁, h₂⟩) fun ⟨l, h₁, h₂⟩ => ⟨l, hl l h₁, h₂⟩⟩

theorem Via.weaken {f g : Bool} {w b : Way} {y : Nat} (h : Via s loans f w y g b) (hl : Less c s s') (ht : Tidy s) (hr : ∀ l ∈ loans, ∀ x, l.place.root = some x → Usable s' x) :
    Via s' loans f w y g b := by
  refine h.imp (fun h => h) fun ⟨h₀, h⟩ => ⟨h₀, h.imp (fun h => h) ?_⟩
  rintro ⟨l, h₁, x, z, k, p, h₂, h₃, h₄, h₅⟩
  obtain ⟨h₆, h₇⟩ := h₃.weaken hl.toWeaker₀ (hl.tidy ht).linked (hr l h₁ x h₂)
  exact ⟨l, h₁, x, z, k, p, h₂, h₆, hl.loans _ _ h₇ h₄, h₅⟩

/-- What a new value comes from can still be used. -/
theorem Via.usable {f : Bool} {w : Way} {r : Nat} (h : Via s loans f w r true ⟨c.slot r, []⟩) (hw : c.slot r = w.root) (ht : Tidy s)
    (hr : ∀ l ∈ loans, ∀ x, l.place.root = some x → Usable s x) : Usable s r := by
  rcases h with h | ⟨_, ⟨k, p, h₁, _⟩ | ⟨l, h₁, x, z, k, p, h₂, h₃, h₄, _⟩⟩
  · exact absurd ⟨hw, List.nil_prefix⟩ h.2
  · exact hr _ h₁ r rfl
  · exact ht.linked _ _ _ (h₃.usable ht.linked (hr l h₁ x h₂)) h₄ rfl

theorem NewSource.weaken {all v : V} {w : Way} (h : NewSource c m s loans all v w) (hl : Less c s s') (ht : Tidy s) (hr : ∀ l ∈ loans, ∀ x, l.place.root = some x → Usable s' x) :
    NewSource c m s' loans all v w where
  root := h.root
  usable ho := ((h.own _ (h.usable ho) (root_kind h.root ho)).weaken hl ht hr).usable (slot_sub ho) (hl.tidy ht) hr
  holds := h.holds
  own y hy hk := (h.own y (hl.usable y hy) hk).weaken hl ht hr
  others y b hy hb := (h.others y b (hl.usable y hy) hb).weaken hl ht hr
  self := h.self
  alone a ha := h.alone a (ha.imp (fun h => h) fun ⟨q, hq, h⟩ => ⟨q, hl.alone q hq, h⟩)
  outer := h.outer

theorem NewSource.mono {all v : V} {w : Way} (h : NewSource c m s loans all v w) {loans' : List Loan} (hl : ∀ l ∈ loans, l ∈ loans') : NewSource c m s loans' all v w :=
  ⟨h.root, h.usable, h.holds, fun y hy hk => (h.own y hy hk).mono hl, fun y b hy hb => (h.others y b hy hb).mono hl, h.self, h.alone, h.outer⟩

theorem NewOpen.mono {a : Address} {w : Way} (h : NewOpen c m s loans a w) {loans' : List Loan} (hl : ∀ l ∈ loans, l ∈ loans') : NewOpen c m s loans' a w :=
  ⟨h.toOpen, h.others, fun y hy hk => (h.own y hy hk).mono hl, fun y b hy hb => (h.has y b hy hb).mono hl⟩

theorem New.mono {t : Nat} {v : V} (h : New c m s t v loans) {loans' : List Loan} (hl : ∀ l, l ∈ loans ↔ l ∈ loans') : New c m s t v loans' :=
  ⟨h.pointer, fun hp => (h.data hp).imp (fun h => h) fun ⟨p, hp⟩ => ⟨p, (hl _).mp hp⟩, h.bits, fun l hl' => h.roots l ((hl l).mpr hl'),
    fun a ha => (h.opens a ha).imp fun _ h => h.mono fun l h => (hl l).mp h, h.self,
    fun u hu => (h.sources u hu).imp (fun h => h) fun ⟨w, h⟩ => ⟨w, h.mono fun l h => (hl l).mp h⟩, h.seen, h.given⟩

/-- A function that somebody has, for whoever gets it as well. -/
theorem function_sources (h : Inv₀ c extra m s) {x : Nat} (hx : Usable s x) (hpx : c.isPointer x = false) {use : Use} (hq : Quiet s ⟨some x, []⟩ use)
    (halone : ∀ q ∈ s.alone, q.root ≠ some x) {v : V} (hv : m.loc (c.slot x) = some v) {k : LoanKind} (hl : ⟨k, ⟨some x, []⟩⟩ ∈ loans) :
    ∀ u ∈ v :: v.views, u.refs = [] ∨ ∃ w, NewSource c m s loans v u w ∧ Sight c m s ⟨some x, []⟩ x w := by
  have has : ∀ a ∈ v.addrs, ∀ b, Points c m b a → Has c m x b := fun a ha b hb => ⟨v, a, hv, ha, hb⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · by_cases hk : (c.var x).kind = .owned
    · right
      have ended : ∀ {y g b b'}, Usable s y → From s true y b' x g b → Sep b' b := fun hy hf => hf.whole h.tidy.linked hy hq (.inr rfl) rfl rfl
      have mine : ∀ b, Has c m x b → Sep ⟨c.slot x, []⟩ b := by
        rintro b ⟨v', a, hv', ha, hp⟩
        refine sep_roots fun e => ?_
        obtain ⟨w, ho⟩ := h.opens x v' a hx hv' ha
        cases ho.points.unique h.counts hp
        have := ho.data v' (by rw [← show c.slot x = b.root from e]; exact hv')
        rw [not_data ha] at this; cases this
      have small : ∀ a : Way, a.root < c.off → a.root ≠ c.slot x := by intro a ha; simp only [Site.slot]; omega
      refine ⟨⟨c.slot x, []⟩, ⟨Ctx.isRoot_own (h.bound x hx.1) hk, fun _ => by simpa [Site.slot] using hx, Holds.start hv, ?_, ?_, fun a ha b hb => mine b (has a ha b hb), ?_, ?_⟩, .inl ⟨⟨c.slot x, []⟩, [], ⟨rfl, .own hk, .nil⟩, by simp⟩⟩
      · intro y hy hky
        by_cases hyx : y = x
        · subst hyx
          exact .inr ⟨Way.le_refl _, .inl ⟨k, [], hl, by nofun, fun _ => ⟨[], .nil, Way.le_refl _, fun _ => rfl⟩⟩⟩
        · exact .inl (sep_roots fun e => hyx (slot_inj e).symm)
      · intro y b hy hb
        by_cases hyx : y = x
        · subst hyx; exact .inl (mine b hb)
        · exact .inl (ended hy (h.own y b x hy hx hb hk)).symm
      · rintro a (ha | ⟨q, hq', y, b, p, hs, rfl⟩) hle
        · exact small a (h.rooted.alone a ha).1 hle.1.symm
        · have hy := h.tidy.fact (.inl hq') hs.root
          rcases hs.starts with hky | ⟨hp, hh⟩
          · have : y = x := (slot_inj hle.1).symm
            subst this; exact halone q hq' hs.root
          · exact (ended hy (h.own y b x hy hx hh hk)).2 ⟨hle.1, List.nil_prefix⟩
      · intro a ha; exact .inr (sep_roots fun e => small a (h.rooted.way a ha).1 e.symm)
    · have hs' : u ∈ sourcesOf c x u := by simp [sourcesOf, hk, hpx]
      exact (h.sources x u u hx hv hs').imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs.again has hl rfl, .inr ⟨u, u, w, [], hv, hs', hs, by simp⟩⟩
  · have hs' : u ∈ sourcesOf c x v := by simp [sourcesOf, hu]
    exact (h.sources x v u hx hv hs').imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs.again has hl rfl, .inr ⟨v, u, w, [], hv, hs', hs, by simp⟩⟩

/-- Nobody else has a fact about a variable that is looked at. -/
theorem Clear.alone_root {x : Nat} {u : Use} (hc : Clear s ⟨some x, []⟩ u) : ∀ q ∈ s.alone, q.root ≠ some x := by
  intro q hq hqr
  have := (hc.alone q hq).1
  obtain ⟨r, path⟩ := q
  dsimp only at hqr; subst hqr
  simp [Place.contains, bare, relation] at this

/-- What is in a place with a function that is lent. It can have functions of others in it, but no addresses. -/
theorem lent_source (h : Inv₀ c extra m s) {place : Place} {x : Nat} (hr : place.root = some x) (hu : Usable s x) {o : Loc} (ho : m.start c x = .ok o) {p : List Step}
    (hfit : Fits (c.now m) place.path p) {v : V} (hh : Holds m o p v) {u : Use} (hc : Clear s place u) (hcar : s.carries place = false ∨ c.isPointer x = true)
    (hpath : place.path = [] ∨ c.isLent place = false) (hlent : c.isLent place = true) {k : LoanKind} (hl : ⟨k, place⟩ ∈ loans) :
    v.addrs = [] ∧ ∀ u ∈ v :: v.views, u.refs = [] ∨ ∃ w, NewSource c m s loans v u w ∧ Sight c m s place x w := by
  have hplace : place = ⟨some x, []⟩ := by cases place; simp_all
  subst hplace
  have hlx : (c.var x).isLent = true := by simpa [Context.isLent] using hlent
  have hpx : c.isPointer x = false := by simp [Context.isPointer, hlx]
  cases hfit
  have : o = home (c.slot x) := by simpa [Mem.start, hpx, pure, Except.pure] using ho.symm
  subst this
  have hv := holds_start.mp hh
  refine ⟨?_, function_sources h hu hpx hc.loans hc.alone_root hv hl⟩
  rcases h.data x v hu hpx hv with (hd | ⟨_, ha⟩) | ⟨q, hq⟩
  · exact data_addrs hd
  · exact ha
  · have := hcar.resolve_right (by simp [hpx])
    rw [(carries_iff rfl).mpr ⟨q, hq⟩] at this; cases this

/-- What is true about a value that was made for a variable. -/
def ValueSound (c : Ctx) (extra : Nat → Nat) (m : Mem) (s' : State) (t : Nat) (loans : List Loan) (r : Run (Mem × V)) : Prop :=
  (∀ e, r = .error e → e ≠ .memory) ∧ ∀ m' v, r = .ok (m', v) → m'.pending = m.pending ∧
    ∃ given, Inv c given m' s' ∧ ((c.isPointer t = false → c.counted (c.var t).ty = false → v.isBits = true) →
      (∀ a, given a = extra a + if (c.var t).kind = .owned then occ a v else 0) ∧
      ∀ s₀, Less c s' s₀ → (∀ l ∈ loans, ∀ x, l.place.root = some x → Usable s₀ x) → New c m' s₀ t v loans)

/-- Data that belongs to nobody else. -/
theorem data_sound {t : Nat} {m₁ : Mem} {v : V} (hk : (c.var t).kind = .owned ∨ (c.var t).kind = .borrowed ∧ c.counted (c.var t).ty = false)
    (h : Inv c (fun a => extra a + occ a v) m₁ s') (hp : m₁.pending = m.pending) (hd : v.isData = true) : ValueSound c extra m s' t [] (pure (m₁, v)) := by
  have hnp : c.isPointer t = false := by rcases hk with hk | ⟨hk, _⟩ <;> simp [Context.isPointer, hk]
  refine ⟨fun e he => (run_no_error he).elim, fun m' v' he => ?_⟩
  cases run_pure he
  refine ⟨hp, _, h, fun hbits => ⟨fun a => ?_, fun s₀ h₀ _ => new_data (h.less h₀).toInv₀ (by simp) hd ?_ hnp (hbits hnp)⟩⟩
  · rcases hk with hk | ⟨hk, hc⟩
    · simp [hk]
    · simp [hk, (isBits_spec (hbits hnp hc)).2 a]
  · rcases hk with hk | ⟨hk, hc⟩
    · exact .inl hk
    · exact .inr (isBits_refs (hbits hnp hc))

theorem ValueSound.bind {t : Nat} {α : Type} {x : Run α} {f : α → Run (Mem × V)} (he : ∀ e, x = .error e → e ≠ .memory)
    (h : ∀ a, x = .ok a → ValueSound c extra m s' t loans (f a)) : ValueSound c extra m s' t loans (x >>= f) := by
  cases hx : x with
  | error e => exact ⟨fun e' h' => (by cases h'; exact he e hx), fun m' v h' => by cases h'⟩
  | ok a => exact h a hx

/-- To borrow what is in a place. -/
theorem borrow_sound (h : Inv c extra m s) {t : Nat} (hk : (c.var t).kind = .borrowed) {place : Place} {ty : Nat} (hread : Mir.read c s place = .ok ty)
    (hl : look c s place = .ok s') (hlt : (c.var t).isLent = true ∨ c.isLent place = false) {x : Nat} (hr : place.root = some x) :
    ValueSound c extra m s' t (if s.carries place then [⟨.changes, place⟩] else if c.isLent place then [⟨.like, place⟩] else if (c.var x).kind = .borrowed then (s.loans.filter (·.1 = x)).map fun (_, loan) =>
      if loan.kind = .like then { loan with place := ⟨loan.place.root, loan.place.path ++ place.path⟩ } else loan else [⟨.like, place⟩]) (do pure (m, ← m.read c place)) := by
  obtain ⟨x', o, hr', hu, ho, _, he, hok⟩ := read_sound h.toInv₀ hread
  rw [hr] at hr'; cases hr'
  obtain ⟨hless, hclear, husable, hquiet⟩ := look_ok hl
  have hI := h.less hless
  have hux := husable x (mentions_root hr)
  have hnp : c.isPointer t = false := by simp [Context.isPointer, hk]
  refine ⟨fun e h' => ?_, fun m' v h' => ?_⟩
  · rcases run_error h' with h' | ⟨_, _, h'⟩
    · exact he e h'
    · exact (run_no_error h').elim
  obtain ⟨v', hv, h'⟩ := run_ok h'
  cases run_pure h'
  obtain ⟨⟨p, hfit, hh⟩, _⟩ := hok _ hv
  refine ⟨rfl, extra, hI, fun hbits => ⟨fun a => by simp [hk], fun s₀ h₀ hroots => ?_⟩⟩
  have only : ∀ u ∈ sourcesOf c t v, u = v ∨ u ∈ v.views := by
    intro u hu; simpa [sourcesOf, hk, hnp] using hu
  -- Without a function, there is only one source.
  have plain_ : v.isData = true → (v.refs = [] ∨ ∃ w, NewSource c m s₀ (if s.carries place then [⟨.changes, place⟩] else if c.isLent place then [⟨.like, place⟩] else if (c.var x).kind = .borrowed then
      (s.loans.filter (·.1 = x)).map fun (_, loan) => if loan.kind = .like then { loan with place := ⟨loan.place.root, loan.place.path ++ place.path⟩ } else loan
      else [⟨.like, place⟩]) v v w) → New c m s₀ t v (if s.carries place then [⟨.changes, place⟩] else if c.isLent place then [⟨.like, place⟩] else if (c.var x).kind = .borrowed then
      (s.loans.filter (·.1 = x)).map fun (_, loan) => if loan.kind = .like then { loan with place := ⟨loan.place.root, loan.place.path ++ place.path⟩ } else loan
      else [⟨.like, place⟩]) := by
    intro hd hs
    refine ⟨fun h => (by rw [hnp] at h; cases h), fun _ => .inl (.inl hd), fun _ => hbits hnp, hroots, by simp [data_addrs hd], by simp [data_addrs hd], ?_, seen_data (hI.less h₀).toInv₀ hd, fun h => by rw [hnp] at h; cases h⟩
    intro u hu
    rcases only u hu with rfl | hu
    · exact hs
    · simp [data_views hd] at hu
  cases hcar : s.carries place with
  | false =>
    cases hlent : c.isLent place with
    | true =>
      rw [hcar, hlent] at hroots
      simp only [Bool.false_eq_true, if_false, if_true] at hroots ⊢
      have hI₀ := hI.less h₀
      obtain ⟨_, _, _, _, hpath, _⟩ := read_ok hread
      obtain ⟨ha, hs⟩ := lent_source hI₀.toInv₀ hr (hroots _ (List.mem_singleton.mpr rfl) x hr) ho hfit hh (hclear.weaken h₀) (.inl ((hless.trans h₀).carries hcar))
        (hpath.imp (fun h => h) And.right) hlent (List.mem_singleton.mpr rfl)
      refine ⟨fun h => (by rw [hnp] at h; cases h), fun _ => .inl (.inr ⟨hlt.resolve_right (by simp [hlent]), ha⟩), fun _ => hbits hnp, hroots, by simp [ha], by simp [ha],
        fun u hu => ?_, seen_of hI₀.toInv₀ (by simp [ha]), fun h => by rw [hnp] at h; cases h⟩
      exact (hs u ((only u hu).elim (fun h => by simp [h]) fun h => List.mem_cons_of_mem _ h)).imp (fun h => h) fun ⟨w, h, _⟩ => ⟨w, h⟩
    | false =>
    obtain ⟨hd, hs⟩ := read_source hI.toInv₀ hr hux ho hfit hh hclear (hless.carries hcar) hlent
    rw [hcar, hlent] at plain_ hroots
    simp only [Bool.false_eq_true, if_false] at plain_ hroots ⊢
    refine plain_ hd (hs.imp (fun h => h) fun ⟨w, hs, _⟩ => ⟨w, (hs.mono ?_).weaken h₀ hI.tidy hroots⟩)
    intro l hl'
    simp only [seenLoans, hr] at hl'
    split at hl' <;> rename_i hkx
    · rw [if_pos hkx]
      obtain ⟨⟨y, l'⟩, h₁, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨h₂, h₃⟩ := List.mem_filter.mp h₁
      exact List.mem_map.mpr ⟨(y, l'), List.mem_filter.mpr ⟨hless.fewer _ h₂, h₃⟩, rfl⟩
    · rw [if_neg hkx]; exact hl'
  | true =>
    rw [hcar] at plain_ hroots
    simp only [if_true] at plain_ hroots ⊢
    have hu₀ : Usable s₀ x := hroots _ (List.mem_singleton.mpr rfl) x hr
    have hI₀ := hI.less h₀
    cases hpx : c.isPointer x with
    | true =>
      obtain ⟨b, l, hs, hl, hroot, hf⟩ := start_way hI₀.toInv₀ hu₀ (.inr hpx)
      rw [ho] at hl; cases hl
      have hspots : Spots c m s₀ place x b p := ⟨⟨hr, hs, hfit⟩, hu₀, fun h => by rw [hpx] at h; cases h⟩
      have hh := (holds_from (follow_weaken hf)).mp hh
      have hd : v.isData = true := by
        cases hv₀ : m.loc b.root with
        | some u => exact holds_data hI.counts hv₀ ((hspots.rooted hI₀.toInv₀).2.2 u hv₀) hh
        | none => exact (nothing_there hv₀ hh).elim
      exact plain_ hd (.inr ⟨_, hspots.source hI₀.toInv₀ (hclear.weaken h₀) hh (data_addrs hd) (List.mem_singleton.mpr rfl)⟩)
    | false =>
      obtain ⟨_, _, hr', _, hpath, _⟩ := read_ok hread
      rw [hr] at hr'; cases hr'
      have hpath : place.path = [] := hpath.resolve_right (by simp [hcar])
      have hplace : place = ⟨some x, []⟩ := by cases place; simp_all
      subst hplace
      cases hfit
      have : o = home (c.slot x) := by simpa [Mem.start, hpx, pure, Except.pure] using ho.symm
      subst this
      have hv₀ := holds_start.mp hh
      have hq := (hquiet hcar).weaken h₀
      have hmem : (⟨.changes, ⟨some x, []⟩⟩ : Loan) ∈ [(⟨.changes, ⟨some x, []⟩⟩ : Loan)] := List.mem_singleton.mpr rfl
      have again := fun a ha => Open.again hI₀.toInv₀ hu₀ hpx hq hv₀ (a := a) ha hmem (by nofun)
      refine ⟨fun h => (by rw [hnp] at h; cases h), fun _ => .inr ⟨_, hmem⟩, fun _ => hbits hnp, hroots,
        fun a ha => (again a ha).imp fun _ h => h.1, hI₀.self x v hu₀ hv₀, fun u hu => ?_, seen_of hI₀.toInv₀ (fun a ha b hb => by
          obtain ⟨w, h₁, h₂⟩ := again a ha; cases h₁.points.unique hI₀.counts hb; exact h₂), fun h => by rw [hnp] at h; cases h⟩
      refine (function_sources hI₀.toInv₀ hu₀ hpx hq (hclear.weaken h₀).alone_root hv₀ hmem u ((only u hu).elim (fun h => by simp [h]) fun h => List.mem_cons_of_mem _ h)).imp
        (fun h => h) fun ⟨w, h, _⟩ => ⟨w, h⟩
/-- To take the address of a place. -/
theorem address_sound (h : Inv c extra m s) {t : Nat} (hp : c.isPointer t = true) {place : Place} {ty : Nat} (hw : Mir.write c s place = .ok ty)
    (hcar : s.carries place = false) (hc : change c s place = .ok s') : ValueSound c extra m s' t [⟨.at, place⟩] (do pure (m, ← m.address c place)) := by
  obtain ⟨x, b, hr, hu, hs, hbr, _, hlerr, hlok⟩ := write_sound h.toInv₀ hw
  obtain ⟨hless, hclear, husable⟩ := change_ok hc
  have hkt : (c.var t).kind ≠ .owned := fun h' => by rw [not_pointer h'] at hp; cases hp
  refine ⟨fun e h' => ?_, fun m' v h' => ?_⟩
  · rcases run_error h' with h' | ⟨_, _, h'⟩
    · rcases run_error h' with h' | ⟨loc, hloc, h'⟩
      · exact hlerr e h'
      · rcases run_error h' with h' | ⟨u, hu, h'⟩
        · rintro rfl; exact at_fine (hlok loc hloc).2.1 h'
        · rcases run_error h' with h' | ⟨_, _, h'⟩
          · rw [(need_error h').2]; nofun
          · exact (run_no_error h').elim
    · exact (run_no_error h').elim
  · obtain ⟨v', hv, h'⟩ := run_ok h'
    cases run_pure h'
    obtain ⟨loc, hloc, hv⟩ := run_ok hv
    obtain ⟨u, hat, hv⟩ := run_ok hv
    obtain ⟨_, ht, hv⟩ := run_ok hv
    have hv := run_pure hv
    subst hv
    obtain ⟨_, _, p, hfit, hf⟩ := hlok loc hloc
    refine ⟨rfl, extra, h.less hless, fun _ => ⟨fun a => by simp [hkt], fun s₀ h₀ hroots => ?_⟩⟩
    have hI₀ := h.less (hless.trans h₀)
    have hu₀ : Usable s₀ x := hroots _ (List.mem_singleton.mpr rfl) x hr
    have hspots : Spots c m s₀ place x b p :=
      ⟨⟨hr, hs, hfit⟩, hu₀, fun hpx v hv => hI₀.toInv₀.is_data hr ((hless.trans h₀).carries hcar) (write_lent hw) hu₀ hpx hv⟩
    have hopen := hspots.open hI₀.toInv₀ (hclear.weaken h₀) hf hat (noTag_iff.mp (by simpa using need_ok ht)) (loans := [⟨.at, place⟩]) (List.mem_singleton.mpr rfl) (by nofun)
    refine ⟨fun _ => ⟨_, _, _, rfl⟩, fun h => (by rw [hp] at h; cases h), fun h => (by rw [hp] at h; cases h), hroots, ?_, by simp [V.addrs], ?_, seen_of hI₀.toInv₀ (fun a ha b' hb => ?_), ?_⟩
    rotate_left 2
    · simp only [V.addrs, List.mem_singleton] at ha; subst ha
      cases hopen.points.unique hI₀.counts hb
      exact free_core (hspots.free hI₀.toInv₀ (hclear.weaken h₀))
    rotate_left
    · intro a ha; simp only [V.addrs, List.mem_singleton] at ha; subst ha; exact ⟨_, hopen⟩
    · intro u hu; simp [sourcesOf, hp, V.views] at hu
    · intro _ a ha w hw'
      simp only [V.addrs, List.mem_singleton] at ha; subst ha
      cases hopen.points.unique hI₀.counts hw'
      rcases hs with hkx | ⟨hpx, hh⟩
      · exact .inr (by simp [Site.slot])
      · exact (hI₀.given x b hu₀ hpx hh).imp (fun ⟨a, h₁, h₂⟩ => ⟨a, h₁, h₂.le_trans (b.le_more p)⟩) fun h => h

end Mir
