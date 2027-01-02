import Mir.Assign

/-!
What somebody gets from a place: its address, its bits, or the function that is there.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat} {loans : List Loan}

/-- Whatever a variable comes from, everything that comes from it does as well. -/
theorem From.via {f f' : Bool} {x y : Nat} {w w' b : Way} {g : Bool} (h : From s f x w y g b) (hf : f' = true → f = true) (hw : w.le w') {l : Loan} (hl : l ∈ loans)
    (hr : l.place.root = some x) : Via s loans f' w' y g b := by
  rcases h with h | ⟨hle, z, k, p, h₁, h₂, h₃, h₄⟩
  · exact .inl (h.mono hw (Way.le_refl b))
  · refine .inr ⟨hle.le_trans hw, .inr ⟨l, hl, x, z, k, p, hr, h₁, h₂, fun h => h₃ (hf h), fun hg => ?_⟩⟩
    obtain ⟨q, h₅, h₆, _⟩ := h₄ hg
    exact ⟨q, h₅, h₆.le_trans hw⟩

theorem free_outer {w : Way} (h : (c.interest m s).Free w) : c.outer.Free w :=
  ⟨fun a ha => h.facts a (ha.imp .inl .inl), fun a ha => h.still a (.inl ha), fun a ha => h.way a (.inl ha)⟩

theorem free_core {w : Way} (h : (c.interest m s).Free w) : (c.core m s).Free w := ⟨h.facts, h.still, h.way⟩
theorem core_free {w : Way} (h : (c.core m s).Free w) : (c.interest m s).Free w := ⟨h.facts, h.still, h.way⟩

/-- What is in data, and in everything that data points at, is data. -/
theorem holds_data (h : Counts c m extra) {r : Nat} {v w : V} {p : List Step} (hv : m.loc r = some v) (hd : v.isData = true) (hh : Holds m (home r) p w) : w.isData = true := by
  obtain ⟨l, hf, hl⟩ := hh
  obtain ⟨x, hx, hg⟩ := at_ok hl
  refine get_data ?_ hg
  rcases follow_split hf with ⟨h₁, _⟩ | ⟨_, a, _, h₁, _⟩
  · rw [h₁] at hx; simp only [Mem.content, hv, Option.some.injEq] at hx; subst hx; exact hd
  · rw [h₁] at hx
    simp only [Mem.content, Option.map_eq_some_iff] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    exact h.data a o ho

theorem Spots.rooted (h : Inv₀ c extra m s) {place : Place} {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p) :
    c.isRoot b.root ∧ (c.off ≤ b.root → Usable s (b.root - c.off)) ∧ (∀ v, m.loc b.root = some v → v.isData = true) := by
  rcases hs.starts with hk | ⟨hp, v, a, hv, ha, hpt⟩
  · refine ⟨Ctx.isRoot_own (h.bound x hs.usable.1) hk, fun _ => by simpa [Site.slot] using hs.usable, hs.data (not_pointer hk)⟩
  · obtain ⟨w, ho⟩ := h.opens x v a hs.usable hv ha
    cases ho.points.unique h.counts hpt
    exact ⟨hpt.1, ho.usable, ho.data⟩

/-- What a place comes from is what its variable comes from. -/
theorem Spots.via (h : Inv₀ c extra m s) {place : Place} {use : Use} (hc : Clear s place use) {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p)
    {f : Bool} {k : LoanKind} (hl : ⟨k, place⟩ ∈ loans) (hk : f = true → k ≠ .like) :
    (∀ y, Usable s y → (c.var y).kind = .owned → Via s loans f (b.more p) y true ⟨c.slot y, []⟩) ∧
      ∀ y b', Usable s y → Has c m y b' → Via s loans f (b.more p) y (c.isPointer y) b' := by
  have self : Via s loans f (b.more p) x true b := by
    refine .inr ⟨b.le_more p, .inl ⟨k, place.path, ?_, hk, fun _ => ⟨p, hs.fits.any, Way.le_refl _, fun _ => rfl⟩⟩⟩
    have := hs.root; obtain ⟨r, path⟩ := place; dsimp only at this; subst this; exact hl
  constructor
  · intro y hy hky
    rcases hs.starts with hkx | ⟨hp, hh⟩
    · by_cases hyx : y = x
      · subst hyx; exact self
      · exact .inl (sep_roots fun e => hyx (slot_inj e).symm)
    · exact (h.own x b y hs.usable hy hh hky).via (fun _ => rfl) (b.le_more p) hl hs.root
  · intro y b' hy hh'
    have apart : From s true y b' x true b → Via s loans f (b.more p) y (c.isPointer y) b' := fun hf =>
      .inl (hf.apart h.tidy.linked hy hc.loans (.inr rfl) hs.root hs.fits).symm
    rcases hs.starts with hkx | ⟨hp, hh⟩
    · exact apart (h.own y b' x hy hs.usable hh' hkx)
    · by_cases hyx : y = x
      · subst hyx
        cases Starts.unique h hy (.pointer hp hh) (.pointer hp hh')
        rw [hp]; exact self
      · rcases h.pairs x b y b' hs.usable hy (Ne.symm hyx) hh hh' with hf | ⟨hf, _⟩
        · exact hf.via (fun _ => rfl) (b.le_more p) hl hs.root
        · rw [hp] at hf; exact apart hf

theorem nothing_there {r : Nat} {p : List Step} {v : V} (h : m.loc r = none) : ¬ Holds m (home r) p v := by
  rintro ⟨l, hf, hv⟩
  have key : ∀ (q : List Step) (k : List Nat), m.follow false ⟨.var r, k⟩ q ≠ .ok l := by
    intro q
    induction q with
    | nil =>
      intro k hq
      simp [Mem.follow, pure, Except.pure] at hq; subst hq
      obtain ⟨_, hy, _⟩ := at_ok hv; simp [Mem.content, h] at hy
    | cons st q ih =>
      intro k hq
      cases st with
      | field n => exact ih _ hq
      | inside =>
        obtain ⟨_, hy, _⟩ := follow_inside hq
        obtain ⟨_, hy, _⟩ := at_ok hy; simp [Mem.content, h] at hy
      | value | part | element => cases hq
  exact key p [] hf

/-- The address of a place that somebody may change. -/
theorem Spots.open (h : Inv₀ c extra m s) {place : Place} (hc : Clear s place .write) {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p)
    {loc : Loc} (hf : m.follow true (home b.root) (b.path ++ p) = .ok loc) {v : V} (hv : m.at? loc = .ok v) (ht : NoTag v)
    {k : LoanKind} (hl : ⟨k, place⟩ ∈ loans) (hk : k ≠ .like) : NewOpen c m s loans (loc.base, loc.path, m.isBitsAt c place) (b.more p) := by
  obtain ⟨hr, hu, hd⟩ := hs.rooted h
  obtain ⟨hown, hhas⟩ := hs.via h hc (f := true) hl (fun _ => hk)
  have hfree := hs.free h hc
  refine ⟨⟨⟨hr, hf⟩, hu, ⟨v, hv, ?_, ht⟩, hd, ?_, ?_, free_outer hfree⟩, free_steady (free_core hfree), hown, hhas⟩
  · cases hu₀ : m.loc b.root with
    | some u => exact holds_data h.counts hu₀ (hd u hu₀) ⟨loc, follow_weaken hf, hv⟩
    | none =>
      exact (nothing_there hu₀ ⟨loc, follow_weaken hf, hv⟩).elim
  · intro hlt
    rcases hs.starts with hkx | ⟨hp, u, a, hu, ha, hpt⟩
    · simp only [Way.more_root, Site.slot] at hlt; omega
    · obtain ⟨w, ho⟩ := h.opens x u a hs.usable hu ha
      cases ho.points.unique h.counts hpt
      exact ho.var hlt
  · intro hb
    simp only [Mem.isBitsAt, hs.root, Option.any_some]
    rcases hs.starts with hkx | ⟨hp, u, a, hu, ha, hpt⟩
    · rw [not_pointer hkx]
      rcases hb with ⟨_, hb⟩ | ⟨_, hb⟩
      · simp only [Way.more_root, Site.slot] at hb; omega
      · simpa [Way.more_root, Site.slot] using hb
    · obtain ⟨w, ho⟩ := h.opens x u a hs.usable hu ha
      cases ho.points.unique h.counts hpt
      obtain ⟨base, k, fl, hu'⟩ := h.pointer x hs.usable hp
      rw [hu] at hu'; cases hu'
      simp only [V.addrs, List.mem_singleton] at ha; subst ha
      rw [hp, hu]
      exact ho.bits hb

/-- The bits of a place that somebody owns, or can change. -/
theorem Spots.source (h : Inv₀ c extra m s) {place : Place} {use : Use} (hc : Clear s place use) {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p)
    {v all : V} (hv : Holds m (home b.root) (b.path ++ p) v) (hall : all.addrs = []) {k : LoanKind} (hl : ⟨k, place⟩ ∈ loans) : NewSource c m s loans all v (b.more p) := by
  obtain ⟨hr, hu, hd⟩ := hs.rooted h
  obtain ⟨hown, hhas⟩ := hs.via h hc (f := false) hl (by nofun)
  refine ⟨hr, hu, hv, hown, hhas, by simp [hall], ?_, fun a ha => ?_⟩
  rotate_left
  · rcases hs.starts with hkx | ⟨hp, u, a', hu', ha', hpt⟩
    · exact .inr (sep_roots fun e => by
        have := (h.rooted.way a ha).1; rw [← e] at this; simp only [Way.more_root, Site.slot] at this; omega)
    · obtain ⟨w, ho⟩ := h.opens x u a' hs.usable hu' ha'
      cases ho.points.unique h.counts hpt
      exact (ho.free.more (b.le_more p)).way a ha
  rintro a (ha | ha)
  · intro hle
    rcases hs.starts with hkx | ⟨hp, u, a', hu', ha', hpt⟩
    · have := (h.rooted.alone a ha).1; rw [← hle.1] at this; simp only [Way.more_root, Site.slot] at this; omega
    · obtain ⟨w, ho⟩ := h.opens x u a' hs.usable hu' ha'
      cases ho.points.unique h.counts hpt
      exact ho.free.facts a (.inl ha) ((b.le_more p).le_trans hle)
  · exact hs.alone h hc a ha

/-- What a variable sees, somebody else can see too. `l` says that it comes from there. -/
theorem Source.again {x : Nat} {u : V} {w : Way} (hs : Source c m s x u w) {all : V}
    (hall : ∀ a ∈ all.addrs, ∀ b, Points c m b a → Has c m x b) {l : Loan} (hl : l ∈ loans) (hr : l.place.root = some x) : NewSource c m s loans all u w := by
  refine ⟨hs.root, hs.usable, hs.holds, fun y hy hk => (hs.own y hy hk).via (by nofun) (Way.le_refl w) hl hr, fun y b hy hb => ?_,
    fun a ha b hb => hs.self b (hall a ha b hb), hs.alone, hs.outer⟩
  by_cases hyx : y = x
  · subst hyx; exact .inl (hs.self b hb)
  · exact (hs.others y b hy hyx hb).via (by nofun) (Way.le_refl w) hl hr

/-- What a function changes, whoever gets it can change as well, after it was used as a whole. -/
theorem Open.again (h : Inv₀ c extra m s) {x : Nat} (hx : Usable s x) (hpx : c.isPointer x = false) (hc : Quiet s ⟨some x, []⟩ .write) {v : V} (hv : m.loc (c.slot x) = some v)
    {a : Address} (ha : a ∈ v.addrs) {k : LoanKind} (hl : ⟨k, ⟨some x, []⟩⟩ ∈ loans) (hk : k ≠ .like) : ∃ w, NewOpen c m s loans a w ∧ (c.core m s).Free w := by
  obtain ⟨w, ho⟩ := h.opens x v a hx hv ha
  have hh : Has c m x w := ⟨v, a, hv, ha, ho.points⟩
  have hdx : ∀ r, m.loc w.root = some r → r.isData = true := ho.data
  have hnot : (c.var x).kind = .owned → Sep w ⟨c.slot x, []⟩ := fun _ => sep_roots fun e => by
    have := hdx v (by rw [show w.root = c.slot x from e]; exact hv)
    rw [not_data ha] at this; cases this
  -- Whoever comes from this function has ended.
  have ended : ∀ {y f g b b'}, Usable s y → From s f y b' x g b → Sep b' b := fun hy hf => hf.whole h.tidy.linked hy hc (.inl rfl) rfl rfl
  have direct : ∀ b, Has c m x b → Sep w b ∨ Via s loans true w x (c.isPointer x) b := by
    intro b hb
    by_cases hs : Sep w b
    · exact .inl hs
    · refine .inr (.inr ⟨?_, .inl ⟨k, [], hl, fun _ => hk, by rw [hpx]; nofun⟩⟩)
      obtain ⟨v', a', hv', ha', hp'⟩ := hb
      rw [hv] at hv'; cases hv'
      -- Two different addresses of a function have nothing in common.
      have : w = b := Classical.byContradiction fun hne => hs (addrs_apart h.counts (h.self x v hx hv) ha ha' ho.points hp' hne)
      rw [this]; exact Way.le_refl b
  have hfree : (c.core m s).Free w := by
    refine ⟨?_, ?_, ?_⟩
    · -- facts
      have facts : ∀ q before, IsFact c m s q before → ∀ y b' p', Spot c m ⟨q.root, before⟩ y b' p' →
          ¬ w.le (b'.more p') := by
        intro q before hq y b' p' hy hle
        have hyu := h.tidy.fact hq.mem hy.root
        by_cases hyx : y = x
        · subst hyx
          rcases hy.starts with hkx | ⟨hp, _⟩
          · exact (hnot hkx).2 ⟨hle.1.symm, List.nil_prefix⟩
          · rw [hpx] at hp; cases hp
        · obtain ⟨_, hf⟩ := h.apt q before hq y b' p' hy x w hx (Ne.symm hyx) hh hle
          rcases Way.le.or hle (b'.le_more p') with h' | h'
          · exact (ended hyu hf).2 h'
          · exact (ended hyu hf).1 h'
      rintro a' ((ha' | ⟨q, hq, y, b', p', hy, rfl⟩) | (ha' | ⟨f, hf, before, hb, hreal, y, b', p', hy, rfl⟩))
      · exact ho.free.facts a' (.inl ha')
      · exact facts q _ (.inl ⟨hq, rfl⟩) y b' p' hy
      · exact ho.free.facts a' (.inr ha')
      · exact facts f.1 before (.inr ⟨List.mem_map.mpr ⟨f, hf, rfl⟩, hb, hreal⟩) y b' p' hy
    · rintro a' (ha' | ⟨y, u, u', hy, hu, hu', hs⟩ | ⟨y, u, hy, hk', hu, rfl, hwhy⟩)
      · exact ho.free.still a' ha'
      · by_cases hyx : y = x
        · subst hyx; exact (hs.self w hh).symm
        · exact (ended hy (hs.others x w hx (Ne.symm hyx) hh)).symm
      · refine sep_roots fun e => ?_
        rcases hwhy with hd | ⟨q, before, hq, hj⟩
        · rw [hdx u (by rw [show w.root = c.slot y from e]; exact hu)] at hd; cases hd
        · exact h.numbers q before hq y hj x w hx hh e
    · rintro a' (ha' | ⟨y, hy, hh'⟩)
      · exact ho.free.way a' ha'
      · by_cases hyx : y = x
        · subst hyx
          rcases direct a' hh' with h' | h' | ⟨h', _⟩
          · exact .inr h'
          · exact .inr h'
          · exact .inl h'
        · rcases h.pairs x w y a' hx hy (Ne.symm hyx) hh hh' with h' | ⟨h', _⟩
          · rcases h' with h' | ⟨h', _⟩
            · exact .inr h'
            · exact .inl h'
          · exact .inr (ended hy h').symm
  refine ⟨w, ⟨ho, free_steady hfree, ?_, ?_⟩, hfree⟩
  · intro y hy hky
    by_cases hyx : y = x
    · subst hyx; exact .inl (hnot hky)
    · exact (h.own x w y hx hy hh hky).via (fun _ => rfl) (Way.le_refl w) hl rfl
  · intro y b hy hb
    by_cases hyx : y = x
    · subst hyx
      rcases direct b hb with h' | h'
      · exact .inl h'
      · exact h'
    · rcases h.pairs x w y b hx hy (Ne.symm hyx) hh hb with h' | ⟨h', _⟩
      · exact h'.via (fun _ => rfl) (Way.le_refl w) hl rfl
      · exact .inl (ended hy h').symm

/-! ## What borrowed variables see -/

/-- What starts from bits without pointers has none either. -/
theorem holds_bits {id : Nat} {p : List Step} {v w : V} (hv : m.loc id = some v) (h0 : ∀ a, occ a v = 0) (h : Holds m (home id) p w) :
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
          | num | tag | code | addr | view | nil | cons => cases h
      | value | part | element => cases h
  obtain ⟨x, hx, hg⟩ := at_ok hl
  rw [key p [] hf] at hx
  simp only [Mem.content, hv, Option.some.injEq] at hx; subst hx
  intro a
  have := occ_get hg a
  have := h0 a
  omega

/-- The loans of a variable that borrows from a place, if that is no function which changes something. -/
def seenLoans (c : Context) (s : State) (place : Place) : List Loan := match place.root with
  | some id => if (c.var id).kind = .borrowed then (s.loans.filter (·.1 = id)).map fun (_, loan) =>
      if loan.kind = .like then { loan with place := ⟨loan.place.root, loan.place.path ++ place.path⟩ } else loan
    else [⟨.like, place⟩]
  | none => []

theorem From.seen {x y : Nat} {w b : Way} {g : Bool} (h : From s false x w y g b) {place : Place} (hr : place.root = some x) (hk : (c.var x).kind = .borrowed)
    {p : List Step} (hp : Fits anyIndex place.path p) : Via s (seenLoans c s place) false (w.more p) y g b := by
  have mem : ∀ {l}, (x, l) ∈ s.loans → (if l.kind = .like then { l with place := ⟨l.place.root, l.place.path ++ place.path⟩ } else l) ∈ seenLoans c s place := by
    intro l hl
    simp only [seenLoans, hr, hk, if_true]
    exact List.mem_map.mpr ⟨(x, l), List.mem_filter.mpr ⟨hl, by simp⟩, rfl⟩
  rcases h with h | ⟨hle, z, k, q, h₁, h₂, _, h₄⟩
  · exact .inl (h.mono (w.le_more p) (Way.le_refl b))
  · refine .inr ⟨hle.le_trans (w.le_more p), ?_⟩
    cases h₁ with
    | refl =>
      have := mem h₂
      by_cases hkl : k = .like
      · subst hkl
        refine .inl ⟨.like, q ++ place.path, by simpa using this, by nofun, fun hg => ?_⟩
        obtain ⟨q', h₅, h₆, h₇⟩ := h₄ hg
        have := h₇ rfl rfl; subst this
        exact ⟨q' ++ p, h₅.append hp, by rw [Way.more_more]; exact Way.le_refl _, fun _ => by rw [Way.more_more]⟩
      · refine .inl ⟨k, q, by simpa [hkl] using this, by nofun, fun hg => ?_⟩
        obtain ⟨q', h₅, h₆, _⟩ := h₄ hg
        exact ⟨q', h₅, h₆.le_trans (w.le_more p), fun h => absurd h hkl⟩
    | @step _ l x' _ hl hx' hstar =>
      refine .inr ⟨_, mem hl, x', z, k, q, by split <;> exact hx', hstar, h₂, by nofun, fun hg => ?_⟩
      obtain ⟨q', h₅, h₆, _⟩ := h₄ hg
      exact ⟨q', h₅, h₆.le_trans (w.le_more p)⟩

/-- What somebody sees in a place is there, or where its variable has it from. -/
def Sight (c : Ctx) (m : Mem) (s : State) (place : Place) (x : Nat) (w : Way) : Prop :=
  (∃ b p, Spot c m place x b p ∧ w = b.more p) ∨
    ∃ v u w₀ p, m.loc (c.slot x) = some v ∧ u ∈ sourcesOf c x v ∧ Source c m s x u w₀ ∧ w = w₀.more p

/-- **What the checker lets somebody read is data, and there is somebody who owns it.** -/
theorem read_source (h : Inv₀ c extra m s) {place : Place} {x : Nat} (hr : place.root = some x) (hu : Usable s x) {o : Loc} (ho : m.start c x = .ok o) {p : List Step}
    (hfit : Fits (c.now m) place.path p) {v : V} (hh : Holds m o p v) (hc : Clear s place .read) (hcar : s.carries place = false) (hlent : c.isLent place = false) :
    v.isData = true ∧ (v.refs = [] ∨ ∃ w, NewSource c m s (seenLoans c s place) v v w ∧ Sight c m s place x w) := by
  rcases kinds c x with hk | ⟨hk, hp⟩
  · obtain ⟨b, l, hs, hl, hroot, hf⟩ := start_way h hu hk
    rw [ho] at hl; cases hl
    have hspots : Spots c m s place x b p := ⟨⟨hr, hs, hfit⟩, hu, fun hpx v hv => h.is_data hr hcar hlent hu hpx hv⟩
    have hh := (holds_from (follow_weaken hf)).mp hh
    have hdata : v.isData = true := by
      cases hv₀ : m.loc b.root with
      | some u => exact holds_data h.counts hv₀ ((hspots.rooted h).2.2 u hv₀) hh
      | none => exact (nothing_there hv₀ hh).elim
    refine ⟨hdata, .inr ⟨_, hspots.source h hc hh (data_addrs hdata) (k := .like) ?_, .inl ⟨b, p, hspots.toSpot, rfl⟩⟩⟩
    have hnb : (c.var x).kind ≠ .borrowed := by
      rcases hk with hk | hk
      · rw [hk]; nofun
      · intro h'; simp [Context.isPointer, h'] at hk
    simp [seenLoans, hr, hnb]
  · obtain ⟨u, hu₀⟩ := h.some_ x hu.1
    have : o = home (c.slot x) := by simpa [Mem.start, hp, pure, Except.pure] using ho.symm
    subst this
    have hdata := holds_data h.counts hu₀ (h.is_data hr hcar hlent hu hp hu₀) hh
    refine ⟨hdata, ?_⟩
    rcases h.sources x u u hu hu₀ (by simp [sourcesOf, hk, hp]) with h0 | ⟨w, hs⟩
    · left
      have := holds_bits hu₀ (fun a => by rw [← occ_refs, h0]; simp) hh
      cases hrf : v.refs with
      | nil => rfl
      | cons a l => have h' := this a; rw [← occ_refs, hrf] at h'; simp at h'
    · right
      have hsight : Sight c m s place x (w.more p) := .inr ⟨u, u, w, p, hu₀, by simp [sourcesOf, hk, hp], hs, rfl⟩
      have hholds := hs.holds.trans hu₀ hh
      by_cases hb : (c.var x).kind = .borrowed
      · refine ⟨w.more p, ⟨hs.root, hs.usable, hholds, fun y hy hky => (hs.own y hy hky).seen hr hb hfit.any, fun y b hy hb' => ?_, by simp [data_addrs hdata],
          fun a ha hle => hs.alone a ha ((w.le_more p).le_trans hle),
          fun a ha => (hs.outer a ha).imp (fun h => h.le_trans (w.le_more p)) fun h => h.mono (w.le_more p) (Way.le_refl a)⟩, hsight⟩
        by_cases hyx : y = x
        · subst hyx; exact .inl ((hs.self b hb').mono (w.le_more p) (Way.le_refl b))
        · exact (hs.others y b hy hyx hb').seen hr hb hfit.any
      · have hl : (⟨.like, place⟩ : Loan) ∈ seenLoans c s place := by simp [seenLoans, hr, hb]
        refine ⟨w.more p, ⟨hs.root, hs.usable, hholds, fun y hy hky => (hs.own y hy hky).via (by nofun) (w.le_more p) hl hr, fun y b hy hb' => ?_, by simp [data_addrs hdata],
          fun a ha hle => hs.alone a ha ((w.le_more p).le_trans hle),
          fun a ha => (hs.outer a ha).imp (fun h => h.le_trans (w.le_more p)) fun h => h.mono (w.le_more p) (Way.le_refl a)⟩, hsight⟩
        by_cases hyx : y = x
        · subst hyx; exact .inl ((hs.self b hb').mono (w.le_more p) (Way.le_refl b))
        · exact (hs.others y b hy hyx hb').via (by nofun) (w.le_more p) hl hr

end Mir
