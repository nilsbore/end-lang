import Mir.Update

/-!
`unique` makes a copy of what is behind a pointer, if somebody else has it as well.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat} {I : Interest}

/-- A pointer now leads to a copy. Everything behind it looks the same. -/
theorem copy_respects (h : Counts c m extra) (hI : I.On c.isRoot) {w : Way} (hw : c.isRoot w.root) (halone : ∀ a, I.alone a → ¬ w.le a) (hstill : ∀ a, I.still a → ¬ a.le w)
    (hway : ∀ a, I.way a → a.le w ∨ Sep w a) {loc : Loc} (hf : m.follow true (home w.root) w.path = .ok loc) {a b : Nat} {val : V} (hold : m.at? loc = .ok (.ref a))
    (ha : m.content (.obj a) = some val) (hb : m.content (.obj b) = some val) (hne : loc.base ≠ .obj b) (hc : Changed m m' loc (.ref b)) (hcount : ∀ a, m'.count a = m.count a)
    (hother : ∀ i, loc.base ≠ .var i → m'.loc i = m.loc i) (hsome : ∀ i, (m'.loc i).isSome = (m.loc i).isSome) (hbits : I.bits w.root → False) : Respects I m m' := by
  have hhere : Holds m (home w.root) w.path (.ref a) := ⟨loc, follow_weaken hf, hold⟩
  have stay : ∀ {i q v}, c.isRoot i → Holds m (home i) q v → (i = w.root → ¬ q <+: w.path) → Holds m' (home i) q v := by
    rintro i q v hi ⟨l, hl, hv⟩ hn
    by_cases hir : w.root = i
    · subst hir
      by_cases hpre : w.path <+: q
      · obtain ⟨r, hr⟩ := hpre
        cases r with
        | nil => simp at hr; exact absurd (by rw [hr]; exact List.prefix_refl _) (hn rfl)
        | cons st r =>
          have hst : st = .inside := by
            have hl' := hl
            rw [← hr, follow_append, follow_weaken hf] at hl'
            cases st with
            | inside => rfl
            | field n => exact (no_fields (base := loc.base) (k := loc.path) hold n [] r hl' hv).elim
            | value | part | element => cases hl'
          subst hst
          rw [← hr] at hl ⊢
          exact behind_copy h hw hf hold ha hb hne hc ⟨l, hl, hv⟩
      · obtain ⟨h₁, h₂⟩ := follow_change h hw hw hf hc hold hl hv fun _ => ⟨hn rfl, hpre⟩
        exact ⟨l, h₁, h₂⟩
    · obtain ⟨h₁, h₂⟩ := follow_change h hw hi hf hc hold hl hv fun h' => absurd h' hir
      exact ⟨l, h₁, h₂⟩
  have hrest := change_respects (I := { I with still := fun _ => False, tag := fun _ => False }) h
    ⟨hI.root, hI.alone, fun _ h => h.elim, fun _ h => h.elim, hI.way⟩ (w := w) ⟨fun a ha => ha.elim (halone a) False.elim, fun _ h => h.elim, hway⟩ hw hf hold
    (by intro t; nofun) rfl (by intro t; nofun) (fun h => (hbits h).elim) hc hcount hother hsome
  refine ⟨hrest.none_, hrest.loc, hrest.some_, hrest.data, hrest.bits, ?_, hrest.way, hrest.alone, ?_⟩
  · intro d e v hd hv
    exact stay (hI.still d hd) hv fun hr hpre => hstill d hd ⟨hr, (List.prefix_append _ _).trans hpre⟩
  · intro d t hd ht
    refine stay (hI.tag d hd) ht fun hr ⟨r, hpre⟩ => ?_
    rw [hr] at ht
    cases r with
    | nil => simp only [List.append_nil] at hpre; rw [hpre] at ht; cases hhere.unique ht
    | cons x r =>
      have hsim : simple (x :: r) := by
        intro z hz; exact follow_simple hf z (by rw [← hpre]; exact List.mem_append_right _ hz)
      exact tag_end hsim ht (by rw [hpre]; exact hhere)

/-- Whoever sees what is around a place that others may not have cannot be used any more. -/
theorem Spots.unseen (h : Inv₀ c extra m s) {place : Place} (hq : Quiet s place .alone) {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p) {y : Nat} {v u : V}
    (hy : Usable s y) (hv : m.loc (c.slot y) = some v) (hu : u ∈ sourcesOf c y v) {w : Way} (hsrc : Source c m s y u w) : ¬ w.le (b.more p) := by
  intro hle
  have key : From s false y w x true b → False := by
    rintro (h' | ⟨hbw, z, k, q, h₁, h₂, _, h₄⟩)
    · rcases Way.le.or hle (b.le_more p) with h'' | h''
      · exact h'.1 h''
      · exact h'.2 h''
    · obtain ⟨q', h₅, h₆, _⟩ := h₄ rfl
      have hz := h₁.usable h.tidy.linked hy
      have hpre := Way.more_le_more.mp (h₆.le_trans hle)
      have hroot := hs.root
      obtain ⟨r, path⟩ := place
      dsimp only at hroot; subst hroot
      have hcf := hq z _ hz h₂
      have h₇ := contains_of_prefix (p := ⟨some x, q⟩) (q := ⟨some x, path⟩) rfl h₅ hs.fits hpre
      have h₈ := overlaps_of (r := some x) h₅ hs.fits (.inl hpre)
      cases k <;> simp_all [Loan.conflicts]
  rcases hs.starts with hk | ⟨hp, hh⟩
  · exact key (hsrc.own x hs.usable hk)
  · have hyx : x ≠ y := by
      rintro rfl
      obtain ⟨base, k, f, hv'⟩ := h.pointer x hy hp
      rw [hv] at hv'; cases hv'
      simp [sourcesOf, hp, V.views] at hu
    have := hsrc.others x b hs.usable hyx hh
    rw [hp] at this; exact key this

/-- To know that a place has no other owners, after nobody sees any more what is around it. -/
theorem Inv.addAlone (h : Inv c extra m s) {place : Place} (hq : Quiet s place .alone) (hvars : ∀ j, place.mentions j = true → Usable s j) {x : Nat} {b : Way} {p : List Step}
    (hs : Spots c m s place x b p) (hsole : Sole m (b.more p)) : Inv c extra m { s with alone := place :: s.alone } := by
  have hx := hs.usable
  have same : ∀ {x' b' p'}, Spot c m place x' b' p' → Spots c m s place x' b' p' := by
    intro x' b' p' hs'
    have : x' = x := by have := hs.root; rw [hs'.root] at this; cases this; rfl
    subst this; exact ⟨hs', hx, hs.data⟩
  have star : ∀ {y z}, Star s y z → Star { s with alone := place :: s.alone } y z := by
    intro y z hst
    induction hst with
    | refl => exact .refl
    | step h₁ h₂ _ ih => exact .step h₁ h₂ ih
  have from_ : ∀ {f y w x' g b'}, From s f y w x' g b' → From { s with alone := place :: s.alone } f y w x' g b' :=
    fun h => h.imp (fun h => h) fun ⟨h₀, z, k, q, h₁, h₂⟩ => ⟨h₀, z, k, q, star h₁, h₂⟩
  refine ⟨⟨h.counts, ⟨h.tidy.linked, ?_⟩, h.bound, h.some_, h.bits, h.pointer, h.data, h.around, h.rooted, ?_, ?_, ?_, h.self, ?_, ?_, h.cases, ?_, ?_, h.outerBits, h.given⟩, h.dead, h.allBits⟩
  · rintro q (hq' | hq') j hj
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hvars j hj
      · exact h.tidy.valid q (.inl hq') j hj
    · exact h.tidy.valid q (.inr hq') j hj
  · intro id v a hid hv ha
    obtain ⟨w, ho⟩ := h.opens id v a hid hv ha
    exact ⟨w, ho.points, ho.usable, ho.content, ho.data, ho.var, ho.bits, ho.free⟩
  · exact fun y w z hy hz hh hk => from_ (h.own y w z hy hz hh hk)
  · exact fun y w z b' hy hz hn hh hb => (h.pairs y w z b' hy hz hn hh hb).imp from_ fun h => ⟨from_ h.1, h.2⟩
  · intro y v u hy hv hu
    refine (h.sources y v u hy hv hu).imp (fun h => h) fun ⟨w, hsrc⟩ => ⟨w, hsrc.root, hsrc.usable, hsrc.holds, fun z hz hk => from_ (hsrc.own z hz hk),
      fun z b' hz hn hb => from_ (hsrc.others z b' hz hn hb), hsrc.self, ?_, hsrc.outer⟩
    rintro a (ha | ⟨q, hq', x', b', p', hs', rfl⟩)
    · exact hsrc.alone a (.inl ha)
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact (same hs').unseen h.toInv₀ hq hy hv hu hsrc
      · exact hsrc.alone _ (.inr ⟨q, hq', x', b', p', hs', rfl⟩)
  · intro q hq'
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact ⟨x, b, p, hs.toSpot, hsole⟩
    · exact h.alone q hq'
  · intro q before hq' x' b' p' hs' y b'' hy hn hb hle
    have old : IsFact c m s q before → _ :=
      fun hq' => (h.apt q before hq' x' b' p' hs' y b'' hy hn hb hle).imp (fun h => h) from_
    rcases hq' with ⟨hq', rfl⟩ | hq'
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · have hs' := same hs'
        have apart : From s true y b'' x' true b' → False := by
          intro hf
          have := hf.apart h.tidy.linked hy hq (.inr rfl) hs'.root hs'.fits
          exact this.1 hle
        rcases hs'.starts with hk | ⟨hp, hh⟩
        · exact (apart (h.own y b'' x' hy hs'.usable hb hk)).elim
        · refine ⟨hp, ?_⟩
          rcases h.pairs x' b' y b'' hs'.usable hy (Ne.symm hn) hh hb with h' | ⟨h', _⟩
          · exact from_ h'
          · rw [hp] at h'; exact (apart h').elim
      · exact old (.inl ⟨hq', rfl⟩)
    · exact old (.inr hq')
  · intro q before hq' j hj y w hy hh
    have old : IsFact c m s q before → _ := fun hq' => h.numbers q before hq' j hj y w hy hh
    rcases hq' with ⟨hq', rfl⟩ | hq'
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · intro e
        have hj : q.isIndexedBy j = true := indexed_iff.mpr hj
        have huj := hvars j (by simp [Place.mentions, hj])
        have hk : (c.var j).kind = .owned := by
          obtain ⟨_, _, _, _, hp⟩ := hh
          have := hp.1; rw [e] at this; exact Ctx.isRoot_slot this
        rcases h.own y w j hy huj hh hk with h' | ⟨_, z, k, q', h₁, h₂, h₃, _⟩
        · exact h'.2 ⟨e.symm, List.nil_prefix⟩
        · have := hq z _ (h₁.usable h.tidy.linked hy) h₂
          have h₃ := h₃ rfl
          cases k <;> simp_all [Loan.conflicts]
      · exact old (.inl ⟨hq', rfl⟩)
    · exact old (.inr hq')

/-- What is left of the state when a copy is made. -/
def _root_.Mir.State.known (s : State) (place : Place) : State := (s.shared place).unindexed place

/-- Where a pointer is, there is no function. -/
theorem pointer_data (h : Inv₀ c extra m s) {place : Place} {ty : Nat} (hread : Mir.read c s place = .ok ty) {x : Nat} (hr : place.root = some x) (hu : Usable s x)
    (hp : c.isPointer x = false) {p : List Step} (hfit : Fits (c.now m) place.path p) {a : Nat} (hh : Holds m (home (c.slot x)) p (.ref a)) {v : V}
    (hv : m.loc (c.slot x) = some v) : v.isData = true := by
  obtain ⟨x', _, hr', _, hcar, _⟩ := read_ok hread
  rw [hr] at hr'; cases hr'
  rcases hcar with hpath | hcar
  · rw [hpath] at hfit; cases hfit
    have := holds_start.mp hh; rw [hv] at this; cases this; rfl
  · exact h.is_data hr hcar.1 hcar.2 hu hp hv

/-- There is no pointer in bits. -/
theorem no_pointer {i a : Nat} {p : List Step} {v : V} (hv : m.loc i = some v) (hb : ∀ a, occ a v = 0) (hh : Holds m (home i) p (.ref a)) : False := by
  have := holds_bits hv hb hh a
  simp [occ] at this

theorem fits_number {q p : List Step} (h : Fits (c.now m) q p) {j : Nat} (hj : .element (.var j) ∈ q) : ∃ n, m.loc (c.slot j) = some (.num n) := by
  have number : ∀ {i n}, c.now m i n → i = .var j → ∃ n, m.loc (c.slot j) = some (.num n) := by
    rintro i n hn rfl
    simp only [Site.now, Mem.index] at hn
    split at hn
    · exact ⟨_, by assumption⟩
    · cases hn
    · cases hn
  induction h with
  | nil => cases hj
  | inside _ ih | field _ ih | value _ ih | part _ ih => exact ih (by simpa using hj)
  | vec hn _ ih | array hn _ ih =>
    rcases List.mem_cons.mp hj with e | hj
    · cases e; exact number hn rfl
    · exact ih hj

theorem unique_sound (h : Inv c extra m s) {place : Place} (n : Nat → Int) (hc : Mir.op c s (.unique place) = .ok s') :
    (∀ e, m.op c n (.unique place) = .error e → e ≠ .memory) ∧ ∀ m', m.op c n (.unique place) = .ok m' → Inv c extra m' s' := by
  obtain ⟨ty, hw, h₂⟩ := ok_bind hc
  obtain ⟨_, _, h₃⟩ := ok_bind h₂
  obtain ⟨x, b, hroot, hu, hs, hbr, hread, hlerr, hlok⟩ := write_sound h.toInv₀ hw
  -- A place that is alone has a single owner, and otherwise the checker ends what is in the way.
  have hstate : place ∈ s.alone ∧ s' = s ∨ ∃ s₁, use c s place .alone = .ok s₁ ∧ s' = { s₁.known place with alone := place :: (s₁.known place).alone } := by
    split at h₃
    · rename_i hin; exact .inl ⟨by simpa using hin, (ok_pure h₃).symm⟩
    · obtain ⟨s₁, h₄, h₅⟩ := ok_bind h₃; exact .inr ⟨s₁, h₄, (ok_pure h₅).symm⟩
  have key : ∀ loc a, m.locate c true place = .ok loc → m.at? loc = .ok (.ref a) → ∃ o, m.heap a = some o ∧
      (o.count = 1 → Inv c extra m s') ∧ (o.count ≠ 1 → ∃ m₁ m₂, m.retain o.val.refs = .ok m₁ ∧ (m₁.alloc o.val).1.put loc (.ref (m₁.alloc o.val).2) = .ok m₂ ∧
        Inv c extra (m₂.setPending (a :: m₂.pending)) s') := by
    intro loc a hloc hv
    obtain ⟨_, _, p, hfit, hf⟩ := hlok loc hloc
    have hholds : Holds m (home b.root) (b.path ++ p) (.ref a) := ⟨loc, follow_weaken hf, hv⟩
    obtain ⟨o, ho⟩ := hholds.there h.counts hbr a (by simp [occ])
    have hcount : m.count a = o.count := by simp [Mem.count, ho]
    have hinto : Holds m (home b.root) (b.path ++ p ++ [.inside]) o.val := by
      refine ⟨⟨.obj a, []⟩, ?_, at_of (w := o.val) (by simp [Mem.content, ho]) rfl⟩
      rw [follow_append, follow_weaken hf]; simp [Except.bind, Mem.follow, bind, hv, pure, Except.pure]
    have sole : o.count = 1 → Sole m (b.more p) := by
      intro hone
      refine ⟨⟨a, hholds⟩, fun q r d e hd => ?_⟩
      rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
      · have : b.path ++ p = q := (List.append_inj' (by simpa using e : (b.path ++ p) ++ [Step.inside] = q ++ [Step.inside]) rfl).1
        subst this
        cases hholds.unique hd; omega
      · refine follow_counts hf q r' d ?_ hd
        have e' : (b.path ++ p) ++ [Step.inside] = (q ++ .inside :: r') ++ [y] := by simpa using e
        exact (List.append_inj' e' rfl).1
    -- There is a pointer in it, so this is no function.
    have data_ : ∀ {v}, c.isPointer x = false → m.loc (c.slot x) = some v → v.isData = true := by
      intro v hp hv'
      refine pointer_data h.toInv₀ hread hroot hu hp hfit (a := a) ?_ hv'
      rcases hs with _ | ⟨hp', _⟩
      · simpa using hholds
      · rw [hp] at hp'; cases hp'
    refine ⟨o, ho, fun hone => ?_, fun hone => ?_⟩
    · rcases hstate with ⟨_, rfl⟩ | ⟨s₁, h₄, rfl⟩
      · exact h
      · obtain ⟨h₅, h₆, h₇⟩ := use_ok h₄
        have hl : Less c s₁ (s₁.known place) := (less_shared (c := c) s₁ place).trans (less_unindexed _ place)
        have hI := h.less (h₅.trans hl)
        have hux := h₇ x (mentions_root hroot)
        refine hI.addAlone (h₆.weaken hl) (fun j hj => h₇ j hj) ⟨⟨hroot, hs, hfit⟩, hux, fun hp v hv' => ?_⟩ (sole hone)
        exact data_ hp hv'
    · have hnot : place ∉ s.alone := by
        intro hmem
        obtain ⟨x', b', p', hsp, hsole⟩ := h.alone place hmem
        have : x' = x := by have := hsp.root; rw [hroot] at this; cases this; rfl
        subst this
        cases hs.unique h.toInv₀ hu hsp.starts
        obtain ⟨a', ha'⟩ := hsole.1
        obtain ⟨_, l, _, hl, _, hlf⟩ := start_way h.toInv₀ hu (by
          rcases hs with hk | ⟨hp, _⟩
          · exact .inl hk
          · exact .inr hp)
        have : ∃ l, m.follow false (home b.root) b.path = .ok l := by
          have := follow_weaken hf; rw [follow_append] at this
          cases hbl : m.follow false (home b.root) b.path with
          | error e => rw [hbl] at this; cases this
          | ok l => exact ⟨l, rfl⟩
        obtain ⟨l, hbl⟩ := this
        have : p = p' := hfit.unique hsp.fits ((holds_from hbl).mpr hholds) ((holds_from hbl).mpr ha')
        subst this
        have := hsole.2 _ [] a rfl hholds
        omega
      rcases hstate with ⟨hin, _⟩ | ⟨s₁, h₄, rfl⟩
      · exact absurd hin hnot
      obtain ⟨h₅, h₆, h₇⟩ := use_ok h₄
      have hl : Less c s₁ (s₁.known place) := (less_shared (c := c) s₁ place).trans (less_unindexed _ place)
      have hI := h.less (h₅.trans hl)
      have hux := h₇ x (mentions_root hroot)
      have hq := h₆.weaken hl
      have hspots : Spots c m (s₁.known place) place x b p := ⟨⟨hroot, hs, hfit⟩, hux, fun hp v hv' => data_ hp hv'⟩
      have hclear : Clear (s₁.known place) place .alone := ⟨hq, fun q hq => ⟨shared_alone (of_filter hq), by nofun⟩, by nofun⟩
      have halone : ∀ d, (c.interest m (s₁.known place)).alone d → ¬ (b.more p).le d := by
        rintro d (hd | hd)
        · intro hle
          rcases hs with hkx | ⟨hp, u, a', hu', ha', hpt⟩
          · have := (h.rooted.alone d hd).1; rw [← hle.1] at this; simp only [Way.more_root, Site.slot] at this; omega
          · obtain ⟨w, ho'⟩ := h.opens x u a' hu hu' ha'
            cases ho'.points.unique h.counts hpt
            exact ho'.free.facts d (.inl hd) ((b.le_more p).le_trans hle)
        · exact hspots.alone hI.toInv₀ hclear d hd
      have hway : ∀ d, (c.interest m (s₁.known place)).way d → d.le (b.more p) ∨ Sep (b.more p) d := by
        rintro d (hd | ⟨y, hy, hh⟩)
        · rcases hs with hkx | ⟨hp, u, a', hu', ha', hpt⟩
          · exact .inr (sep_roots fun e => by
              have := (h.rooted.way d hd).1; rw [← e] at this; simp only [Way.more_root, Site.slot] at this; omega)
          · obtain ⟨w, ho'⟩ := h.opens x u a' hu hu' ha'
            cases ho'.points.unique h.counts hpt
            exact (ho'.free.more (b.le_more p)).way d hd
        · exact hspots.has hI.toInv₀ hclear hy hh
      have hstill : ∀ d, (c.interest m (s₁.known place)).still d → ¬ d.le (b.more p) := by
        rintro d (hd | ⟨y, v, u, hy, hv', hu', hsrc⟩ | ⟨y, v, hy, hk, hv', rfl, hwhy⟩)
        · intro hle
          rcases hs with hkx | ⟨hp, u, a', hu', ha', hpt⟩
          · have := (h.rooted.still d hd).1; rw [hle.1] at this; simp only [Way.more_root, Site.slot] at this; omega
          · obtain ⟨w, ho'⟩ := h.opens x u a' hu hu' ha'
            cases ho'.points.unique h.counts hpt
            exact ((ho'.free.more (b.le_more p)).still d hd).2 hle
        · exact hspots.unseen hI.toInv₀ hq hy hv' hu' hsrc
        · intro hle
          have hr : c.slot y = b.root := hle.1
          rcases hwhy with hd | ⟨q, before, hq', hj⟩
          · rw [(hspots.rooted hI.toInv₀).2.2 v (by rw [← hr]; exact hv')] at hd; cases hd
          · by_cases hyx : y = x
            · subst hyx; have hj := indexed_iff.mpr (hq'.prefix.subset hj); rw [unindexed_not hroot hq'.mem] at hj; cases hj
            · rcases hs with hkx | ⟨hp, hh⟩
              · exact hyx (slot_inj hr)
              · exact hI.numbers q before hq' y hj x b hux hh hr.symm
      have hon := hI.toInv₀.on
      -- The copy has its own owners.
      have hshare : c.isRoot ((b.more p).more [.inside]).root ∧ Holds m (home ((b.more p).more [.inside]).root) ((b.more p).more [.inside]).path o.val ∧
          (∀ d, (c.interest m (s₁.known place)).alone d → ¬ ((b.more p).more [.inside]).le d) ∧
          ∀ d, (c.interest m (s₁.known place)).way d → d.le ((b.more p).more [.inside]) ∨ Sep ((b.more p).more [.inside]) d :=
        ⟨hbr, hinto, fun d hd hle => halone d hd ((Way.le_more _ _).le_trans hle),
          fun d hd => (hway d hd).imp (fun h => h.le_trans (Way.le_more _ _)) fun h => h.mono (Way.le_more _ _) (Way.le_refl d)⟩
      obtain ⟨m₁, hm₁, hI₁, hp₁, hloc₁, hcontent⟩ := retain_sound hI (.inr ⟨_, hshare⟩)
      have hdata := h.counts.data a o ho
      have hr₁ : Respects (c.interest m (s₁.known place)) m m₁ := by
        obtain ⟨m₁', e₁, e₂, e₃, e₄, e₅, e₆, _⟩ := retain_effect (Counts.there_refs fun a ha => hinto.there h.counts hbr a ha) h.counts.fresh
        rw [hm₁] at e₁; cases e₁
        exact retain_respects hI.toInv₀ (.inr ⟨_, hshare⟩) e₆ e₂ fun a => by rw [e₃, occ_refs]
      obtain ⟨hcounts₂, hmore, hsameheap, hnew⟩ := alloc_effect hI₁.counts hdata
      have hr₂ : Respects (c.interest m (s₁.known place)) m₁ (m₁.alloc o.val).1 := by
        have hcnt : ∀ {b}, m₁.count b = 1 → (m₁.alloc o.val).1.count b = 1 := by
          intro b hb
          obtain ⟨o', ho'⟩ := hI₁.counts.there (a := b) (by omega)
          simp only [Mem.count] at hb ⊢
          rw [hsameheap b (hI₁.counts.inside ho')]; exact hb
        exact respects_more hon rfl (fun _ _ _ _ _ hl => hl.more hmore) (fun w _ hs q r b e hb => hcnt (hs.2 q r b e hb))
          fun w l _ hf q r b e hb => hcnt (follow_counts hf q r b e hb)
      have hall : ∀ base w, m.content base = some w → (m₁.alloc o.val).1.content base = some w := fun base w hw => hmore base w (by rw [hcontent]; exact hw)
      have hr₂' := hr₁.trans hr₂
      -- The way to the place is the same, and still has no other owners.
      have hf₂ : (m₁.alloc o.val).1.follow true (home b.root) (b.path ++ p) = .ok loc := by
        refine follow_refs hf fun q r d e hd => ⟨hd.more hall, fun hone' => ?_⟩
        have hsole := way_sole (by rw [← e]; exact hf) hd
        have hzero : occ d o.val = 0 := by
          refine Classical.byContradiction fun hne => ?_
          obtain ⟨_, hpre⟩ := sole_apart h.counts hbr hbr hsole rfl hd hinto (by omega)
          have := hpre.length_le
          have e' := congrArg List.length e
          simp at this e'; omega
        obtain ⟨o', ho'⟩ := hd.there h.counts hbr d (by simp [occ])
        have h₁ : m₁.count d = 1 := by
          obtain ⟨m₁', e₁, _, e₃, _⟩ := retain_effect (Counts.there_refs fun a ha => hinto.there h.counts hbr a ha) h.counts.fresh
          rw [hm₁] at e₁; cases e₁
          rw [e₃, occ_refs, hzero]; omega
        obtain ⟨o₁, ho₁⟩ := hI₁.counts.there (a := d) (by omega)
        simp only [Mem.count] at h₁ ⊢
        rw [hsameheap d (hI₁.counts.inside ho₁)]; exact h₁
      have hv₂ : (m₁.alloc o.val).1.at? loc = .ok (.ref a) := at_keep (fun _ => True) (fun b v _ => hall b v) trivial hv
      have hsize : (m₁.alloc o.val).2 = m.size := by
        obtain ⟨m₁', e₁, _, _, e₄, _⟩ := retain_effect (Counts.there_refs fun a ha => hinto.there h.counts hbr a ha) h.counts.fresh
        rw [hm₁] at e₁; cases e₁; exact e₄
      have hbase := root_of_follow h.counts (p := b.path ++ p) hbr hf hv
      have hne : loc.base ≠ .obj (m₁.alloc o.val).2 := by
        intro hb; rw [hb, hsize] at hbase; exact absurd hbase (Nat.lt_irrefl _)
      obtain ⟨m₂, hput, hchanged, howners, hcount₂, hsize₂, hpend₂, hfresh₂, hother, hsome⟩ :=
        put_effect (c := c) (new := .ref (m₁.alloc o.val).2) hcounts₂.fresh (root_of_follow hcounts₂ (p := b.path ++ p) hbr hf₂ hv₂) hv₂
      have hca : (m₁.alloc o.val).1.content (.obj a) = some o.val := hall _ _ (by simp [Mem.content, ho])
      have hcb : (m₁.alloc o.val).1.content (.obj (m₁.alloc o.val).2) = some o.val := by
        show ((m₁.alloc o.val).1.heap m₁.size).map (·.val) = _
        rw [hnew]; rfl
      have hr₃ := copy_respects hcounts₂ hon (w := b.more p) hbr halone hstill hway hf₂ hv₂ hca hcb hne hchanged hcount₂ hother hsome (by
        rintro (⟨hb', hlt⟩ | ⟨hle, hk, hcn⟩)
        · rcases hs with hkx | ⟨hp, u, a', hu', ha', hpt⟩
          · simp only [Way.more_root, Site.slot] at hlt; omega
          · obtain ⟨w, ho'⟩ := h.opens x u a' hu hu' ha'
            cases ho'.points.unique h.counts hpt
            cases hv₀ : m.loc b.root with
            | none => exact nothing_there hv₀ hholds
            | some y => exact no_pointer hv₀ (isBits_spec (h.outerBits _ y (ho'.var hlt) hb' hv₀)).2 hholds
        · have hur := (hspots.rooted hI.toInv₀).2.1 hle
          cases hv₀ : m.loc b.root with
          | none => exact nothing_there hv₀ hholds
          | some y =>
            refine no_pointer hv₀ (isBits_spec (hI.bits _ y hur.1 (not_pointer hk) hcn ?_)).2 hholds
            show m.loc (c.slot (b.root - c.off)) = some y
            rw [slot_sub (c := c) (i := b.root) hle]; exact hv₀)
      refine ⟨m₁, m₂, hm₁, hput, ?_⟩
      have hI₂ : Inv c (fun d => extra d + occ d (.ref a)) m₂ (s₁.known place) := by
        refine hI.respected (hr₂'.trans hr₃) ⟨fun d hd => hfresh₂ d (by omega), fun d => ?_, fun d o' ho' => ?_⟩
        · have e₁ := howners d; have e₂ := hcounts₂.count d
          rw [hcount₂]; omega
        · by_cases hb : loc.base = .obj d
          · obtain ⟨y, hy, _⟩ := at_ok hv₂
            have h₁ := hchanged.here y hy
            rw [hb] at hy h₁
            simp only [Mem.content, ho', Option.map_some, Option.some.injEq] at h₁
            simp only [Mem.content, Option.map_eq_some_iff] at hy
            obtain ⟨o₀, ho₀, rfl⟩ := hy
            rw [h₁]; exact set_data (hcounts₂.data d o₀ ho₀) rfl
          · have h₁ := hchanged.same (.obj d) (Ne.symm hb)
            simp only [Mem.content, ho', Option.map_some] at h₁
            obtain ⟨o₀, ho₀, h₂⟩ := Option.map_eq_some_iff.mp h₁.symm
            rw [← h₂]; exact hcounts₂.data d o₀ ho₀
      have hthere := (hr₂'.trans hr₃).within (core_within c m _ hI.bound)
      have hsp₂ : Spots c m₂ (s₁.known place) place x b p := by
        refine ⟨⟨hroot, (hthere.starts hI.toInv₀ hI₂.counts hux).mpr hs, (now_iff fun j hj => ?_).mpr hfit⟩, hux, fun hp v hv' => ?_⟩
        · -- The numbers on the way are the same, since there is a pointer in what has changed.
          have e₁ : (m₁.alloc o.val).1.loc = m.loc := hloc₁
          rw [← e₁]
          refine hother _ fun hb => ?_
          obtain ⟨n, hn⟩ := fits_number hfit hj
          have hbr' : b.root = c.slot j := by
            rcases follow_split hf with ⟨h₁, _⟩ | ⟨_, _, _, h₁, _⟩
            · rw [hb] at h₁; injection h₁ with h₁; exact h₁.symm
            · rw [hb] at h₁; cases h₁
          exact no_pointer hn (fun _ => rfl) (by rw [← hbr']; exact hholds)
        · by_cases hk : (c.var x).kind = .owned
          · obtain ⟨u, hu'⟩ := h.some_ x hu.1
            obtain ⟨v', h₁, h₂⟩ := hthere.data _ u (.inr ⟨by simp [Site.slot], by simpa [Site.slot] using hux.1⟩)
              (by simpa [Ctx.core, Ctx.interest] using Ctx.isRoot_own (h.bound x hu.1) hk) hu' (data_ hp hu')
            rw [hv'] at h₁; cases h₁; exact h₂
          · rw [hthere.same hux.1 hk] at hv'; exact data_ hp hv'
      have hsole₂ : Sole m₂ (b.more p) := by
        have hnewplace : Holds m₂ (home b.root) (b.path ++ p) (.ref (m₁.alloc o.val).2) := still_way hcounts₂ hbr hf₂ hv₂ hchanged
        refine ⟨⟨_, hnewplace⟩, fun q r d e hd => ?_⟩
        rw [hcount₂]
        rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
        · have : b.path ++ p = q := (List.append_inj' (by simpa using e : (b.path ++ p) ++ [Step.inside] = q ++ [Step.inside]) rfl).1
          subst this
          cases hnewplace.unique hd
          simp only [Mem.count]
          show (match (m₁.alloc o.val).1.heap m₁.size with | some o => o.count | none => 0) = 1
          rw [hnew]
        · have e' : b.path ++ p = q ++ .inside :: r' := by
            have e' : (b.path ++ p) ++ [Step.inside] = (q ++ .inside :: r') ++ [y] := by simpa using e
            exact (List.append_inj' e' rfl).1
          have : ∃ d', Holds (m₁.alloc o.val).1 (home b.root) q (.ref d') := by
            have hf' := follow_weaken hf₂
            rw [e', follow_append] at hf'
            cases hq' : (m₁.alloc o.val).1.follow false (home b.root) q with
            | error e => rw [hq'] at hf'; cases hf'
            | ok l =>
              rw [hq'] at hf'
              obtain ⟨d', hd', _⟩ := follow_inside hf'
              exact ⟨d', l, hq', hd'⟩
          obtain ⟨d', l, hlq, hlv⟩ := this
          obtain ⟨e₁, e₂⟩ := follow_before hcounts₂ hbr hf₂ hchanged hlq hlv e'
          cases (show Holds m₂ (home b.root) q (.ref d') from ⟨l, e₁, e₂⟩).unique hd
          exact follow_counts hf₂ q r' _ e' ⟨l, hlq, hlv⟩
      have := hI₂.addAlone hq (fun j hj => h₇ j hj) hsp₂ hsole₂
      exact Inv.giveUp (v := .ref a) this
  constructor
  · intro e h'
    rcases run_error h' with h' | ⟨loc, hloc, h'⟩
    · exact hlerr e h'
    · rcases run_error h' with h' | ⟨v, hv, h'⟩
      · rintro rfl; exact at_fine (hlok loc hloc).2.1 h'
      · cases v with
        | ref a =>
          obtain ⟨o, ho, _, h₅⟩ := key loc a hloc hv
          simp only [ho] at h'
          split at h'
          · cases h'
          · obtain ⟨m₁, m₂, e₁, e₂, _⟩ := h₅ (by assumption)
            rcases run_error h' with h' | ⟨_, e₃, h'⟩
            · rw [e₁] at h'; cases h'
            · rw [e₁] at e₃; cases e₃
              rcases run_error h' with h' | ⟨_, _, h'⟩
              · rw [e₂] at h'; cases h'
              · cases h'
        | num | tag | code | addr | view | nil | cons => cases h'; nofun
  · intro m' h'
    obtain ⟨loc, hloc, h'⟩ := run_ok h'
    obtain ⟨v, hv, h'⟩ := run_ok h'
    cases v with
    | ref a =>
      obtain ⟨o, ho, h₄, h₅⟩ := key loc a hloc hv
      simp only [ho] at h'
      split at h'
      · cases h'; exact h₄ (by assumption)
      · obtain ⟨m₁, m₂, e₁, e₂, e₄⟩ := h₅ (by assumption)
        obtain ⟨_, e₃, h'⟩ := run_ok h'
        rw [e₁] at e₃; cases e₃
        obtain ⟨_, e₃, h'⟩ := run_ok h'
        rw [e₂] at e₃; cases e₃
        cases h'; exact e₄
    | num | tag | code | addr | view | nil | cons => cases h'

end Mir
