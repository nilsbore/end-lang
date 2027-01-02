import Mir.Read

/-!
What it means that the checker has ended everything that is in the way of a place: nobody relies on what is there, and nobody else can change it.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

theorem relation_prefix' {p q : List Step} (h : p <+: q ∨ q <+: p) : relation p q ≠ .disjoint ∧ relation p q ≠ .unclear := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [relation_prefix]; exact ⟨nofun, nofun⟩
  · cases t with
    | nil => rw [List.append_nil]; have := relation_prefix q []; rw [List.append_nil] at this; rw [this]; exact ⟨nofun, nofun⟩
    | cons s t => rw [relation_isPart]; exact ⟨nofun, nofun⟩

/-- Places whose paths have something in common overlap for the checker. -/
theorem overlaps_of {ix ix' : Index → Nat → Prop} {r : Option Nat} {ps qs p q : List Step} (hp : Fits ix ps p) (hq : Fits ix' qs q) (h : p <+: q ∨ q <+: p) :
    Place.overlaps ⟨r, ps⟩ ⟨r, qs⟩ = true := by
  simp only [Place.overlaps, decide_true, Bool.true_and, decide_eq_true_eq]
  intro hd
  have := relation_prefix' h
  rcases fits_disjoint hp hq hd with h' | h'
  · exact this.1 h'
  · exact this.2 h'

/-- Whether somebody who comes from a place in a certain way has to end. -/
def Ends (use : Use) (isChange : Bool) : Prop := use = .write ∨ isChange = true

theorem conflicts_of {l : Loan} {place : Place} {use : Use} (h : l.place.overlaps place = true) (hu : use = .write ∨ l.kind ≠ .like) : l.conflicts place use = true := by
  obtain ⟨k, q⟩ := l
  rcases hu with rfl | hk
  · cases k <;> simp_all [Loan.conflicts]
  · cases use <;> cases k <;> simp_all [Loan.conflicts]

/-- What comes from a variable has nothing in common with a place in it, after that was used. -/
theorem From.apart {f : Bool} {y x : Nat} {a b : Way} (h : From s f y a x true b) (hl : Linked s) (hy : Usable s y) {place : Place} {use : Use}
    (hc : Quiet s place use) (hu : Ends use f) (hr : place.root = some x) {ix : Index → Nat → Prop} {p : List Step} (hp : Fits ix place.path p) : Sep a (b.more p) := by
  rcases h with h | ⟨_, z, k, q, h₁, h₂, h₃, h₄⟩
  · exact h.mono (Way.le_refl a) (b.le_more p)
  · refine Classical.byContradiction fun hn => ?_
    obtain ⟨q', hq', hle, _⟩ := h₄ rfl
    have hz := h₁.usable hl hy
    have := hc z _ hz h₂
    have hcomp : q' <+: p ∨ p <+: q' := by
      rcases not_sep hn with h' | h'
      · exact .inl (Way.more_le_more.mp (hle.le_trans h'))
      · rcases Way.le.or hle h' with h' | h'
        · exact .inl (Way.more_le_more.mp h')
        · exact .inr (Way.more_le_more.mp h')
    rw [conflicts_of (l := ⟨k, ⟨some x, q⟩⟩) (by have := overlaps_of (r := some x) hq' hp hcomp; obtain ⟨r, path⟩ := place; dsimp only at hr; subst hr; exact this)
      (hu.imp (fun h => h) h₃)] at this
    cases this

/-- The same for a function that was used as a whole: nothing comes from it any more. -/
theorem From.whole {f g : Bool} {y x : Nat} {a b : Way} (h : From s f y a x g b) (hl : Linked s) (hy : Usable s y) {place : Place}
    {use : Use} (hc : Quiet s place use) (hu : Ends use f) (hr : place.root = some x) (hp : place.path = []) : Sep a b := by
  rcases h with h | ⟨_, z, k, q, h₁, h₂, h₃, _⟩
  · exact h
  · have hz := h₁.usable hl hy
    have := hc z _ hz h₂
    obtain ⟨r, path⟩ := place
    dsimp only at hr hp; subst hr; subst hp
    rw [conflicts_of (l := ⟨k, ⟨some x, q⟩⟩) (overlaps_all x q) (hu.imp (fun h => h) h₃)] at this; cases this

theorem From.more {f g : Bool} {y x : Nat} {a b : Way} (h : From s true y a x g b) {a' : Way} (ha : a.le a') : From s f y a' x g b := by
  rcases h with h | ⟨hle₀, z, k, q, h₁, h₂, h₃, h₄⟩
  · exact .inl (h.mono ha (Way.le_refl b))
  · refine .inr ⟨hle₀.le_trans ha, z, k, q, h₁, h₂, fun _ => h₃ rfl, fun hg => ?_⟩
    obtain ⟨q', h₅, h₆, _⟩ := h₄ hg
    exact ⟨q', h₅, h₆.le_trans ha, fun hk => absurd hk (h₃ rfl)⟩

theorem not_pointer {x : Nat} (h : (c.var x).kind = .owned) : c.isPointer x = false := by simp [Context.isPointer, h]

theorem carries_iff {s : State} {place : Place} {x : Nat} (hr : place.root = some x) : s.carries place = true ↔ ∃ q, (x, ⟨.changes, q⟩) ∈ s.loans := by
  simp only [State.carries, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y, ⟨k, q⟩⟩, h₁, h₂, h₃⟩
    dsimp only at h₂ h₃; subst h₃; rw [hr] at h₂; cases h₂; exact ⟨q, h₁⟩
  · rintro ⟨q, h⟩; exact ⟨_, h, hr, rfl⟩

/-- A variable that is no function which changes something has only data. -/
theorem Inv₀.is_data (h : Inv₀ c extra m s) {place : Place} {x : Nat} (hr : place.root = some x) (hc : s.carries place = false) (hlent : c.isLent place = false) (hu : Usable s x)
    (hp : c.isPointer x = false) {v : V} (hv : m.loc (c.slot x) = some v) : v.isData = true := by
  rcases h.data x v hu hp hv with (h' | ⟨h', _⟩) | ⟨q, hq⟩
  · exact h'
  · rw [show c.isLent place = (c.var x).isLent by simp [Context.isLent, hr], h'] at hlent; cases hlent
  · rw [(carries_iff hr).mpr ⟨q, hq⟩] at hc; cases hc

/-- Everything of interest belongs to somebody. -/
theorem Inv₀.on (h : Inv₀ c extra m s) : (c.interest m s).On c.isRoot := by
  have outer : ∀ {i}, i < c.off → c.outer.root i = true → c.isRoot i := fun h₁ h₂ => .inr ⟨h₁, h₂⟩
  have starts : ∀ {x b} (p : List Step), Usable s x → Starts c m x b → c.isRoot (b.more p).root := by
    intro x b _ hx hb
    cases hb with
    | own hk => exact Ctx.isRoot_own (h.bound x hx.1) hk
    | pointer _ hh => obtain ⟨_, _, _, _, hp⟩ := hh; exact hp.1
  refine ⟨fun i _ => by simp [Ctx.interest], ?_, ?_, ?_, ?_⟩
  · rintro w (hw | ⟨q, hq, x, b, p, hs, rfl⟩)
    · exact outer (h.rooted.alone w hw).1 (h.rooted.alone w hw).2
    · exact starts p (h.tidy.fact (.inl hq) hs.root) hs.starts
  · rintro w (hw | ⟨f, hf, before, _, _, x, b, p, hs, rfl⟩)
    · exact outer (h.rooted.tag w hw).1 (h.rooted.tag w hw).2
    · exact starts p (h.tidy.fact (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩)) hs.root) hs.starts
  · rintro w (hw | ⟨x, v, u, _, _, _, hs⟩ | ⟨x, v, hx, hk, _, rfl, _⟩)
    · exact outer (h.rooted.still w hw).1 (h.rooted.still w hw).2
    · exact hs.root
    · exact Ctx.isRoot_own (h.bound x hx.1) hk
  · rintro w (hw | ⟨x, _, _, _, _, _, hp⟩)
    · exact outer (h.rooted.way w hw).1 (h.rooted.way w hw).2
    · exact hp.1

/-- The way of a place, from a variable that owns something or a pointer. -/
structure Spots (c : Ctx) (m : Mem) (s : State) (place : Place) (x : Nat) (b : Way) (p : List Step) : Prop extends Spot c m place x b p where
  usable : Usable s x
  data : c.isPointer x = false → ∀ v, m.loc (c.slot x) = some v → v.isData = true

theorem Clear.isWrite {place : Place} {use : Use} (h : Clear s place use) {q : Place} (hq : q ∈ s.alone) : place.contains q = false := (h.alone q hq).1

theorem contains_before {place q : Place} {before : List Step} (hb : before <+: q.path) (h : place.contains q = false) : place.contains ⟨q.root, before⟩ = false := by
  cases hc : place.contains ⟨q.root, before⟩ with
  | false => rfl
  | true =>
    obtain ⟨t, ht⟩ := hb
    have := contains_more (t := t) hc
    obtain ⟨r, path⟩ := q
    dsimp only at ht this; subst ht
    rw [this] at h; cases h

/-- Nothing that is known is in the way of whoever uses a place. -/
theorem Spots.facts (h : Inv₀ c extra m s) {place : Place} {use : Use} (hc : Clear s place use) {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p)
    {q : Place} (hq : q ∈ s.alone ∨ q ∈ s.cases.map (·.1)) {before : List Step} (hcontains : place.contains ⟨q.root, before⟩ = false)
    {y : Nat} {b' : Way} {p' : List Step} (hy : Spot c m ⟨q.root, before⟩ y b' p') (hapt : Apt c m s y b' (b'.more p')) : ¬ (b.more p).le (b'.more p') := by
  intro hle
  have huy := h.tidy.fact hq hy.root
  by_cases hyx : y = x
  · subst hyx
    cases hy.starts.unique h huy hs.starts
    have := contains_of_prefix (p := place) (q := ⟨q.root, before⟩) (hs.root.trans hy.root.symm) hs.fits hy.fits (Way.more_le_more.mp hle)
    rw [hcontains] at this; cases this
  · have use_ : From s true y b' x true b → False := by
      intro hf
      have := hf.apart h.tidy.linked huy hc.loans (.inr rfl) hs.root hs.fits
      rcases Way.le.or hle (b'.le_more p') with h' | h'
      · exact this.2 h'
      · exact this.1 h'
    rcases hs.starts with hk | ⟨hp, hh⟩
    · -- What starts at another variable can only get here with a pointer.
      rcases hy.starts with hk' | ⟨hp', hh'⟩
      · exact hyx (slot_inj hle.1).symm
      · exact use_ (h.own y b' x huy hs.usable hh' hk)
    · obtain ⟨_, hf⟩ := hapt x b hs.usable (Ne.symm hyx) hh ((b.le_more p).le_trans hle)
      rw [hp] at hf; exact use_ hf

theorem Spots.alone (h : Inv₀ c extra m s) {place : Place} {use : Use} (hc : Clear s place use) {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p) :
    ∀ a, IsAlone c m s a → ¬ (b.more p).le a := by
  rintro a ⟨q, hq, y, b', p', hy, rfl⟩
  exact hs.facts h hc (.inl hq) (hc.alone q hq).1 hy (h.apt q _ (.inl ⟨hq, rfl⟩) y b' p' hy)

/-- What anybody else sees or can change is somewhere else, or around the place. -/
theorem Spots.has (h : Inv₀ c extra m s) {place : Place} {use : Use} (hc : Clear s place use) {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p)
    {y : Nat} {a : Way} (hy : Usable s y) (hh : Has c m y a) : a.le (b.more p) ∨ Sep (b.more p) a := by
  have apart : From s true y a x true b → Sep (b.more p) a := fun hf => (hf.apart h.tidy.linked hy hc.loans (.inr rfl) hs.root hs.fits).symm
  rcases hs.starts with hk | ⟨hp, hx⟩
  · exact .inr (apart (h.own y a x hy hs.usable hh hk))
  · by_cases hyx : y = x
    · subst hyx
      cases Starts.unique h hy (.pointer hp hh) (.pointer hp hx)
      exact .inl (Way.le_more _ p)
    · rcases h.pairs y a x b hy hs.usable hyx hh hx with hf | ⟨_, hle⟩
      · rw [hp] at hf; exact .inr (apart hf)
      · exact .inl (hle.le_trans (b.le_more p))

/-- **Nobody relies on a place after the checker has ended what is in the way of a change there.** -/
theorem Spots.free (h : Inv₀ c extra m s) {place : Place} (hc : Clear s place .write) {x : Nat} {b : Way} {p : List Step} (hs : Spots c m s place x b p) :
    (c.interest m s).Free (b.more p) := by
  have hon := h.on
  have outer : c.outer.Free (b.more p) := by
    rcases hs.starts with hk | ⟨hp, v, a, hv, ha, hpt⟩
    · have : ∀ a : Way, a.root < c.off → a.root ≠ (c.slot x) := by intro a ha; simp only [Site.slot]; omega
      refine ⟨fun a ha hle => ?_, fun a ha => sep_roots fun e => ?_, fun a ha => .inr (sep_roots fun e => ?_)⟩
      · exact this a (ha.elim (fun h' => (h.rooted.alone a h').1) fun h' => (h.rooted.tag a h').1) hle.1.symm
      · exact this a (h.rooted.still a ha).1 e.symm
      · exact this a (h.rooted.way a ha).1 e.symm
    · obtain ⟨w, ho⟩ := h.opens x v a hs.usable hv ha
      cases ho.points.unique h.counts hpt
      exact ho.free.more (b.le_more p)
  -- A variable of this function that cannot be a part of the place.
  have variable_ : ∀ {y}, Usable s y → (c.var y).kind = .owned → (∀ w, Has c m x w → w.root ≠ c.slot y) → y ≠ x → Sep (b.more p) ⟨c.slot y, []⟩ := by
    intro y _ _ hn hyx
    refine sep_roots fun e => ?_
    rcases hs.starts with hk | ⟨_, hh⟩
    · exact hyx (slot_inj e).symm
    · exact hn b hh e
  refine ⟨?_, ?_, ?_⟩
  · rintro a ((ha | ha) | (ha | ⟨f, hf, before, hb, hreal, y, b', p', hy, rfl⟩))
    · exact outer.facts a (.inl ha)
    · exact hs.alone h hc a ha
    · exact outer.facts a (.inr ha)
    · have hq : f.1 ∈ s.alone ∨ f.1 ∈ s.cases.map (·.1) := .inr (List.mem_map.mpr ⟨f, hf, rfl⟩)
      exact hs.facts h hc hq (contains_before hb (hc.cases rfl f hf).1) hy (h.apt _ before (.inr ⟨List.mem_map.mpr ⟨f, hf, rfl⟩, hb, hreal⟩) y b' p' hy)
  · rintro a (ha | ⟨y, v, u, hy, hv, hu, hsrc⟩ | ⟨y, v, hy, hk, hv, rfl, hwhy⟩)
    · exact outer.still a ha
    · have apart : From s false y a x true b → Sep (b.more p) a := fun hf => (hf.apart h.tidy.linked hy hc.loans (.inl rfl) hs.root hs.fits).symm
      rcases hs.starts with hk | ⟨hp, hh⟩
      · exact apart (hsrc.own x hs.usable hk)
      · have hyx : y ≠ x := by
          rintro rfl
          obtain ⟨base, k, f, hv'⟩ := h.pointer y hy hp
          rw [hv] at hv'; cases hv'
          have hkind : (c.var y).kind ≠ .owned := fun h' => by rw [not_pointer h'] at hp; cases hp
          simp [sourcesOf, hp, V.views] at hu
        have := hsrc.others x b hs.usable (Ne.symm hyx) hh
        rw [hp] at this; exact apart this
    · by_cases hyx : y = x
      · subst hyx
        rcases hwhy with hd | ⟨q, before, hq, hj⟩
        · rw [hs.data (not_pointer hk) v hv] at hd; cases hd
        · exfalso
          have hj : q.isIndexedBy y = true := indexed_iff.mpr (hq.prefix.subset hj)
          rcases hq.mem with hq | hq
          · rw [(hc.alone q hq).2 rfl y hs.root] at hj; cases hj
          · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
            rw [(hc.cases rfl f hf).2 y hs.root] at hj; cases hj
      · refine variable_ hy hk ?_ hyx
        rintro w ⟨v', a, hv', ha, hpt⟩ hroot
        rcases hwhy with hd | ⟨q, before, hq, hj⟩
        · obtain ⟨w', ho⟩ := h.opens x v' a hs.usable hv' ha
          cases ho.points.unique h.counts hpt
          rw [ho.data v (by rw [hroot]; exact hv)] at hd; cases hd
        · exact h.numbers q before hq y hj x w hs.usable ⟨v', a, hv', ha, hpt⟩ hroot
  · rintro a (ha | ⟨y, hy, hh⟩)
    · exact outer.way a ha
    · exact hs.has h hc hy hh

end Mir
