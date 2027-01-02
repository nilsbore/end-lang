import Mir.Touch

/-!
A variable gets a new value. It does not matter where that comes from: `New` says what has to be true about it.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

theorem addrs_apart (hc : Counts c m extra) {l : List Address} (h : l.Pairwise fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w') {a a' : Address}
    (ha : a ∈ l) (ha' : a' ∈ l) {w w' : Way} (hw : Points c m w a) (hw' : Points c m w' a') (hne : w ≠ w') : Sep w w' := by
  by_cases e : a = a'
  · subst e; exact absurd (hw.unique hc hw') hne
  induction h with
  | nil => cases ha
  | @cons b l h₁ _ ih =>
    by_cases hab : a = b
    · subst hab
      exact h₁ a' ((List.mem_cons.mp ha').resolve_left (Ne.symm e)) w w' hw hw'
    · have hin := (List.mem_cons.mp ha).resolve_left hab
      by_cases hab' : a' = b
      · subst hab'; exact (h₁ a hin w' w hw' hw).symm
      · exact ih hin ((List.mem_cons.mp ha').resolve_left hab')

/-- What a new value with some loans comes from, like `From`. -/
def Via (s : State) (loans : List Loan) (isChange : Bool) (w : Way) (y : Nat) (hasParts : Bool) (b : Way) : Prop :=
  Sep w b ∨ b.le w ∧ ((∃ k p, (⟨k, ⟨some y, p⟩⟩ : Loan) ∈ loans ∧ (isChange = true → k ≠ .like) ∧
      (hasParts = true → ∃ q, Fits anyIndex p q ∧ (b.more q).le w ∧ (k = .like → w = b.more q))) ∨
    ∃ l ∈ loans, ∃ x z k p, l.place.root = some x ∧ Star s x z ∧ (z, ⟨k, ⟨some y, p⟩⟩) ∈ s.loans ∧ (isChange = true → k ≠ .like) ∧
      (hasParts = true → ∃ q, Fits anyIndex p q ∧ (b.more q).le w))

/-- Where a new value comes from that has another owner. -/
structure NewSource (c : Ctx) (m : Mem) (s : State) (loans : List Loan) (all v : V) (w : Way) : Prop where
  root : c.isRoot w.root
  usable : c.off ≤ w.root → Usable s (w.root - c.off)
  holds : Holds m (home w.root) w.path v
  own : ∀ y, Usable s y → (c.var y).kind = .owned → Via s loans false w y true ⟨c.slot y, []⟩
  others : ∀ y b, Usable s y → Has c m y b → Via s loans false w y (c.isPointer y) b
  self : ∀ a ∈ all.addrs, ∀ b, Points c m b a → Sep w b
  alone : ∀ a, c.outer.alone a ∨ IsAlone c m s a → ¬ w.le a
  outer : ∀ a, c.outer.way a → a.le w ∨ Sep w a

/-- Everything of interest except for what borrowed variables see. -/
def Ctx.steady (c : Ctx) (m : Mem) (s : State) : Interest := { c.core m s with
  still := fun w => c.outer.still w ∨ ∃ x v, Usable s x ∧ (c.var x).kind = .owned ∧ m.loc (c.slot x) = some v ∧ w = ⟨c.slot x, []⟩ ∧
      (v.isData = false ∨ ∃ q before, IsFact c m s q before ∧ .element (.var x) ∈ before) }

theorem free_steady {w : Way} (h : (c.core m s).Free w) : (c.steady m s).Free w :=
  ⟨h.facts, fun a ha => h.still a (ha.imp (fun h => h) .inr), h.way⟩

/-- An address in a new value. -/
structure NewOpen (c : Ctx) (m : Mem) (s : State) (loans : List Loan) (a : Address) (w : Way) : Prop extends Open c m s a w where
  others : (c.steady m s).Free w
  own : ∀ y, Usable s y → (c.var y).kind = .owned → Via s loans true w y true ⟨c.slot y, []⟩
  has : ∀ y b, Usable s y → Has c m y b → Via s loans true w y (c.isPointer y) b

structure New (c : Ctx) (m : Mem) (s : State) (t : Nat) (v : V) (loans : List Loan) : Prop where
  pointer : c.isPointer t = true → ∃ b k f, v = .addr b k f
  data : c.isPointer t = false → (v.isData = true ∨ (c.var t).isLent = true ∧ v.addrs = []) ∨ ∃ p, (⟨.changes, p⟩ : Loan) ∈ loans
  bits : c.isPointer t = false → c.counted (c.var t).ty = false → v.isBits = true
  roots : ∀ l ∈ loans, ∀ x, l.place.root = some x → Usable s x
  opens : ∀ a ∈ v.addrs, ∃ w, NewOpen c m s loans a w
  self : v.addrs.Pairwise fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w'
  sources : ∀ u ∈ sourcesOf c t v, u.refs = [] ∨ ∃ w, NewSource c m s loans v u w
  /-- What others see is somewhere else. -/
  seen : ∀ x u u', Usable s x → m.loc (c.slot x) = some u → u' ∈ sourcesOf c x u → u'.refs = [] ∨ ∃ w, Source c m s x u' w ∧ ∀ a ∈ v.addrs, ∀ b, Points c m b a → Sep b w
  given : c.isPointer t = true → ∀ a ∈ v.addrs, ∀ w, Points c m w a → (∃ o, c.lent o ∧ o.le w) ∨ c.off ≤ w.root

/-- If an address is free, nobody sees what is there. -/
theorem seen_of (h : Inv₀ c extra m s) {v : V} (hf : ∀ a ∈ v.addrs, ∀ b, Points c m b a → (c.core m s).Free b) :
    ∀ x u u', Usable s x → m.loc (c.slot x) = some u → u' ∈ sourcesOf c x u → u'.refs = [] ∨ ∃ w, Source c m s x u' w ∧ ∀ a ∈ v.addrs, ∀ b, Points c m b a → Sep b w :=
  fun x u u' hx hu hu' => (h.sources x u u' hx hu hu').imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs, fun a ha b hb => (hf a ha b hb).still w (.inr (.inl ⟨x, u, u', hx, hu, hu', hs⟩))⟩

theorem seen_data (h : Inv₀ c extra m s) {v : V} (hd : v.isData = true) :
    ∀ x u u', Usable s x → m.loc (c.slot x) = some u → u' ∈ sourcesOf c x u → u'.refs = [] ∨ ∃ w, Source c m s x u' w ∧ ∀ a ∈ v.addrs, ∀ b, Points c m b a → Sep b w :=
  seen_of h (by simp [data_addrs hd])

/-- A variable has a value now, with these loans. -/
def State.with' (s : State) (t : Nat) (loans : List Loan) : State := { s with live := t :: s.live, loans := loans.map (t, ·) ++ s.loans }

theorem usable_with {t : Nat} {loans : List Loan} {x : Nat} (ht : t ∉ s.stale) : Usable (s.with' t loans) x ↔ x = t ∨ Usable s x := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases List.mem_cons.mp h₁ with h | h
    · exact .inl h
    · exact .inr ⟨h, h₂⟩
  · rintro (rfl | h)
    · exact ⟨by simp [State.with'], ht⟩
    · exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩

theorem Star.with' {t : Nat} {loans : List Loan} {x z : Nat} (h : Star s x z) : Star (s.with' t loans) x z := by
  induction h with
  | refl => exact .refl
  | step h h' _ ih => exact .step (List.mem_append_right _ h) h' ih

theorem From.with' {t : Nat} {loans : List Loan} {f g : Bool} {x y : Nat} {w b : Way} (h : From s f x w y g b) : From (s.with' t loans) f x w y g b := by
  rcases h with h | ⟨hle, z, k, p, h₁, h₂, h₃⟩
  · exact .inl h
  · exact .inr ⟨hle, z, k, p, h₁.with', List.mem_append_right _ h₂, h₃⟩

theorem Via.from {t : Nat} {loans : List Loan} {f g : Bool} {y : Nat} {w b : Way} (h : Via s loans f w y g b) (hn : ∀ l ∈ s.loans, l.1 ≠ t) :
    From (s.with' t loans) f t w y g b := by
  rcases h with h | ⟨hle, ⟨k, p, h₁, h₂, h₃⟩ | ⟨l, hl, x, z, k, p, h₀, h₁, h₂, h₃, h₄⟩⟩
  · exact .inl h
  · refine .inr ⟨hle, t, k, p, .refl, List.mem_append_left _ (List.mem_map.mpr ⟨_, h₁, rfl⟩), h₂, fun hg => ?_⟩
    obtain ⟨q, h₄, h₅, h₆⟩ := h₃ hg
    exact ⟨q, h₄, h₅, fun hk _ => h₆ hk⟩
  · refine .inr ⟨hle, z, k, p, .step (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩)) h₀ h₁.with', List.mem_append_right _ h₂, h₃, fun hg => ?_⟩
    obtain ⟨q, h₅, h₆⟩ := h₄ hg
    exact ⟨q, h₅, h₆, fun _ hz => absurd hz (hn _ h₂)⟩

theorem setLoc_other {i j : Nat} {v : Option V} (h : i ≠ j) : (m.setLoc j v).loc i = m.loc i := by simp [Mem.setLoc, h]
theorem setLoc_same {i : Nat} {v : Option V} : (m.setLoc i v).loc i = v := by simp [Mem.setLoc]

/-- Nothing of interest is in a variable that has no value. -/
theorem setLoc_respects (h : Inv₀ c extra m s) {t : Nat} (hl : t ∉ s.live) (v : Option V) : Respects (c.core m s) m (m.setLoc (c.slot t) v) := by
  have hslot : c.off ≤ c.slot t := by simp [Site.slot]
  have there : ∀ {i p l u}, i ≠ c.slot t → At m (home i) p l u → At (m.setLoc (c.slot t) v) (home i) p l u := by
    intro i p l u hi ha
    refine ha.keep (fun base => base ≠ .var (c.slot t)) ?_ (fun _ _ _ _ => nofun) (by simpa [home] using hi)
    intro base u hb hu
    cases base with
    | var j => simpa [Mem.content, Mem.setLoc, show j ≠ c.slot t from fun e => hb (by rw [e])] using hu
    | obj j => exact hu
  have way_ : ∀ {x b}, Usable s x → Starts c m x b → ∀ p, (b.more p).root ≠ c.slot t := by
    intro x b hx hb p e
    have e : b.root = c.slot t := e
    rcases hb with hk | ⟨_, v, a, hv, ha, hp⟩
    · exact hl (slot_inj e ▸ hx.1)
    · obtain ⟨w, ho⟩ := h.opens x v a hx hv ha
      cases ho.points.unique h.counts hp
      have := (ho.usable (by rw [e]; exact hslot)).1
      rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hl this
  have small : ∀ {i}, i < c.off → i ≠ c.slot t := by intro i hi e; omega
  have halone : ∀ w, (c.core m s).alone w → w.root ≠ c.slot t := by
    rintro w (hw | ⟨q, hq, x, b, p, hs, rfl⟩)
    · exact small (h.rooted.alone w hw).1
    · exact way_ (h.tidy.fact (.inl hq) hs.root) hs.starts p
  have hway : ∀ w, (c.core m s).way w → w.root ≠ c.slot t := by
    rintro w (hw | ⟨x, hx, v, a, hv, ha, hp⟩) e
    · exact small (h.rooted.way w hw).1 e
    · obtain ⟨w', ho⟩ := h.opens x v a hx hv ha
      cases ho.points.unique h.counts hp
      have := (ho.usable (by rw [e]; exact hslot)).1
      rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hl this
  have var : ∀ i, (c.core m s).isVar i → i ≠ c.slot t := by
    rintro i (hi | ⟨_, hi⟩) rfl
    · exact small hi.1 rfl
    · simp only [Site.slot, Nat.add_sub_cancel_left] at hi; exact hl hi
  refine ⟨fun i hi hn => by rw [setLoc_other (small hi)]; exact hn, fun i hi _ => setLoc_other (var i hi), fun i hi => by rw [setLoc_other (var i hi)], fun i u hi _ hu hd => ⟨u, by rw [setLoc_other (var i hi)]; exact hu, hd⟩,
    fun i u hi _ hu hd => ⟨u, by rw [setLoc_other (var i hi)]; exact hu, hd⟩, ?_, ?_, ?_, ?_⟩
  · rintro w e u hw ⟨l, ha⟩
    refine ⟨l, there ?_ ha⟩
    rcases hw with hw | ⟨x, v, u, _, _, _, hs⟩ | ⟨x, v, hx, _, _, rfl, _⟩
    · exact small (h.rooted.still w hw).1
    · intro e
      have := (hs.usable (by rw [e]; exact hslot)).1
      rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hl this
    · exact fun e => hl (slot_inj e ▸ hx.1)
  · intro w l u hw hf hu hd ht
    refine ⟨follow_refs hf fun q r b e hb => ⟨?_, fun h => h⟩, u, (there (hway w hw) ⟨follow_weaken hf, hu⟩).2, hd, ht⟩
    obtain ⟨l', hl'⟩ := hb; exact ⟨l', there (hway w hw) hl'⟩
  · intro w hw hs
    refine Sole.keep (id := w.root) (p := w.path) hs fun q r b e hb h' => ⟨?_, h'⟩
    obtain ⟨l', hl'⟩ := hb; exact ⟨l', there (halone w hw) hl'⟩
  · rintro w t' hw ⟨l, hl'⟩
    refine ⟨l, there ?_ hl'⟩
    rcases hw with hw | ⟨f, hf, before, _, _, x, b, p, hs, rfl⟩
    · exact small (h.rooted.tag w hw).1
    · exact way_ (h.tidy.fact (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩)) hs.root) hs.starts p

/-- **A variable gets a new value.** -/
theorem Inv.assign {given : Nat → Nat} (h : Inv c given m s) {t : Nat} {v : V} {loans : List Loan} (ht : t < c.width) (hlive : t ∉ s.live) (hstale : t ∉ s.stale)
    (hloans : ∀ l ∈ s.loans, l.1 ≠ t) (hnew : New c m s t v loans) (hcount : ∀ a, given a = extra a + if (c.var t).kind = .owned then occ a v else 0) :
    Inv c extra (m.setLoc (c.slot t) (some v)) (s.with' t loans) := by
  have hresp := setLoc_respects h.toInv₀ hlive (some v)
  have hcounts : Counts c (m.setLoc (c.slot t) (some v)) extra := by
    refine ⟨h.counts.fresh, fun a => ?_, h.counts.data⟩
    have hc := h.counts.count a
    have hg := hcount a
    show m.count a = _
    by_cases hk : (c.var t).kind = .owned
    · have := owners_loc (v := some v) (Ctx.isRoot_own ht hk) (rfl : m.loc (c.slot t) = _) a
      have h0 : ((m.loc (c.slot t)).map (occ a)).getD 0 = 0 := by
        cases hu : m.loc (c.slot t) with
        | none => rfl
        | some u =>
          cases hcn : c.counted (c.var t).ty with
          | true => rw [h.dead t ht (by simp [Context.isOwner, hk, hcn]) hlive] at hu; cases hu
          | false => exact (isBits_spec (h.allBits t u ht (not_pointer hk) hcn hu)).2 a
      simp only [Option.map_some, Option.getD_some] at this
      rw [if_pos hk] at hg
      omega
    · rw [owners_loc_other (fun hr => hk (Ctx.isRoot_slot hr)), if_neg hk] at *
      omega
  have hi := h.toInv₀.keep hresp hcounts
  have hne : ∀ {x}, Usable s x → x ≠ t := fun hx e => hlive (e ▸ hx.1)
  have hloc : (m.setLoc (c.slot t) (some v)).loc (c.slot t) = some v := setLoc_same
  have hus : ∀ {x}, Usable (s.with' t loans) x ↔ x = t ∨ Usable s x := usable_with hstale
  -- The new addresses, and what they lead to.
  have opens : ∀ a ∈ v.addrs, ∃ w, NewOpen c m s loans a w ∧ Points c (m.setLoc (c.slot t) (some v)) w a := by
    intro a ha
    obtain ⟨w, ho⟩ := hnew.opens a ha
    refine ⟨w, ho, ho.points.1, ?_⟩
    have := ho.points.2
    refine follow_refs this fun q r b e hb => ⟨?_, fun h => h⟩
    obtain ⟨l, hl⟩ := hb
    refine ⟨l, hl.keep (fun base => base ≠ .var (c.slot t)) ?_ (fun _ _ _ _ => nofun) ?_⟩
    · intro base u hb hu
      cases base with
      | var j => simpa [Mem.content, Mem.setLoc, show j ≠ c.slot t from fun e => hb (by rw [e])] using hu
      | obj j => exact hu
    · intro e
      have e : w.root = c.slot t := by simpa [home] using e
      have := (ho.usable (by rw [e]; simp [Site.slot])).1
      rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hlive this
  have back : ∀ {a w}, a ∈ v.addrs → Points c (m.setLoc (c.slot t) (some v)) w a → NewOpen c m s loans a w := by
    intro a w ha hp
    obtain ⟨w', ho, hp'⟩ := opens a ha
    cases hp'.unique hcounts hp; exact ho
  have has : ∀ {w}, Has c (m.setLoc (c.slot t) (some v)) t w → ∃ a ∈ v.addrs, NewOpen c m s loans a w := by
    rintro w ⟨u, a, hu, ha, hp⟩
    rw [hloc] at hu; cases hu
    exact ⟨a, ha, back ha hp⟩
  have fact : ∀ {q before}, IsFact c (m.setLoc (c.slot t) (some v)) s q before → IsFact c m s q before := fun hq => hresp.fact h.toInv₀ hcounts hq
  have facts : ∀ {q before}, IsFact c m s q before → ∀ {x b p}, Spot c (m.setLoc (c.slot t) (some v)) ⟨q.root, before⟩ x b p →
      Usable s x ∧ Spot c m ⟨q.root, before⟩ x b p := fun hq _ _ _ hs => ⟨h.tidy.fact hq.mem hs.root, (hresp.spot h.toInv₀ hcounts hq).mp hs⟩
  refine ⟨⟨hcounts, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hi.around, hi.rooted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi.outerBits, ?_⟩, ?_, ?_⟩
  · intro x l z hx hl hz
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨l', hl', e⟩ := List.mem_map.mp hl
      cases e; exact hus.mpr (.inr (hnew.roots l hl' z hz))
    · refine hus.mpr (.inr (h.tidy.linked x l z ?_ hl hz))
      exact (hus.mp hx).resolve_left (hloans _ hl)
  · intro q hq j hj; exact hus.mpr (.inr (h.tidy.valid q hq j hj))
  · intro id hid
    rcases List.mem_cons.mp hid with rfl | hid
    · exact ht
    · exact h.bound id hid
  · intro id hid
    rcases List.mem_cons.mp hid with rfl | hid
    · exact ⟨v, hloc⟩
    · exact hi.some_ id hid
  · intro id u hid hp hcn hu
    rcases List.mem_cons.mp hid with rfl | hid
    · rw [hloc] at hu; cases hu; exact hnew.bits hp hcn
    · exact hi.bits id u hid hp hcn hu
  · intro id hid hp
    rcases hus.mp hid with rfl | hid
    · obtain ⟨b, k, f, rfl⟩ := hnew.pointer hp; exact ⟨b, k, f, hloc⟩
    · exact hi.pointer id hid hp
  · intro id u hid hp hu
    rcases hus.mp hid with rfl | hid
    · rw [hloc] at hu; cases hu
      exact (hnew.data hp).imp (fun h => h) fun ⟨p, hp⟩ => ⟨p, List.mem_append_left _ (List.mem_map.mpr ⟨_, hp, rfl⟩)⟩
    · exact (hi.data id u hid hp hu).imp (fun h => h) fun ⟨p, hp⟩ => ⟨p, List.mem_append_right _ hp⟩
  · -- opens
    intro id u a hid hu ha
    rcases hus.mp hid with rfl | hid
    · rw [hloc] at hu; cases hu
      obtain ⟨w, ho, hp⟩ := opens a ha
      obtain ⟨x, hx, hd, htg⟩ := ho.content
      have hroot : w.root ≠ c.slot id := by
        intro e
        have := (ho.usable (by rw [e]; simp [Site.slot])).1
        rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hlive this
      refine ⟨w, hp, fun hr => hus.mpr (.inr (ho.usable hr)), ⟨x, ?_, hd, htg⟩, fun r hr => ho.data r (by rwa [setLoc_other hroot] at hr), ho.var, ho.bits, ho.free⟩
      refine (At.keep (m := m) (m' := m.setLoc (c.slot id) (some v)) (fun base => base ≠ .var (c.slot id)) ?_ (fun _ _ _ _ => nofun) (by simpa [home] using hroot)
        ⟨follow_weaken ho.points.2, hx⟩).2
      intro base u hb hu
      cases base with
      | var j => simpa [Mem.content, Mem.setLoc, show j ≠ c.slot id from fun e => hb (by rw [e])] using hu
      | obj j => exact hu
    · obtain ⟨w, ho⟩ := hi.opens id u a hid hu ha
      exact ⟨w, ho.points, fun hr => hus.mpr (.inr (ho.usable hr)), ho.content, ho.data, ho.var, ho.bits, ho.free⟩
  · -- own
    intro x w y hx hy hh hk
    rcases hus.mp hx with rfl | hx'
    · obtain ⟨a, ha, ho⟩ := has hh
      rcases hus.mp hy with rfl | hy
      · refine .inl (sep_roots fun e => ?_)
        have e : w.root = c.slot y := e
        have := (ho.usable (by rw [e]; simp [Site.slot])).1
        rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hlive this
      · exact (ho.own y hy hk).from hloans
    · rcases hus.mp hy with rfl | hy
      · refine .inl (sep_roots fun e => ?_)
        have e : w.root = c.slot y := e
        obtain ⟨u, a, hu, ha, hp⟩ := hh
        obtain ⟨w', ho⟩ := hi.opens x u a hx' hu ha
        cases ho.points.unique hcounts hp
        have := (ho.usable (by rw [e]; simp [Site.slot])).1
        rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hlive this
      · exact (hi.own x w y hx' hy hh hk).with'
  · -- pairs
    intro x w y b hx hy hn hh hb
    have new : ∀ {y b w}, Usable s y → Has c (m.setLoc (c.slot t) (some v)) y b → Has c (m.setLoc (c.slot t) (some v)) t w →
        From (s.with' t loans) true t w y (c.isPointer y) b ∧ (b.le w ∨ Sep w b) := by
      intro y b w hy hb hh
      obtain ⟨a, ha, ho⟩ := has hh
      have hb := (hresp.has h.toInv₀ hcounts hy).mp hb
      exact ⟨(ho.has y b hy hb).from hloans, ho.others.way b (.inr ⟨y, hy, hb⟩)⟩
    rcases hus.mp hx with rfl | hx'
    · rcases hus.mp hy with rfl | hy
      · exact absurd rfl hn
      · exact .inl (new hy hb hh).1
    · rcases hus.mp hy with rfl | hy
      · obtain ⟨h₁, h₂⟩ := new hx' hh hb
        rcases h₂ with h₂ | h₂
        · exact .inr ⟨h₁, h₂⟩
        · exact .inl (.inl h₂.symm)
      · exact (hi.pairs x w y b hx' hy hn hh hb).imp (fun h => h.with') fun h => ⟨h.1.with', h.2⟩
  · -- self
    intro x u hx hu
    rcases hus.mp hx with rfl | hx
    · rw [hloc] at hu; cases hu
      refine hnew.self.imp_of_mem fun ha ha' hs w w' hw hw' => hs w w' ?_ ?_
      · exact (back ha hw).points
      · exact (back ha' hw').points
    · exact hi.self x u hx hu
  · -- sources
    intro x u u' hx hu hu'
    rcases hus.mp hx with rfl | hx'
    · rw [hloc] at hu; cases hu
      refine (hnew.sources u' hu').imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs.root, fun hr => hus.mpr (.inr (hs.usable hr)), ?_, ?_, ?_, ?_, ?_, hs.outer⟩
      · obtain ⟨l, hl⟩ := hs.holds
        refine ⟨l, hl.keep (fun base => base ≠ .var (c.slot x)) ?_ (fun _ _ _ _ => nofun) ?_⟩
        · intro base u hb hu
          cases base with
          | var j => simpa [Mem.content, Mem.setLoc, show j ≠ c.slot x from fun e => hb (by rw [e])] using hu
          | obj j => exact hu
        · intro e
          have e : w.root = c.slot x := by simpa [home] using e
          have := (hs.usable (by rw [e]; simp [Site.slot])).1
          rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hlive this
      · intro y hy hk
        rcases hus.mp hy with rfl | hy
        · refine .inl (sep_roots fun e => ?_)
          have e : w.root = c.slot y := e
          have := (hs.usable (by rw [e]; simp [Site.slot])).1
          rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hlive this
        · exact (hs.own y hy hk).from hloans
      · intro y b hy hn hb
        have hy := (hus.mp hy).resolve_left hn
        exact (hs.others y b hy ((hresp.has h.toInv₀ hcounts hy).mp hb)).from hloans
      · intro b hb
        obtain ⟨a, ha, ho⟩ := has hb
        exact hs.self a ha b ho.points
      · rintro a (ha | ⟨q, hq, y, b, p, hsp, rfl⟩)
        · exact hs.alone a (.inl ha)
        · exact hs.alone _ (.inr ⟨q, hq, y, b, p, (facts (.inl ⟨hq, rfl⟩) hsp).2, rfl⟩)
    · have hu₀ : m.loc (c.slot x) = some u := by rwa [setLoc_other (fun e => hne hx' (slot_inj e))] at hu
      refine (hnew.seen x u u' hx' hu₀ hu').imp (fun h => h) fun ⟨w, hs, hsep⟩ => ?_
      have hs' := hresp.source h.toInv₀ hcounts hx' hu₀ hu' hs
      refine ⟨w, hs'.root, fun hr => hus.mpr (.inr (hs'.usable hr)), hs'.holds, ?_, ?_, hs'.self, hs'.alone, hs'.outer⟩
      · intro y hy hk
        rcases hus.mp hy with rfl | hy
        · refine .inl (sep_roots fun e => ?_)
          have e : w.root = c.slot y := e
          have := (hs.usable (by rw [e]; simp [Site.slot])).1
          rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hlive this
        · exact (hs'.own y hy hk).with'
      · intro y b hy hn hb
        rcases hus.mp hy with rfl | hy
        · obtain ⟨a, ha, ho⟩ := has hb
          exact .inl (hsep a ha b ho.points).symm
        · exact (hs'.others y b hy hn hb).with'
  · exact hi.alone
  · exact hi.cases
  · -- apt
    intro q before hq x b p hs y b' hy hn hb hle
    rcases hus.mp hy with rfl | hy
    · have hq₁ := fact hq
      obtain ⟨hx, hs₀⟩ := facts hq₁ hs
      obtain ⟨a, ha, ho⟩ := has hb
      exfalso
      rcases hq₁ with ⟨hq₂, rfl⟩ | ⟨hq₂, hbf, hreal⟩
      · exact ho.others.facts _ (.inl (.inr ⟨q, hq₂, x, b, p, hs₀, rfl⟩)) hle
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq₂
        exact ho.others.facts _ (.inr (.inr ⟨f, hf, before, hbf, hreal, x, b, p, hs₀, rfl⟩)) hle
    · exact (hi.apt q before hq x b p hs y b' hy hn hb hle).imp (fun h => h) fun h => h.with'
  · -- numbers
    intro q before hq j hj x w hx hh
    rcases hus.mp hx with rfl | hx
    · obtain ⟨a, ha, ho⟩ := has hh
      intro e
      have hq := fact hq
      have hjs := h.tidy.valid q hq.mem j (by simp [Place.mentions, Place.isIndexedBy, hq.prefix.subset hj])
      by_cases hk : (c.var j).kind = .owned
      · obtain ⟨u, hu⟩ := h.some_ j hjs.1
        have := ho.others.still ⟨c.slot j, []⟩ (.inr ⟨j, u, hjs, hk, hu, rfl, .inr ⟨q, before, hq, hj⟩⟩)
        exact this.2 ⟨e.symm, List.nil_prefix⟩
      · have := ho.points.1; rw [e] at this; exact hk (Ctx.isRoot_slot this)
    · exact hi.numbers q before hq j hj x w hx hh
  · -- given
    intro x w hx hp hh
    rcases hus.mp hx with rfl | hx
    · obtain ⟨a, ha, ho⟩ := has hh
      exact hnew.given hp a ha w ho.points
    · exact hi.given x w hx hp hh
  · -- dead
    intro id hid ho hl
    have : id ≠ t := fun e => hl (by simp [State.with', e])
    rw [setLoc_other (fun e => this (slot_inj e))]
    exact h.dead id hid ho fun h' => hl (List.mem_cons_of_mem _ h')
  · intro id u hid hp hcn hu
    by_cases e : id = t
    · subst e; rw [hloc] at hu; cases hu; exact hnew.bits hp hcn
    · rw [setLoc_other (fun e' => e (slot_inj e'))] at hu; exact h.allBits id u hid hp hcn hu

end Mir
