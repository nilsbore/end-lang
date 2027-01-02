import Mir.Values

/-!
A function that changes something moves to another variable, with everything that it can change.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat} {ls : List Loan}

/-- What comes from a variable comes from its loans. -/
theorem From.of_loans {f f' g : Bool} {x y : Nat} {w b : Way} (h : From s f x w y g b) (hf : f' = true → f = true) :
    Via s ((s.loans.filter (·.1 = x)).map (·.2)) f' w y g b := by
  have mem : ∀ {l}, (x, l) ∈ s.loans → l ∈ (s.loans.filter (·.1 = x)).map (·.2) := fun {l} hl => List.mem_map.mpr ⟨(x, l), List.mem_filter.mpr ⟨hl, by simp⟩, rfl⟩
  rcases h with h | ⟨hle, z, k, p, h₁, h₂, h₃, h₄⟩
  · exact .inl h
  · refine .inr ⟨hle, ?_⟩
    cases h₁ with
    | refl => exact .inl ⟨k, p, mem h₂, fun h => h₃ (hf h), fun hg => (h₄ hg).imp fun q ⟨h₅, h₆, h₇⟩ => ⟨h₅, h₆, fun hk => h₇ hk rfl⟩⟩
    | @step _ l x' _ hl hx' hstar => exact .inr ⟨l, mem hl, x', z, k, p, hx', hstar, h₂, fun h => h₃ (hf h), fun hg => (h₄ hg).imp fun q ⟨h₅, h₆, _⟩ => ⟨h₅, h₆⟩⟩

/-- Taking the value out of a variable changes nothing about a new value. -/
theorem New.unset (h : Inv₀ c extra m s) {g : Nat} (hg : g ∉ s.live) {extra' : Nat → Nat} (hcounts : Counts c (m.setLoc (c.slot g) none) extra') {t : Nat} {v : V}
    (hn : New c m s t v ls) : New c (m.setLoc (c.slot g) none) s t v ls := by
  have hresp := setLoc_respects h hg none
  have hslot : c.off ≤ c.slot g := by simp [Site.slot]
  have there : ∀ {i p l u}, i ≠ c.slot g → At m (home i) p l u → At (m.setLoc (c.slot g) none) (home i) p l u := by
    intro i p l u hi ha
    refine ha.keep (fun base => base ≠ .var (c.slot g)) ?_ (fun _ _ _ _ => nofun) (by simpa [home] using hi)
    intro base u hb hu
    cases base with
    | var j => simpa [Mem.content, Mem.setLoc, show j ≠ c.slot g from fun e => hb (by rw [e])] using hu
    | obj j => exact hu
  have back : ∀ {i p u}, Holds (m.setLoc (c.slot g) none) (home i) p u → Holds m (home i) p u := by
    rintro i p u ⟨l, hl⟩
    refine ⟨l, hl.more fun base v hb => ?_⟩
    cases base with
    | var j =>
      by_cases hj : j = c.slot g
      · subst hj; simp [Mem.content, setLoc_same] at hb
      · simpa [Mem.content, Mem.setLoc, hj] using hb
    | obj j => exact hb
  have away : ∀ {w : Way}, (c.off ≤ w.root → Usable s (w.root - c.off)) → w.root ≠ c.slot g := by
    intro w hu e
    have := (hu (by rw [e]; exact hslot)).1
    rw [e] at this; simp only [Site.slot, Nat.add_sub_cancel_left] at this; exact hg this
  have points : ∀ {w a}, w.root ≠ c.slot g → Points c m w a → Points c (m.setLoc (c.slot g) none) w a := by
    intro w a hw hp
    refine ⟨hp.1, follow_refs hp.2 fun q r b e hb => ⟨?_, fun h => h⟩⟩
    obtain ⟨l, hl⟩ := hb; exact ⟨l, there hw hl⟩
  have opens : ∀ a ∈ v.addrs, ∃ w, NewOpen c m s ls a w ∧ Points c (m.setLoc (c.slot g) none) w a := by
    intro a ha
    obtain ⟨w, ho⟩ := hn.opens a ha
    exact ⟨w, ho, points (away ho.usable) ho.points⟩
  have pback : ∀ {a w}, a ∈ v.addrs → Points c (m.setLoc (c.slot g) none) w a → Points c m w a := by
    intro a w ha hp
    obtain ⟨w', ho, hp'⟩ := opens a ha
    cases hp'.unique hcounts hp; exact ho.points
  have alone_ : ∀ {a}, IsAlone c (m.setLoc (c.slot g) none) s a → IsAlone c m s a := fun ⟨q, hq, x, b, p, hs, e⟩ =>
    ⟨q, hq, x, b, p, (hresp.spot h hcounts (.inl ⟨hq, rfl⟩)).mp hs, e⟩
  have loc_ : ∀ {x u}, Usable s x → (m.setLoc (c.slot g) none).loc (c.slot x) = some u → m.loc (c.slot x) = some u := by
    intro x u hx hu
    rwa [setLoc_other fun e => hg (by have := slot_inj e; subst this; exact hx.1)] at hu
  refine ⟨hn.pointer, hn.data, hn.bits, hn.roots, fun a ha => ?_, ?_, fun u hu => ?_, fun x u u' hx hu hu' => ?_, fun hp a ha w hw => hn.given hp a ha w (pback ha hw)⟩
  · obtain ⟨w, ho, hp⟩ := opens a ha
    obtain ⟨u, hu, hd, ht⟩ := ho.content
    have haw := away ho.usable
    refine ⟨w, ⟨hp, ho.usable, ⟨u, (there haw ⟨follow_weaken ho.points.2, hu⟩).2, hd, ht⟩, fun r hr => ho.data r (by rwa [setLoc_other haw] at hr), ho.var, ho.bits, ho.free⟩, ?_,
      ho.own, fun y b hy hb => ho.has y b hy ((hresp.has h hcounts hy).mp hb)⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro a' ((ha' | ha') | (ha' | ⟨f, hf, before, hb, hreal, x, b, p, hs, rfl⟩))
      · exact ho.free.facts a' (.inl ha')
      · exact ho.others.facts a' (.inl (.inr (alone_ ha')))
      · exact ho.free.facts a' (.inr ha')
      · have hreal := hresp.real h hcounts (List.mem_map.mpr ⟨f, hf, rfl⟩) hb hreal
        exact ho.others.facts _ (.inr (.inr ⟨f, hf, before, hb, hreal, x, b, p, (hresp.spot h hcounts (.inr ⟨List.mem_map.mpr ⟨f, hf, rfl⟩, hb, hreal⟩)).mp hs, rfl⟩))
    · rintro a' (ha' | ⟨x, r, hx, hk, hr, rfl, hw⟩)
      · exact ho.free.still a' ha'
      · exact ho.others.still _ (.inr (⟨x, r, hx, hk, loc_ hx hr, rfl, hw.imp (fun h => h) fun ⟨q, before, hq, hj⟩ => ⟨q, before, hresp.fact h hcounts hq, hj⟩⟩))
    · rintro a' (ha' | ⟨x, hx, hh⟩)
      · exact ho.free.way a' ha'
      · exact ho.others.way a' (.inr ⟨x, hx, (hresp.has h hcounts hx).mp hh⟩)
  · exact hn.self.imp_of_mem fun ha ha' hs w w' hw hw' => hs w w' (pback ha hw) (pback ha' hw')
  · refine (hn.sources u hu).imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs.root, hs.usable, ?_, hs.own, fun y b hy hb => hs.others y b hy ((hresp.has h hcounts hy).mp hb),
      fun a ha b hb => hs.self a ha b (pback ha hb), fun a ha => hs.alone a (ha.imp (fun h => h) alone_), hs.outer⟩
    obtain ⟨l, hl⟩ := hs.holds; exact ⟨l, there (away hs.usable) hl⟩
  · have hu := loc_ hx hu
    exact (hn.seen x u u' hx hu hu').imp (fun h => h) fun ⟨w, hs, hsep⟩ => ⟨w, hresp.source h hcounts hx hu hu' hs, fun a ha b hb => hsep a ha b (pback ha hb)⟩

/-- To move a value, also if that is a function which changes something. -/
theorem move_sound (h : Inv c extra m s) {t id : Nat} {ty : Nat} {n : Int} (hkt : (c.var t).kind = .owned ∨ (c.var t).kind = .borrowed ∧ c.counted (c.var t).ty = false)
    (hc : Mir.operand c s (.move id) = .ok (s', ty, ls)) : ValueSound c extra m s' t ls (m.operand c n (.move id)) := by
  obtain ⟨ty', h₁, h₂⟩ := ok_bind hc
  obtain ⟨hk, h₂⟩ := ok_if h₂
  have hk : (c.var id).kind = .owned := by simpa using hk
  obtain ⟨_, _, h₂⟩ := ok_bind h₂
  obtain ⟨_, hnl, h₂⟩ := ok_bind h₂
  have hnl := ok_unless hnl
  obtain ⟨s₁, h₃, h₄⟩ := ok_bind h₂
  have h₄ := ok_pure h₄
  simp only [Prod.mk.injEq] at h₄
  obtain ⟨rfl, rfl, rfl⟩ := h₄
  obtain ⟨h₅, hq₁, h₆⟩ := use_ok h₃
  have hI₁ := h.less h₅
  have hu₁ := h₆ id (by simp [Place.mentions])
  obtain ⟨v, hv⟩ := hI₁.some_ id hu₁.1
  have hnp : c.isPointer t = false := by rcases hkt with hk | ⟨hk, _⟩ <;> simp [Context.isPointer, hk]
  refine ⟨fun e he => by simp [Mem.operand, hv, pure, Except.pure] at he, fun m' v' he => ?_⟩
  simp only [Mem.operand, hv] at he
  cases run_pure he
  have hIg := hI₁.gone hu₁.1 hk hv
  refine ⟨rfl, _, hIg, fun hbits => ⟨fun a => ?_, fun s₀ h₀ hroots => ?_⟩⟩
  · rcases hkt with hk | ⟨hk, hcn⟩
    · simp [hk]
    · simp [hk, (isBits_spec (hbits hnp hcn)).2 a]
  · -- Everything is true while the variable still has its value, and does not mention it.
    have hw₀ := (gone_weaker (c := c) s₁ id)
    have hng : id ∉ s₀.live := fun h' => gone_live (h₀.live id h') rfl
    have hfew : ∀ l ∈ s₀.loans, l ∈ s₁.loans := fun l hl => invalidate_loans _ _ _ _ (of_filter (h₀.fewer l hl))
    have hs₀ : Less c (Mir.gone c s₁ id) s₀ := h₀
    have hsmall : Weaker₀ s₁ s₀ := ⟨fun x hx => hw₀.live x (h₀.live x hx), fun x hx => hw₀.usable x (h₀.usable x hx), fun x l hx hl => h₀.loans x l hx (hw₀.loans x l (h₀.usable x hx) hl),
      fun x hx => hw₀.alone x (h₀.alone x hx), fun x hx => hw₀.cases x (h₀.cases x hx)⟩
    have hI₀ := hI₁.toInv₀.weaken hsmall (h₀.tidy hIg.tidy)
    refine New.unset hI₀ hng (hIg.less h₀).counts ?_
    -- What came from it cannot be used any more.
    have ended : ∀ {y f g b b'}, Usable s₁ y → From s₁ f y b' id g b → Sep b' b := fun hy hf => hf.whole hI₁.tidy.linked hy hq₁ (.inl rfl) rfl rfl
    have via : ∀ {f g : Bool} {w b : Way} {y : Nat}, Via s₁ ((s₁.loans.filter (·.1 = id)).map (·.2)) f w y g b → Via s₀ ((s₁.loans.filter (·.1 = id)).map (·.2)) f w y g b := by
      intro f g w b y hvia
      refine hvia.imp (fun h => h) fun ⟨h₀', h'⟩ => ⟨h₀', h'.imp (fun h => h) ?_⟩
      rintro ⟨l, h₁, x, z, k, p, h₂, h₃, h₄, h₅⟩
      obtain ⟨h₆, h₇⟩ := h₃.weaken hsmall (h₀.tidy hIg.tidy).linked (hroots l h₁ x h₂)
      exact ⟨l, h₁, x, z, k, p, h₂, h₆, hsmall.loans _ _ h₇ h₄, h₅⟩
    have hne : ∀ {y}, Usable s₀ y → y ≠ id := fun hy e => hng (e ▸ hy.1)
    have own_usable : ∀ {f : Bool} {w : Way}, c.isRoot w.root → (∀ y, Usable s₁ y → (c.var y).kind = .owned → From s₁ f id w y true ⟨c.slot y, []⟩) →
        (c.off ≤ w.root → Usable s₁ (w.root - c.off)) → c.off ≤ w.root → Usable s₀ (w.root - c.off) := fun hr hown hus ho =>
      (via ((hown _ (hus ho) (root_kind hr ho)).of_loans (f' := false) (by nofun))).usable (slot_sub ho) (h₀.tidy hIg.tidy) hroots
    refine ⟨fun h => (by rw [hnp] at h; cases h), fun _ => ?_, hbits, hroots, fun a ha => ?_, hI₁.self id v hu₁ hv, fun u hu => ?_, fun x u u' hx hu hu' => ?_, fun h => by rw [hnp] at h; cases h⟩
    · refine (hI₁.data id v hu₁ (not_pointer hk) hv).imp (fun h => h.imp (fun h => h) fun h => ?_) fun ⟨p, hp⟩ => ⟨p, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hp, by simp⟩, rfl⟩⟩
      simp [h.1] at hnl
    · obtain ⟨w, ho, _⟩ := Open.again hI₁.toInv₀ hu₁ (not_pointer hk) hq₁ hv ha (loans := [⟨.at, ⟨some id, []⟩⟩]) (List.mem_singleton.mpr rfl) (by nofun)
      have hh : Has c m id w := ⟨v, a, hv, ha, ho.points⟩
      refine ⟨w, ⟨ho.points, own_usable ho.points.1 (fun y hy hky => hI₁.own id w y hu₁ hy hh hky) ho.usable, ho.content, ho.data, ho.var, ho.bits, ho.free⟩, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rintro a' ((ha' | ⟨q, hq, h'⟩) | (ha' | ⟨f, hf, h'⟩))
          · exact ho.free.facts a' (.inl ha')
          · exact ho.others.facts a' (.inl (.inr ⟨q, hsmall.alone q hq, h'⟩))
          · exact ho.free.facts a' (.inr ha')
          · exact ho.others.facts a' (.inr (.inr ⟨f, hsmall.cases f hf, h'⟩))
        · rintro a' (ha' | ⟨x, r, hx, hkx, hr, rfl, hw⟩)
          · exact ho.free.still a' ha'
          · exact ho.others.still _ (.inr ⟨x, r, hsmall.usable x hx, hkx, hr, rfl, hw.imp (fun h => h) fun ⟨q, before, hq, hj⟩ => ⟨q, before, hsmall.isFact hq, hj⟩⟩)
        · rintro a' (ha' | ⟨x, hx, hh'⟩)
          · exact ho.free.way a' ha'
          · exact ho.others.way a' (.inr ⟨x, hsmall.usable x hx, hh'⟩)
      · intro y hy hky; exact via ((hI₁.own id w y hu₁ (hsmall.usable y hy) hh hky).of_loans fun _ => rfl)
      · intro y b hy hb
        rcases hI₁.pairs id w y b hu₁ (hsmall.usable y hy) (Ne.symm (hne hy)) hh hb with h' | ⟨h', _⟩
        · exact via (h'.of_loans fun _ => rfl)
        · exact .inl (ended (hsmall.usable y hy) h').symm
    · have hu' : u ∈ sourcesOf c id v ∨ u = v ∧ (c.var t).kind = .borrowed := by
        rcases hkt with hkt | ⟨hkt, _⟩
        · left; simpa [sourcesOf, hkt, hk] using hu
        · simp only [sourcesOf, List.mem_append] at hu ⊢
          rcases hu with hu | hu
          · right; simp [hkt, hnp] at hu; exact ⟨hu, hkt⟩
          · exact .inl (.inr hu)
      rcases hu' with hu' | ⟨rfl, hb⟩
      · refine (hI₁.sources id v u hu₁ hv hu').imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs.root, own_usable hs.root hs.own hs.usable, hs.holds,
          fun y hy hky => via ((hs.own y (hsmall.usable y hy) hky).of_loans (by nofun)), fun y b hy hb => via ((hs.others y b (hsmall.usable y hy) (hne hy) hb).of_loans (by nofun)),
          fun a ha b hb => hs.self b ⟨v, a, hv, ha, hb⟩, fun a ha => hs.alone a (ha.imp (fun h => h) fun ⟨q, hq, h'⟩ => ⟨q, hsmall.alone q hq, h'⟩), hs.outer⟩
      · rcases hkt with hkt | ⟨_, hcn⟩
        · rw [hkt] at hb; cases hb
        · exact .inl (isBits_refs (hbits hnp hcn))
    · -- What others see does not come from here.
      refine (hI₁.sources x u u' (hsmall.usable x hx) hu hu').imp (fun h => h) fun ⟨w, hs⟩ => ⟨w, hs.weaken hsmall (h₀.tidy hIg.tidy).linked hx, fun a ha b hb => ?_⟩
      exact (ended (hsmall.usable x hx) (hs.others id b hu₁ (Ne.symm (hne hx)) ⟨v, a, hv, ha, hb⟩)).symm

end Mir
