import Mir.Result

/-!
A function returns: its variables are gone, and its caller has the result.
-/

namespace Mir
open V

variable {c d : Ctx} {m m' m₂ : Mem} {s s' s₁ : State} {extra given : Nat → Nat} {ls : List Loan}

/-- Two memories that only differ in variables from `top` on. -/
structure Below (top : Nat) (m m' : Mem) : Prop where
  loc : ∀ i, i < top → m'.loc i = m.loc i
  heap : m'.heap = m.heap

namespace Below

theorem symm {top : Nat} (h : Below top m m') : Below top m' m := ⟨fun i hi => (h.loc i hi).symm, h.heap.symm⟩
theorem count {top : Nat} (h : Below top m m') (a : Nat) : m'.count a = m.count a := by simp only [Mem.count, h.heap]

theorem content {top : Nat} (h : Below top m m') {base : Base} {v : V} (hb : ∀ i, base = .var i → i < top) (hv : m.content base = some v) : m'.content base = some v := by
  cases base with
  | var i => simp only [Mem.content] at hv ⊢; rw [h.loc i (hb i rfl)]; exact hv
  | obj a => simp only [Mem.content] at hv ⊢; rw [h.heap]; exact hv

theorem there₁ {top : Nat} (h : Below top m m') {i : Nat} {p : List Step} {l : Loc} {v : V} (hi : i < top) (hh : At m (home i) p l v) : At m' (home i) p l v :=
  hh.keep (fun base => ∀ i, base = .var i → i < top) (fun _ _ hb hv => h.content hb hv) (fun _ _ _ _ _ => nofun) (fun j hj => by cases hj; exact hi)

theorem there {top : Nat} (h : Below top m m') {i : Nat} {p : List Step} {l : Loc} {v : V} (hi : i < top) : At m' (home i) p l v ↔ At m (home i) p l v :=
  ⟨h.symm.there₁ hi, h.there₁ hi⟩

theorem follow {top : Nat} (h : Below top m m') {i : Nat} {p : List Step} {l : Loc} (hi : i < top) (hf : m.follow true (home i) p = .ok l) : m'.follow true (home i) p = .ok l :=
  follow_refs hf fun q r b e ⟨l', hl'⟩ => ⟨⟨l', h.there₁ hi hl'⟩, fun hc => by rw [h.count]; exact hc⟩

theorem respects {top : Nat} (h : Below top m m') {I : Interest} {isRoot : Nat → Prop} (hI : I.On isRoot) (hr : I.Rooted top) : Respects I m m' :=
  respects_enter hI h.loc h.there h.follow h.count hr

end Below

theorem leave_below (site : Site) (m : Mem) : Below site.off m (m.leave site) :=
  ⟨fun i hi => by simp only [Mem.leave]; rw [if_neg (by omega)], rfl⟩

/-- A pointer that leads to what the caller has cannot come from a variable. -/
theorem comes_ok {fuel x z : Nat} (h : comesFromCaller c s fuel x = true) (hz : Star s x z) : c.isPointer z = true ∧ ∀ l, (z, l) ∈ s.loans → ∀ y, l.place.root = some y → c.isPointer y = true := by
  have parts : ∀ {fuel x}, comesFromCaller c s fuel x = true → c.isPointer x = true ∧ ∀ l, (x, l) ∈ s.loans → ∀ y, l.place.root = some y → ∃ fuel, comesFromCaller c s fuel y = true := by
    intro fuel x h
    cases fuel with
    | zero => simp [comesFromCaller] at h
    | succ fuel =>
      simp only [comesFromCaller, Bool.and_eq_true, List.all_eq_true] at h
      refine ⟨h.1, fun l hl y hy => ⟨fuel, ?_⟩⟩
      have := h.2 (x, l) hl
      simpa [hy] using this
  induction hz generalizing fuel with
  | refl => exact ⟨(parts h).1, fun l hl y hy => by obtain ⟨_, h'⟩ := (parts h).2 l hl y hy; exact (parts h').1⟩
  | step hl hy _ ih => obtain ⟨_, h'⟩ := (parts h).2 _ hl _ hy; exact ih h'

theorem comes_below (h : Inv₀ d extra m s) {fuel x : Nat} (hx : Usable s x) (hc : comesFromCaller d s fuel x = true) {w : Way} (hw : Has d m x w) : w.root < d.off := by
  refine Nat.lt_of_not_le fun hr => ?_
  obtain ⟨v, a, hv, ha, hp⟩ := hw
  obtain ⟨w', ho⟩ := h.opens x v a hx hv ha
  cases ho.points.unique h.counts hp
  have hk := root_kind hp.1 hr
  have hle : (⟨d.slot (w.root - d.off), []⟩ : Way).le w := ⟨slot_sub hr, List.nil_prefix⟩
  rcases h.own x w _ hx (ho.usable hr) ⟨v, a, hv, ha, hp⟩ hk with hs | ⟨_, z, k, p, hz, hl, _⟩
  · exact hs.2 hle
  · have := (comes_ok hc hz).2 _ hl _ rfl
    rw [not_pointer hk] at this; cases this

/-- What the checker makes sure of when a function returns. -/
structure AtEnd (d : Ctx) (s : State) (fuel : Nat) : Prop where
  usable : Usable s d.function.result
  only : ∀ id ∈ s.live, id = d.function.result ∨ d.isOwner id = false
  data : d.function.signature.givesMut = false → s.carries ⟨some d.function.result, []⟩ = false ∧ (d.var d.function.result).isLent = false
  caller : d.function.signature.givesMut = true → comesFromCaller d s fuel d.function.result = true

theorem return_ok {f : Context} {last : Option Op} {next : List (Nat × State)} (h : ending f s last .return = .ok next) :
    Usable s f.function.result ∧ (∀ id ∈ s.live, id = f.function.result ∨ f.isOwner id = false) ∧
      (f.function.signature.givesMut = false → s.carries ⟨some f.function.result, []⟩ = false ∧ (f.var f.function.result).isLent = false) ∧
      (f.function.signature.givesMut = true → comesFromCaller f s (s.live.length + 2) f.function.result = true) := by
  simp only [ending] at h
  obtain ⟨_, h₁, h⟩ := ok_bind h
  have h₁ := ok_unless h₁
  simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at h₁
  have hu : Usable s f.function.result := ⟨h₁.1, by simpa using h₁.2⟩
  cases hg : f.function.signature.givesMut with
  | true =>
    simp only [hg, if_true] at h
    obtain ⟨_, h₂, h⟩ := ok_bind h
    obtain ⟨_, h₃, _⟩ := ok_bind h
    exact ⟨hu, fun id hid => by simpa using ok_unless (ok_forAll h₃ id hid), nofun, fun _ => ok_unless h₂⟩
  | false =>
    simp only [hg, Bool.false_eq_true, if_false] at h
    obtain ⟨_, h₂, h⟩ := ok_bind h
    obtain ⟨_, h₃, _⟩ := ok_bind h
    exact ⟨hu, fun id hid => by simpa using ok_unless (ok_forAll h₃ id hid), fun _ => by simpa using ok_unless h₂, nofun⟩

theorem sum_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) : sum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih fun i hi => h i (by omega), h n (by omega)]

theorem sum_one {n i : Nat} {f : Nat → Nat} (hi : i < n) (h : ∀ j, j < n → j ≠ i → f j = 0) : sum n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases e : i = n
    · subst e; rw [sum_zero fun j hj => h j (by omega) (by omega)]; omega
    · rw [ih (by omega) fun j hj hne => h j (by omega) hne, h n (by omega) (fun h' => e h'.symm)]; omega

theorem bits_occ {v : V} (h : v.isBits = true) (a : Nat) : occ a v = 0 := by
  rw [← occ_refs, isBits_refs h]; rfl

/-- At the end, the result is the only owner among the variables of a function. -/
theorem owners_end (h : Inv d extra m s) (hr : d.function.result < d.width) (hends : ∀ id ∈ s.live, id = d.function.result ∨ d.isOwner id = false) {v : V}
    (hv : m.loc (d.slot d.function.result) = some v) (a : Nat) :
    (sum d.width fun i => ownersIn d m a (d.off + i)) = if (d.var d.function.result).kind = .owned then occ a v else 0 := by
  rw [sum_one hr]
  · show ownersIn d m a (d.slot _) = _
    unfold ownersIn; simp only [Ctx.isRoot_slot_iff hr, hv]; rfl
  · intro j hj hne
    show ownersIn d m a (d.slot j) = 0
    unfold ownersIn
    simp only [Ctx.isRoot_slot_iff hj]
    split
    · rename_i hk
      cases hl : m.loc (d.slot j) with
      | none => rfl
      | some u =>
        cases ho : d.isOwner j with
        | true =>
          by_cases hlive : j ∈ s.live
          · rcases hends j hlive with h' | h'
            · exact absurd h' hne
            · rw [ho] at h'; cases h'
          · rw [h.dead j hj ho hlive] at hl; cases hl
        | false =>
          have hc : d.counted (d.var j).ty = false := by simpa [Context.isOwner, hk] using ho
          simpa using bits_occ (h.allBits j u hj (not_pointer hk) hc hl) a
    · rfl

/-- **After a function has returned, everything that its caller relies on is still there**, and only the result has been added. -/
theorem return_sound (h : Inv c given m s) (hd : Inv d extra m' s') (houter : d.outer = c.interest m s) (hmem : d.mem = m) (hoff : d.off = c.top) {fuel : Nat}
    (he : AtEnd d s' fuel) (hfits : d.function.fits = true) {v : V} (hv : m'.loc (d.slot d.function.result) = some v) :
    let isMut := d.function.signature.givesMut
    Respects (c.interest m s) m (m'.leave d) ∧ Inv c (fun a => extra a + if isMut then 0 else occ a v) (m'.leave d) s ∧ Returns c (m'.leave d) s m isMut d.lent v := by
  intro isMut
  have hbelow := leave_below d.toSite m'
  have hres : Respects (c.interest m s) m (m'.leave d) := by
    have h₁ := hd.around; rw [houter, hmem] at h₁
    exact h₁.trans (hbelow.respects h.toInv₀.on (by rw [hoff]; exact interest_rooted h.toInv₀))
  simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq] at hfits
  have hr : d.function.result < d.width := hfits.1.1.1.2
  have hkind : isMut = false → (d.var d.function.result).kind = .owned := by
    intro hg; have := hfits.2; rw [show d.function.signature.givesMut = false from hg] at this; simpa using this
  have hroots : ∀ i, i < c.top → (c.isRoot i ↔ d.isRoot i) := by
    intro i hi
    constructor
    · intro h'; exact .inr ⟨by rw [hoff]; exact hi, by rw [houter]; simpa [Ctx.interest] using h'⟩
    · rintro (h' | h')
      · have := h'.1; rw [hoff] at this; omega
      · have := h'.2; rw [houter] at this; simpa [Ctx.interest] using this
  have hmut : isMut = true → (d.var d.function.result).kind ≠ .owned := by
    intro hg hk
    have := (comes_ok (he.caller hg) .refl).1
    rw [not_pointer hk] at this; cases this
  refine ⟨hres, h.respected hres ⟨fun a ha => hd.counts.fresh a ha, fun a => ?_, fun a o ho => hd.counts.data a o ho⟩, ?_⟩
  · rw [hbelow.count, hd.counts.count a]
    unfold owners
    have h₁ := sum_split c.top d.width (ownersIn d m' a)
    have e : d.top = c.top + d.width := by show d.off + _ = _; rw [hoff]
    rw [e, h₁]
    have h₂ : sum c.top (ownersIn d m' a) = sum c.top (ownersIn c (m'.leave d) a) := by
      refine sum_congr fun i hi => ?_
      unfold ownersIn
      rw [hbelow.loc i (by rw [hoff]; exact hi)]
      simp only [hroots i hi]
    have h₃ := owners_end hd hr he.only hv a
    rw [hoff] at h₃
    have h₄ : (if (d.var d.function.result).kind = .owned then occ a v else 0) = if isMut then 0 else occ a v := by
      cases hg : isMut with
      | true => simp [hmut hg]
      | false => simp [hkind hg]
    rw [h₂, h₃, h₄]
    have h₅ : ownersAt (m'.leave d) a = ownersAt m' a := rfl
    have h₆ : (m'.leave d).size = m'.size ∧ (m'.leave d).pending = m'.pending := ⟨rfl, rfl⟩
    rw [h₅, h₆.1, h₆.2]; omega
  · unfold Returns
    cases hg : isMut with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact hd.toInv₀.is_data (place := ⟨some d.function.result, []⟩) rfl (he.data hg).1 (by simp [Context.isLent, (he.data hg).2]) he.usable (not_pointer (hkind hg)) hv
    | true =>
      simp only [if_true]
      have hp := (comes_ok (he.caller hg) .refl).1
      obtain ⟨b, k, f, hb⟩ := hd.pointer _ he.usable hp
      rw [hv] at hb; cases hb
      obtain ⟨w, ho⟩ := hd.opens _ _ (b, k, f) he.usable hv (by simp [V.addrs])
      have hhas : Has d m' d.function.result w := ⟨_, _, hv, by simp [V.addrs], ho.points⟩
      have hlt := comes_below hd.toInv₀ he.usable (he.caller hg) hhas
      obtain ⟨o, hlent, hle⟩ := (hd.given _ w he.usable hp hhas).resolve_right (by omega)
      obtain ⟨u, hu, hdata, htag⟩ := ho.content
      refine ⟨(b, k, f), rfl, w, o, hlent, hle, ⟨(hroots _ (by rw [← hoff]; exact hlt)).mpr ho.points.1, hbelow.follow hlt ho.points.2⟩,
        ⟨u, (hbelow.there₁ hlt ⟨follow_weaken ho.points.2, hu⟩).2, hdata, htag⟩, fun hb => ho.bits (.inl ⟨by rw [houter]; exact hb, hlt⟩)⟩

end Mir
