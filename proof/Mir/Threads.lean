import Mir.Theorem

/-!
**The theorems**, about programs with any number of modules and threads.
-/

namespace Mir
open V

section
variable {p : Program} {c : Ctx} {s : State} {w w' : World} {k k' : Config} {i j : Nat}

/-! ## What a thread owns -/

theorem count_range (f : Nat → List Nat) (n a : Nat) : ((List.range n).flatMap f).count a = sum n fun i => (f i).count a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.count_append, ih]; simp [sum]

theorem refs_see : (w.see i k).refs = k.refs := by
  have : (fun id => if id ≠ 0 ∧ (w.see i k).owns id = true then (((w.see i k).mem.loc id).map (·.refs)).getD [] else []) =
      fun id => if id ≠ 0 ∧ k.owns id = true then ((k.mem.loc id).map (·.refs)).getD [] else [] := by
    funext id
    by_cases h : id = 0
    · simp [h]
    · have h₁ : (w.see i k).mem.loc id = k.mem.loc id := if_neg h
      have h₂ : (w.see i k).owns id = k.owns id := rfl
      rw [h₁, h₂]
  unfold Config.refs
  rw [this]; rfl

/-- Its variables, and what it has given up without counting it yet. -/
theorem Holding.refs (h : Holding p k c s) (a : Nat) : owners c k.mem a = k.refs.count a + sum k.mem.size (ownersAt k.mem a) := by
  have h0 := h.waiting.reserved.not_root
  unfold owners Config.refs
  rw [List.count_append, count_range]
  have : c.top = k.off + k.function.locals.length := by rw [show c.top = (k.site p).top from congrArg Site.top h.site]; rfl
  rw [this]
  have : sum (k.off + k.function.locals.length) (ownersIn c k.mem a) = sum (k.off + k.function.locals.length) fun i =>
      (if i ≠ 0 ∧ k.owns i = true then ((k.mem.loc i).map (·.refs)).getD [] else []).count a := by
    refine sum_congr fun i _ => ?_
    unfold ownersIn
    simp only [h.owns i]
    by_cases hi : c.isRoot i
    · rw [if_pos hi, if_pos ⟨fun e => h0 (e ▸ hi), hi⟩]
      cases k.mem.loc i with
      | none => rfl
      | some v => exact (occ_refs a v).symm
    · rw [if_neg hi, if_neg fun h => hi h.2]; rfl
  rw [this]; omega

theorem Holding.mem_refs (h : Holding p k c s) {id : Nat} {v : V} (hr : c.isRoot id) (hv : k.mem.loc id = some v) {a : Nat} (ha : a ∈ v.refs) : a ∈ k.refs := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨id, List.mem_range.mpr ?_, ?_⟩)
  · have := Ctx.isRoot_lt hr
    rw [show c.top = (k.site p).top from congrArg Site.top h.site] at this; exact this
  · rw [if_pos ⟨fun e => h.waiting.reserved.not_root (e ▸ hr), (h.owns id).mpr hr⟩, hv]; exact ha

/-! ## All threads -/

/-- What is true about a program while it runs. -/
structure World.Fine (p : Program) (w : World) : Prop where
  threads : ∀ (i : Nat) (k : Config), w.threads[i]? = some k → ∃ c s, Holding p (w.see i k) c s
  fresh : ∀ a, w.size ≤ a → w.heap a = none
  data : ∀ a o, w.heap a = some o → o.val.isData = true
  counts : ∀ a, w.bare.count a = sum w.size (ownersAt w.bare a) + (w.threads.flatMap Config.refs).count a + w.kept.count a

theorem others_count (h : w.threads[i]? = some k) (a : Nat) : (w.threads.flatMap Config.refs).count a = k.refs.count a + (w.others i).count a := by
  unfold World.others
  generalize w.threads = l at h
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => simp at h; subst h; simp
    | succ i =>
      have := ih (i := i) (by simpa using h)
      simp only [List.flatMap_cons, List.count_append, List.eraseIdx_cons_succ, this]; omega

/-- **A thread still knows everything after others have done something**, if that has left alone what it owns. -/
theorem Holding.stay (h : Holding p (w.see i k) c s) (hu : Unseen k.refs w.bare w'.bare) (hfresh : ∀ a, w'.size ≤ a → w'.heap a = none)
    (hdata : ∀ a o, w'.heap a = some o → o.val.isData = true) (hcounts : ∀ a, w'.bare.count a = sum w'.size (ownersAt w'.bare a) + (w'.threads.flatMap Config.refs).count a + w'.kept.count a)
    (hj : w'.threads[j]? = some k) : Holding p (w'.see j k) c s := by
  have h0 := h.waiting.reserved
  have hres : Respects (c.interest (w.mem i k) s) (w.mem i k) (w'.mem j k) := by
    refine unseen_respects h.inv.toInv₀.on h0.not_root h0.interest (fun id hid => ?_) ?_ (hu.of_heap rfl rfl) fun id v hr hv a ha => ?_
    · simp only [World.mem, if_neg hid]
    · simp [World.mem]
    · have := h.mem_refs hr hv ha
      rwa [refs_see] at this
  -- The variables are the same, so it owns the same.
  have hsum : ∀ a, sum c.top (ownersIn c (w'.mem j k) a) + k.mem.pending.count a = k.refs.count a := by
    intro a
    have h₁ := h.refs a
    rw [refs_see] at h₁
    unfold owners at h₁
    have h₂ : sum c.top (ownersIn c (w'.mem j k) a) = sum c.top (ownersIn c (w.see i k).mem a) := by
      refine sum_congr fun id _ => ?_
      unfold ownersIn
      split
      · rename_i hr
        have hid : id ≠ 0 := fun e => h0.not_root (e ▸ hr)
        show ((if id = 0 then _ else _ : Option V).map _).getD 0 = ((if id = 0 then _ else _ : Option V).map _).getD 0
        rw [if_neg hid, if_neg hid]
      · rfl
    have h₃ : (w.see i k).mem.pending = k.mem.pending := rfl
    rw [h₃] at h₁
    omega
  refine ⟨h.known, h.site, h.inv.respected hres ⟨hfresh, fun a => ?_, hdata⟩, ⟨_, _, rfl⟩, h.waiting, h.state⟩
  have h₁ := hcounts a
  have h₂ := hsum a
  have h₃ := others_count hj a
  have h₄ : outside (w'.mem j k) a = (w'.others j).count a + w'.kept.count a := crowd_occ _ _ a
  show w'.bare.count a = owners c (w'.mem j k) a + outside (w'.mem j k) a
  unfold owners
  have h₅ : sum (w'.mem j k).size (ownersAt (w'.mem j k) a) = sum w'.size (ownersAt w'.bare a) := rfl
  have h₆ : (w'.mem j k).pending = k.mem.pending := rfl
  rw [h₄, h₅, h₆]; omega

/-- What a thread gets at its start is given to it. -/
def gift : Arg := .own (.const .int 0)

theorem zip_own (vs : List V) : List.zipWith (fun arg v => if arg.isOwn then v else V.nil) (vs.map fun _ => gift) vs = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]; rfl

theorem seen_own (vs : List V) : allSeen false (vs.map fun _ => gift) vs = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, allSeen, ih]; rfl

/-- A thread that starts. As if it was called by a function without variables. -/
theorem Program.Accepted.start (hp : p.Accepted) {symbol : String} {f : Function} (hf : p.functions symbol = some f) (hcaptures : f.captures = []) (hparams : ∀ param ∈ f.signature.params, param.kind = .owned)
    {first : Block} {rest : List Block} (hfirst : f.blocks = first :: rest) {vs : List V} (hlen : vs.length = f.signature.params.length) (hdata : ∀ v ∈ vs, v.isData = true)
    {m : Mem} {others kept : List Nat} (hloc : m.loc = fun i => if i = 0 then some (crowd others kept) else none) (hpend : m.pending = []) (hfresh : ∀ a, m.size ≤ a → m.heap a = none)
    (hheap : ∀ a o, m.heap a = some o → o.val.isData = true) (hcounts : ∀ a, m.count a = sum m.size (ownersAt m a) + (outside m a + occ a (ofList vs)))
    (htyped : Typed (p.site f 1) (m.enter (p.site f 1) vs [])) : ∃ c s, Holding p (p.thread f first m vs) c s := by
  let nobody : Ctx := { p.site { (default : Function) with locals := [], captures := [] } 1 with
    outer := ⟨fun _ => False, 0, fun _ => false, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
    mem := m, lent := fun _ => False }
  have no : ∀ {id}, ¬ Usable ({} : State) id := fun h => by simp [Usable] at h
  have noroot : ∀ i, ¬ nobody.isRoot i := by
    rintro i (⟨h₁, h₂, _⟩ | ⟨_, h⟩)
    · exact absurd h₂ (Nat.not_lt_of_le h₁)
    · cases h
  have hI : Inv nobody (fun a => outside m a + occ a (ofList vs)) m {} := by
    refine ⟨⟨⟨hfresh, fun a => ?_, hheap⟩, ⟨nofun, nofun⟩, nofun, nofun, nofun, fun _ h => absurd h no, fun _ _ h => absurd h no, Respects.refl _ _, ⟨nofun, Nat.zero_le _, nofun, nofun, nofun, nofun⟩,
      fun _ _ _ h => absurd h no, fun _ _ _ h => absurd h no, fun _ _ _ _ h => absurd h no, fun _ _ h => absurd h no, fun _ _ _ h => absurd h no, nofun, nofun, ?_, ?_, nofun, fun _ _ h => absurd h no⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    · rw [hcounts a]
      have : sum nobody.top (ownersIn nobody m a) = 0 := sum_zero fun i _ => by unfold ownersIn; rw [if_neg (noroot i)]
      unfold owners
      rw [hpend, this]; simp
    · rintro q before h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · rintro q before h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  obtain ⟨first', rest', hb', hfits, henough, hruns⟩ := hp.of hf
  rw [hfirst] at hb'; cases hb'
  have hown : ∀ {i : Nat} {arg : Arg}, (vs.map fun _ => gift)[i]? = some arg → arg = gift := by
    intro i arg h
    rw [List.getElem?_map] at h
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h; exact e.symm
  have htakes : (vs.map fun _ => gift).length = f.signature.params.length ∧ ∀ (i : Nat) (arg : Arg) (param : Param), (vs.map fun _ => gift)[i]? = some arg → f.signature.params[i]? = some param → Takes nobody.toContext param arg :=
    ⟨by simpa using hlen, fun i arg param h₁ h₂ => by rw [hown h₁]; exact hparams param (List.mem_iff_getElem?.mpr ⟨i, h₂⟩)⟩
  have hzip : List.zipWith (fun arg v => if arg.isOwn then v else V.nil) (vs.map fun _ => gift) vs = vs := by
    exact zip_own vs
  have haddrs : vs.flatMap (·.addrs) = [] := List.flatMap_eq_nil_iff.mpr fun v hv => data_addrs (hdata v hv)
  have hseen : allSeen false (vs.map fun _ => gift) vs = [] := by
    exact seen_own vs
  have hpass : PassOk nobody (outside m) m {} (vs.map fun _ => gift) f.signature.params vs := by
    refine ⟨⟨_, hI, fun a => by rw [hzip]⟩, htakes, ⟨[], [], [], ⟨by simp, fun i arg v h₁ h₂ => ?_⟩, by rw [haddrs]; exact .nil, by rw [haddrs]; simp, by rw [hseen]; simp⟩, fun _ _ i place v h₁ => ?_⟩
    · rw [hown h₁]; exact .own (hdata v (List.mem_iff_getElem?.mpr ⟨i, h₂⟩))
    · cases hown h₁
  obtain ⟨lent, hinv, _⟩ := begin_sound hpass hfits (.inl ⟨rfl, rfl, rfl, hcaptures⟩) htakes (by simp [Function.holds, hcaptures]) (site := p.site f 1) rfl rfl (hp.empty _ _ · hf) htyped
  have hz : (m.enter (p.site f 1) vs []).loc 0 = m.loc 0 := by
    have : ¬ ((p.site f 1).off ≤ 0 ∧ 0 < (p.site f 1).top) := fun h => absurd h.1 (by show ¬ 1 ≤ 0; decide)
    simp only [Mem.enter]; rw [if_neg this]
  refine ⟨nobody.called m {} (p.site f 1) lent, first.entry, ⟨⟨symbol, hf⟩, rfl, ?_, ⟨others, kept, ?_⟩, .nil (by show 0 < 1; decide) (fun i => ?_) (fun i => ?_), .inl ⟨rfl, hruns first (by rw [hfirst]; simp)⟩⟩⟩
  · show Inv _ (outside (m.enter _ _ _)) _ _
    rw [outside_same hz]; exact enough_sound hinv henough
  · show (m.enter _ _ _).loc 0 = _
    rw [hz, hloc]; rfl
  · show decide (nobody.isRoot i) = false
    simp [noroot i]
  · rintro (⟨_, h⟩ | ⟨h₁, h₂, _⟩)
    · exact h
    · exact absurd h₂ (Nat.not_lt_of_le h₁)

/-- At the end of a thread, only the result owns something. -/
theorem Holding.result (hp : p.Accepted) (h : Holding p k c s) (hdone : k.isDone = true) (hpend : k.mem.pending = []) (hown : (k.function.locals.getD k.function.result default).kind = .owned)
    {v : V} (hv : k.mem.loc (k.off + k.function.result) = some v) (a : Nat) : k.refs.count a = occ a v := by
  rcases h.state with ⟨hd, _⟩ | ⟨_, hcallers, ho, hl, fuel, he⟩
  · rw [hdone] at hd; cases hd
  · obtain ⟨_, hknown⟩ := h.known
    obtain ⟨_, _, _, hfits, _⟩ := hp.of hknown
    have hfun : c.function = k.function := congrArg (·.function) h.site
    have hoff : c.off = k.off := congrArg (·.off) h.site
    have h₁ := h.refs a
    have hw := h.waiting
    rw [hcallers] at hw
    cases hw with
    | nil h₀ hroot _ =>
      simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq] at hfits
      have hv' : k.mem.loc (c.slot c.function.result) = some v := by rw [hfun]; show k.mem.loc (c.off + _) = _; rw [hoff]; exact hv
      have hend := owners_end h.inv (by show c.function.result < c.function.locals.length; rw [hfun]; exact hfits.1.1.1.2) he.only hv' a
      rw [if_pos (by show (c.function.locals.getD c.function.result default).kind = _; rw [hfun]; exact hown)] at hend
      unfold owners at h₁
      have h₂ := sum_split c.off c.width (ownersIn c k.mem a)
      have h₃ : sum c.off (ownersIn c k.mem a) = 0 := sum_zero fun i hi => by
        unfold ownersIn
        rw [if_neg]
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · omega
        · rw [hroot i] at h; cases h
      rw [hpend, show c.top = c.off + c.width from rfl, h₂, h₃, hend] at h₁
      simp at h₁; omega

theorem see_same {k' : Config} (h0 : k'.mem.loc 0 = some (crowd (w'.others i) w'.kept)) (hheap : w'.heap = k'.mem.heap) (hsize : w'.size = k'.mem.size) : w'.see i k' = k' := by
  have : w'.mem i k' = k'.mem := by
    unfold World.mem
    rw [hheap, hsize]
    have : (fun id => if id = 0 then some (crowd (w'.others i) w'.kept) else k'.mem.loc id) = k'.mem.loc := by
      funext id
      split
      · rename_i h; subst h; exact h0.symm
      · rfl
    rw [this]
  unfold World.see
  rw [this]

theorem others_set (h : w'.threads = w.threads.set i k') : w'.others i = w.others i := by
  unfold World.others; rw [h, List.eraseIdx_set_eq]

/-- What a statement changes on the heap is only there for its own thread. -/
theorem Holding.writes (h : Holding p k c s) {o : Op} {rest : List Op} (ho : k.ops = o :: rest) {m : Mem} {place : Place} (hw : Writes (k.site p) k.mem o m place)
    {l : Loc} (hl : m.locate (k.site p) true place = .ok l) {b : Nat} (hb : l.base = .obj b) {others kept : List Nat} (hg : k.mem.loc 0 = some (crowd others kept)) : ¬ Reaches m (others ++ kept) b := by
  obtain ⟨_, s₁, hc, _⟩ := h.head ho
  rw [← h.site] at hw hl
  have go : ∃ s₂ ty e e', Inv c e m s₂ ∧ Inv (c.beside k.mem) e' m s₂ ∧ Mir.write c s₂ place = .ok ty := by
    cases hw with
    | replace hop =>
      obtain ⟨⟨s₂, ty, loans⟩, h₁, h₂⟩ := ok_bind hc
      obtain ⟨ty', hw, h₃⟩ := ok_bind h₂
      obtain ⟨_, _, h₄⟩ := ok_bind h₃
      obtain ⟨hl, _⟩ := ok_if h₄
      have hl : loans = [] := by simpa using hl
      subst hl
      exact ⟨s₂, ty', _, _, ((operand_sound h.inv _ h₁).2 _ _ hop).1, ((operand_sound h.beside _ h₁).2 _ _ hop).1, hw⟩
    | unique =>
      obtain ⟨ty, hw, _⟩ := ok_bind hc
      exact ⟨s, ty, _, _, h.inv, h.beside, hw⟩
  obtain ⟨s₂, ty, e, e', hI, hB, hwrite⟩ := go
  obtain ⟨_, w, _, _, _, hr, _, _, hok⟩ := write_sound hI.toInv₀ hwrite
  obtain ⟨_, _, p', _, hf⟩ := hok l hl
  have hg' : m.loc 0 = some (crowd others kept) := (unseen_of hB.around hg).1
  -- The last pointer on the way there, which is the only one to it.
  rcases follow_split hf with ⟨h₁, _⟩ | ⟨q, a, before, h₁, h₂, h₃, h₄, h₅⟩
  · rw [hb] at h₁; cases h₁
  · rw [hb] at h₁; cases h₁
    have hq : Holds m (home w.root) q (.ref b) := ⟨before, follow_weaken h₃, h₄⟩
    have hsole : Sole m ⟨w.root, q⟩ := by
      refine ⟨⟨b, hq⟩, fun q' r' d e hd => ?_⟩
      rcases List.eq_nil_or_concat r' with rfl | ⟨r'', x, rfl⟩
      · obtain ⟨rfl, _⟩ := List.append_inj' e rfl
        cases hd.unique hq; exact h₅ rfl
      · have : q ++ [.inside] = (q' ++ .inside :: r'') ++ [x] := by simpa using e
        obtain ⟨e', _⟩ := List.append_inj' this rfl
        exact follow_counts h₃ q' r'' d e' hd
    have h0 := h.waiting.reserved
    rintro ⟨d, hd, hreach⟩
    obtain ⟨ks, hks⟩ := crowd_place hg' hd
    have : ∃ t, Holds m (home 0) t (.ref b) := by
      rcases hreach with rfl | ⟨t, ht⟩
      · exact ⟨_, hks⟩
      · exact ⟨_, (holds_through hks).mpr ht⟩
    obtain ⟨t, ht⟩ := this
    have := (sole_apart hB.counts ((beside_root h0).mpr (.inr hr)) ((beside_root h0).mpr (.inl rfl)) hsole (r := []) rfl hq ht (by simp [occ])).1
    exact h0.not_root (this ▸ hr)

/-- What a step of one thread is to another one. -/
theorem World.Fine.seen (hp : p.Accepted) (h : w.Fine p) (hi : w.threads[i]? = some k) (hn : Next p (w.see i k) k') {j : Nat} (hij : j ≠ i) {k₂ : Config} (hj : w.threads[j]? = some k₂) :
    Unseen k₂.refs w.bare ⟨fun _ => none, k'.mem.heap, k'.mem.size, []⟩ := by
  obtain ⟨c, s, hk⟩ := h.threads i k hi
  obtain ⟨_, _, hu⟩ := (hk.next hp hn).2 _ _ rfl
  refine (hu.fewer fun a ha => List.mem_flatMap.mpr ⟨k₂, ?_, ha⟩).of_heap rfl rfl
  rw [List.mem_eraseIdx_iff_getElem?]
  exact ⟨j, hij, hj⟩

/-- **Every step of any thread keeps everything true for all of them.** -/
theorem World.Fine.next (hp : p.Accepted) (h : w.Fine p) (hs : Goes p w w') : w'.Fine p := by
  cases hs with
  | @thread i k k' kept hi hn hz =>
    obtain ⟨c, s, hk⟩ := h.threads i k hi
    obtain ⟨⟨c', s', hk'⟩, _⟩ := hk.next hp hn
    let w' : World := { heap := k'.mem.heap, size := k'.mem.size, threads := w.threads.set i k', kept }
    have hlt : i < w.threads.length := (List.getElem?_eq_some_iff.mp hi).1
    have hi' : w'.threads[i]? = some k' := by simp [w', hlt]
    have ho : w'.others i = w.others i := others_set rfl
    have hcounts : ∀ a, w'.bare.count a = sum w'.size (ownersAt w'.bare a) + (w'.threads.flatMap Config.refs).count a + w'.kept.count a := by
      intro a
      have h₁ := hk'.inv.counts.count a
      rw [hk'.refs a, show outside k'.mem a = (w.others i).count a + kept.count a by simp [outside, hz, crowd_occ]] at h₁
      rw [others_count hi' a, ho]
      show k'.mem.count a = sum k'.mem.size (ownersAt k'.mem a) + _ + kept.count a
      omega
    refine ⟨fun j k₂ hj => ?_, hk'.inv.counts.fresh, hk'.inv.counts.data, hcounts⟩
    by_cases hij : j = i
    · subst hij
      rw [hi'] at hj; cases hj
      rw [see_same (w' := w') (by rw [ho]; exact hz) rfl rfl]
      exact ⟨c', s', hk'⟩
    · have hj₀ : w.threads[j]? = some k₂ := by
        rw [← hj]; show _ = (w.threads.set i k')[j]?
        rw [List.getElem?_set_ne (fun e => hij e.symm)]
      obtain ⟨c₂, s₂, h₂⟩ := h.threads j k₂ hj₀
      exact ⟨c₂, s₂, h₂.stay (w' := w') (h.seen hp hi hn hij hj₀) hk'.inv.counts.fresh hk'.inv.counts.data hcounts hj⟩
  | @start symbol f first rest vs kept hf hfirst hcaptures hparams hlen hdata hkept htyped =>
    let m : Mem := ⟨fun i => if i = 0 then some (crowd (w.threads.flatMap Config.refs) kept) else none, w.heap, w.size, []⟩
    let new := p.thread f first w.bare vs
    let w' : World := { w with threads := w.threads ++ [new], kept }
    have hsame : ∀ id, id ≠ 0 → (m.enter (p.site f 1) vs []).loc id = new.mem.loc id := by
      intro id hid
      show (if _ then _ else m.loc id) = (if _ then _ else none)
      rw [show m.loc id = none from if_neg hid]
    have hout : ∀ a, outside m a = (w.threads.flatMap Config.refs).count a + kept.count a := fun a => crowd_occ _ _ a
    obtain ⟨c, s, hk⟩ := hp.start hf hcaptures hparams hfirst hlen hdata (m := m) rfl rfl h.fresh h.data
      (fun a => by rw [hout]; have h₁ := h.counts a; have h₂ := hkept a; show w.bare.count a = sum w.size (ownersAt w.bare a) + _; omega)
      (fun id v hid hp hc hv => htyped id v hid hp hc (by rw [← hv]; exact (hsame _ (by simp [Site.slot, Program.site])).symm))
    have hnew : w'.threads[w.threads.length]? = some new := by simp [w']
    have ho : w'.others w.threads.length = w.threads.flatMap Config.refs := by
      show ((w.threads ++ [new]).eraseIdx _).flatMap _ = _
      rw [List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp
    have hsee : w'.see w.threads.length new = p.thread f first m vs := by
      have : w'.mem w.threads.length new = m.enter (p.site f 1) vs [] := by
        unfold World.mem
        have : (fun id => if id = 0 then some (crowd (w'.others w.threads.length) w'.kept) else new.mem.loc id) = (m.enter (p.site f 1) vs []).loc := by
          funext id
          split
          · rename_i h; subst h; rw [ho]; rfl
          · rename_i h; exact (hsame id h).symm
        rw [this]; rfl
      unfold World.see; rw [this]; rfl
    have hrefs : ∀ a, new.refs.count a = occ a (ofList vs) := by
      intro a
      have h₁ := hk.inv.counts.count a
      rw [hk.refs a, ← hsee, refs_see] at h₁
      have h₂ := h.counts a
      have h₃ := hkept a
      have h₄ : outside (w'.see w.threads.length new).mem a = (w.threads.flatMap Config.refs).count a + kept.count a := by
        show ((some (crowd (w'.others w.threads.length) kept)).map (occ a)).getD 0 = _
        rw [ho]; exact crowd_occ _ _ a
      rw [h₄] at h₁
      have h₅ : (w'.see w.threads.length new).mem.count a = w.bare.count a := rfl
      have h₆ : sum (w'.see w.threads.length new).mem.size (ownersAt (w'.see w.threads.length new).mem a) = sum w.size (ownersAt w.bare a) := rfl
      rw [h₅, h₆] at h₁; omega
    have hcounts : ∀ a, w'.bare.count a = sum w'.size (ownersAt w'.bare a) + (w'.threads.flatMap Config.refs).count a + w'.kept.count a := by
      intro a
      have h₁ := h.counts a
      have h₂ := hkept a
      have h₃ := hrefs a
      show w.bare.count a = sum w.size (ownersAt w.bare a) + ((w.threads ++ [new]).flatMap Config.refs).count a + kept.count a
      simp only [List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
    refine ⟨fun j k₂ hj => ?_, h.fresh, h.data, hcounts⟩
    by_cases hlt : j < w.threads.length
    · have hj₀ : w.threads[j]? = some k₂ := by rw [← hj]; exact (List.getElem?_append_left hlt).symm
      obtain ⟨c₂, s₂, h₂⟩ := h.threads j k₂ hj₀
      exact ⟨c₂, s₂, h₂.stay (w' := w') (Unseen.refl _ _) h.fresh h.data hcounts hj⟩
    · have hle : j < w'.threads.length := (List.getElem?_eq_some_iff.mp hj).1
      have : j = w.threads.length := by have : j < (w.threads ++ [new]).length := hle; simp at this; omega
      subst this
      rw [hnew] at hj; cases hj
      rw [hsee]; exact ⟨c, s, hk⟩
  | @finish i k v hi hdone hpend hown hv =>
    obtain ⟨c, s, hk⟩ := h.threads i k hi
    have hz : k.off + k.function.result ≠ 0 := by
      have h₁ := hk.waiting.reserved.off
      have h₂ : c.off = k.off := congrArg (·.off) hk.site
      omega
    have hrefs := fun a => hk.result hp hdone hpend hown (v := v) ((if_neg hz).trans hv) a
    let w' : World := { w with threads := w.threads.eraseIdx i, kept := v.refs ++ w.kept }
    have hcounts : ∀ a, w'.bare.count a = sum w'.size (ownersAt w'.bare a) + (w'.threads.flatMap Config.refs).count a + w'.kept.count a := by
      intro a
      have h₁ := h.counts a
      have h₂ := others_count hi a
      have h₃ := hrefs a
      rw [refs_see] at h₃
      show w.bare.count a = sum w.size (ownersAt w.bare a) + (w.others i).count a + (v.refs ++ w.kept).count a
      rw [List.count_append, occ_refs]; omega
    refine ⟨fun j k₂ hj => ?_, h.fresh, h.data, hcounts⟩
    have hj₀ : ∃ j₀ : Nat, w.threads[j₀]? = some k₂ := by
      have hj : (w.threads.eraseIdx i)[j]? = some k₂ := hj
      rw [List.getElem?_eraseIdx] at hj
      split at hj
      · exact ⟨_, hj⟩
      · exact ⟨_, hj⟩
    obtain ⟨j₀, hj₀⟩ := hj₀
    obtain ⟨c₂, s₂, h₂⟩ := h.threads j₀ k₂ hj₀
    exact ⟨c₂, s₂, h₂.stay (w' := w') (Unseen.refl _ _) h.fresh h.data hcounts hj⟩
  | runtime hthreads hseen hfresh hdata hcounts =>
    have hcounts : ∀ a, w'.bare.count a = sum w'.size (ownersAt w'.bare a) + (w'.threads.flatMap Config.refs).count a + w'.kept.count a := by
      intro a
      have h₁ := h.counts a
      have h₂ := hcounts a
      rw [hthreads]; omega
    refine ⟨fun j k₂ hj => ?_, hfresh, hdata, hcounts⟩
    rw [hthreads] at hj
    obtain ⟨c₂, s₂, h₂⟩ := h.threads j k₂ hj
    exact ⟨c₂, s₂, h₂.stay (hseen k₂ (List.mem_iff_getElem?.mpr ⟨j, hj⟩)) hfresh hdata hcounts (by rw [hthreads]; exact hj)⟩

/-! ## The theorems -/

theorem Program.Accepted.begin (hp : p.Accepted) {symbol : String} {main : Function} (hmain : p.functions symbol = some main) (hparams : main.signature.params = [])
    (hcaptures : main.captures = []) {first : Block} {rest : List Block} (hfirst : main.blocks = first :: rest) : (p.begin main first).Fine p := by
  have hempty : World.Fine p ⟨fun _ => none, 0, [], []⟩ := ⟨fun i k h => by simp at h, fun _ _ => rfl, nofun, fun _ => rfl⟩
  have := hempty.next hp (.start hmain hfirst hcaptures (by simp [hparams]) (vs := []) (by simp [hparams]) (by simp) (kept := []) (fun a => rfl) fun id v hid _ hc hv => by
    simp only [Mem.enter, World.bare] at hv
    rw [if_pos (by simp only [Site.slot, Site.top]; omega)] at hv
    simp [show (p.site main 1).function.captures = [] from hcaptures] at hv
    rw [← hv.2]; rfl)
  exact this

theorem fine_always (hp : p.Accepted) (h : w.Fine p) (hsteps : Steps p w w') : w'.Fine p := by
  induction hsteps with
  | refl => exact h
  | step _ hn ih => exact ih.next hp hn

variable (hp : p.Accepted) {symbol : String} {main : Function} (hmain : p.functions symbol = some main) (hparams : main.signature.params = [])
  (hcaptures : main.captures = []) {first : Block} {rest : List Block} (hfirst : main.blocks = first :: rest) (hsteps : Steps p (p.begin main first) w)
include hp hmain hparams hcaptures hfirst hsteps

/-- **A program whose functions the checker accepts never does anything wrong with memory**, however long it runs, however deep its functions call each other, how many threads it has,
and in which order these do something. Functions that nobody has checked have to keep their `Promise`. -/
theorem never_wrong : ¬ w.GoesWrong p := by
  rintro ⟨i, k, hi, hw⟩
  obtain ⟨c, s, h⟩ := (fine_always hp (hp.begin hmain hparams hcaptures hfirst) hsteps).threads i k hi
  exact h.right hp hw

/-- **After all threads have ended, nobody owns anything** but the runtime and other objects. -/
theorem never_leaks (hend : w.threads = []) (a : Nat) : w.bare.count a = sum w.size (ownersAt w.bare a) + w.kept.count a := by
  have := (fine_always hp (hp.begin hmain hparams hcaptures hfirst) hsteps).counts a
  rw [hend] at this; simpa using this

/-- **No thread can see what another one does**: everything that it can get to is as it was, and still there. -/
theorem never_seen (hi : w.threads[i]? = some k) (hn : Next p (w.see i k) k') {k₂ : Config} (hij : j ≠ i) (hj : w.threads[j]? = some k₂) :
    Unseen k₂.refs w.bare ⟨fun _ => none, k'.mem.heap, k'.mem.size, []⟩ :=
  (fine_always hp (hp.begin hmain hparams hcaptures hfirst) hsteps).seen hp hi hn hij hj

/-- **There are no races**: when a thread changes something on the heap, no other thread can get to that, and neither can the runtime. -/
theorem never_races (hi : w.threads[i]? = some k) {o : Op} {ops : List Op} (ho : k.ops = o :: ops) {m : Mem} {place : Place} (hw : Writes (k.site p) (w.mem i k) o m place)
    {l : Loc} (hl : m.locate (k.site p) true place = .ok l) {b : Nat} (hb : l.base = .obj b) : ¬ Reaches m (w.others i ++ w.kept) b := by
  obtain ⟨c, s, h⟩ := (fine_always hp (hp.begin hmain hparams hcaptures hfirst) hsteps).threads i k hi
  exact h.writes (k := w.see i k) ho hw hl hb rfl

end

def Module.table (m : Module) : Table := ⟨m.types, (m.signatures.lookup ·), m.capturesOf⟩

/-- The program that these modules are. Functions that are in none of them have to keep their `Promise`. -/
def linked (modules : List Module) : Program where
  table symbol := ((definer modules symbol).map (·.1.table)).getD {}
  functions symbol := (definer modules symbol).map (·.2)

theorem lookup_mem {l : List (String × Signature)} {symbol : String} {signature : Signature} (h : l.lookup symbol = some signature) : (symbol, signature) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      have : symbol = a := by simpa using he
      subst this; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- **If `mircheck` finds no mistake in the modules of a program, the theorems are about it.** -/
theorem linked_accepted {modules : List Module} (h : ∀ m ∈ modules, m.check = []) (hlink : link modules = []) : (linked modules).Accepted := by
  have found : ∀ {symbol f}, (linked modules).functions symbol = some f → ∃ m ∈ modules, definer modules symbol = some (m, f) ∧ f.symbol = symbol ∧
      m.functions.find? (·.symbol = symbol) = some f ∧ (linked modules).table f.symbol = m.table := by
    intro symbol f h
    obtain ⟨⟨m, f'⟩, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd' := hd
    unfold definer at hd'
    obtain ⟨m', hm, h₁⟩ := List.exists_of_findSome?_eq_some hd'
    obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.mp h₁
    cases e
    have hs : f'.symbol = symbol := by simpa using List.find?_some hg
    exact ⟨m, hm, hd, hs, hg, by simp [linked, hs, hd]⟩
  have checked : ∀ {m}, m ∈ modules → (∀ ty ∈ m.types.toList, ty.size = 0 → ty.counted = false) ∧ ∀ f ∈ m.functions, m.checkFunction f = .ok () := by
    intro m hm
    have hc := h m hm
    simp only [Module.check, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filterMap_eq_nil_iff, List.filter_eq_nil_iff] at hc
    refine ⟨fun ty hty h₀ => by simpa [h₀] using hc.1 ty hty, fun f hf => ?_⟩
    have := hc.2 f hf
    cases hx : m.checkFunction f with
    | ok u => rfl
    | error e => simp only [hx] at this; cases this
  -- What a module believes about a function.
  have believes : ∀ {m}, m ∈ modules → ∀ {symbol other f signature}, definer modules symbol = some (other, f) → m.signatures.lookup symbol = some signature →
      signature.agrees f.signature = true ∧ ((m.capturesOf symbol).getD []).length = f.captures.length := by
    intro m hm symbol other f signature hd hl
    have hin := lookup_mem hl
    have := List.flatMap_eq_nil_iff.mp hlink m hm
    rw [List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at this
    have := this.1 _ hin
    simp only [hd] at this
    split at this
    · cases this
    · rename_i h₁
      split at this
      · cases this
      · rename_i h₂
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h₁
        exact ⟨h₁.1, by simpa using congrArg List.length (Classical.not_not.mp h₂)⟩
  refine ⟨fun symbol f h => ?_, fun name g symbol f signature hg hf hs => ?_, fun name g ty hg h => ?_⟩
  · obtain ⟨m, hm, _, _, hfind, ht⟩ := found h
    obtain ⟨_, _, h₂⟩ := ok_bind ((checked hm).2 f (List.mem_of_find?_eq_some hfind))
    unfold Program.context; rw [ht]; exact h₂
  · obtain ⟨m, hm, _, _, _, ht⟩ := found hg
    obtain ⟨_, _, hd, _⟩ := found hf
    rw [ht] at hs
    refine (believes hm hd hs).imp_right fun hlen he => ?_
    rw [ht] at he
    have he : (m.capturesOf symbol).getD [] = [] := List.isEmpty_iff.mp he
    rw [he] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  · obtain ⟨m, hm, _, _, _, ht⟩ := found hg
    rw [ht] at h ⊢
    show (m.types.getD ty default).counted = false
    have h : (m.types.getD ty default).size = 0 := h
    by_cases hlt : ty < m.types.size
    · have hget : m.types.getD ty default = m.types[ty] := by simp [Array.getD, hlt]
      rw [hget] at h ⊢
      exact (checked hm).1 m.types[ty] (by simp) h
    · simp [Array.getD, hlt]; rfl

end Mir
