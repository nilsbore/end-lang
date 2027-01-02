import Mir.Program

/-!
A function starts: everything that it knows about its parameters is true, and what its callers rely on stays outside.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat} {ls : List Loan}

/-- What two functions say about addresses is the same, if both have the same variables that own something. -/
theorem points_iff {c c' : Ctx} (h : ∀ i, c.isRoot i → c'.isRoot i) {w : Way} {a : Address} (hp : Points c m w a) : Points c' m w a := ⟨h _ hp.1, hp.2⟩

theorem flat_apart {α β : Type} {R : β → β → Prop} (hR : ∀ {a b}, R a b → R b a) {f : α → List β} {l : List α} (h : (l.flatMap f).Pairwise R) {p q : α} (hp : p ∈ l) (hq : q ∈ l)
    (hne : p ≠ q) {a b : β} (ha : a ∈ f p) (hb : b ∈ f q) : R a b := by
  induction l with
  | nil => cases hp
  | cons x l ih =>
    rw [List.flatMap_cons, List.pairwise_append] at h
    rcases List.mem_cons.mp hp with e₁ | hp' <;> rcases List.mem_cons.mp hq with e₂ | hq'
    · exact absurd (e₁.trans e₂.symm) hne
    · subst e₁; exact h.2.2 a ha b (List.mem_flatMap.mpr ⟨q, hq', hb⟩)
    · subst e₂; exact hR (h.2.2 b hb a (List.mem_flatMap.mpr ⟨p, hp', ha⟩))
    · exact ih h.2.1 hp' hq'

/-- The context of a function that was called, when `s` is what the caller knows. -/
def Ctx.called (c : Ctx) (m : Mem) (s : State) (site : Site) (lent : Way → Prop) : Ctx := { site with outer := c.interest m s, mem := m, lent }

theorem interest_rooted (h : Inv₀ c extra m s) : (c.interest m s).Rooted c.top := by
  have hon := h.on
  have key : ∀ i, c.isRoot i → i < c.top ∧ (c.interest m s).root i = true := fun i hi => ⟨Ctx.isRoot_lt hi, by simpa [Ctx.interest] using hi⟩
  refine ⟨?_, Nat.le_refl _, fun w hw => key _ (hon.alone w hw), fun w hw => key _ (hon.tag w hw), fun w hw => key _ (hon.still w hw), fun w hw => key _ (hon.way w hw)⟩
  rintro i (⟨hi, _⟩ | ⟨_, hi, _⟩)
  · exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  · exact hi

/-- What somebody gets who is called: values for some of the variables. -/
structure Arrives (c : Ctx) (extra : Nat → Nat) (m m' : Mem) (s : State) (site : Site) (got : List (Nat × V)) : Prop where
  off : site.off = c.top
  /-- Nothing but the new variables is different. -/
  loc : ∀ i, i < c.top → m'.loc i = m.loc i
  heap : m'.heap = m.heap ∧ m'.size = m.size ∧ m'.pending = m.pending
  given : ∀ id, site.isGiven id = true ↔ ∃ v, (id, v) ∈ got
  value : ∀ id v, (id, v) ∈ got → id < site.width ∧ m'.loc (site.slot id) = some v
  other : ∀ id, id < site.width → site.isGiven id = false →
    m'.loc (site.slot id) = if (site.type (site.var id).ty).size = 0 ∧ (site.var id).kind = .owned then some .nil else none
  pointer : ∀ id v, (id, v) ∈ got → site.isPointer id = true → ∃ b k f, v = .addr b k f
  data : ∀ id v, (id, v) ∈ got → site.isPointer id = false → (site.var id).isLent = false → v.isData = true
  /-- Only pointers have addresses, and functions that change something. -/
  still : ∀ id v, (id, v) ∈ got → (site.var id).kind ≠ .pointer → v.addrs = []
  owned : ∀ id v, (id, v) ∈ got → (site.var id).kind = .owned → v.isData = true
  flat : (got.flatMap (·.2.addrs)).Pairwise fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w'
  opens : ∀ a ∈ got.flatMap (·.2.addrs), ∃ ls w, NewOpen c m s ls a w ∧ (c.core m s).Free w
  sources : ∀ id v u, (id, v) ∈ got → u ∈ sourcesOf site id v → u.refs = [] ∨ ∃ w : Way, c.isRoot w.root ∧ Holds m (home w.root) w.path u ∧
    (∀ a, (c.interest m s).alone a → ¬ w.le a) ∧ (∀ a, (c.interest m s).way a → a.le w ∨ Sep w a) ∧ ∀ a ∈ got.flatMap (·.2.addrs), ∀ b, Points c m b a → Sep w b
  counts : ∀ a, m.count a = owners c m a + extra a + sum site.width fun id => if (site.var id).kind = .owned then ((m'.loc (site.slot id)).map (occ a)).getD 0 else 0

theorem sum_split (a b : Nat) (f : Nat → Nat) : sum (a + b) f = sum a f + sum b fun i => f (a + i) := by
  induction b with
  | zero => simp [sum]
  | succ b ih => rw [Nat.add_succ]; simp only [sum]; rw [ih]; omega

/-- The variables that a function has when it starts. -/
theorem start_live {site : Site} {id : Nat} : id ∈ (start site).live ↔ id < site.width ∧ (site.isGiven id = true ∨ (site.type (site.var id).ty).size = 0 ∧ (site.var id).kind = .owned) := by
  simp [start]

theorem flat_one {α β : Type} {R : β → β → Prop} {f : α → List β} {l : List α} (h : (l.flatMap f).Pairwise R) {p : α} (hp : p ∈ l) : (f p).Pairwise R := by
  induction l with
  | nil => cases hp
  | cons x l ih =>
    rw [List.flatMap_cons, List.pairwise_append] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2.1 hp

theorem counts_enter {d : Ctx} {got : List (Nat × V)} (ha : Arrives c extra m m' s d.toSite got) (hoff : d.off = c.top) (houter : d.outer = c.interest m s)
    (hcount : ∀ a, m'.count a = m.count a) (a : Nat) : m'.count a = owners d m' a + extra a := by
  rw [hcount, ha.counts a]
  unfold owners
  have e : d.top = c.top + d.width := by show d.off + _ = _; rw [hoff]
  have h₄ := sum_split c.top d.width (ownersIn d m' a)
  rw [e, h₄]
  have h₁ : sum c.top (ownersIn d m' a) = sum c.top (ownersIn c m a) := by
    refine sum_congr fun i hi => ?_
    unfold ownersIn
    have : d.isRoot i ↔ c.isRoot i := by
      constructor
      · rintro (h | h)
        · have := h.1; rw [hoff] at this; omega
        · have := h.2; rw [houter] at this; simpa [Ctx.interest] using this
      · intro h; exact .inr ⟨by rw [hoff]; exact hi, by rw [houter]; simpa [Ctx.interest] using h⟩
    simp only [this, ha.loc i hi]
  have h₂ : (sum d.width fun i => ownersIn d m' a (c.top + i)) = sum d.width fun id => if (d.var id).kind = .owned then ((m'.loc (d.slot id)).map (occ a)).getD 0 else 0 := by
    refine sum_congr fun i hi => ?_
    unfold ownersIn
    have e : c.top + i = d.slot i := by simp only [Site.slot, hoff]
    simp only [e, Ctx.isRoot_slot_iff hi]
  have h₃ : ∀ b, ownersAt m' a b = ownersAt m a b := fun b => by simp only [ownersAt, ha.heap.1]
  rw [h₁, h₂, ha.heap.2.1, ha.heap.2.2, funext h₃]
  omega

/-- For everything that callers rely on, nothing is different. -/
theorem respects_enter {I : Interest} {isRoot : Nat → Prop} (_ : I.On isRoot) {top : Nat} (hloc : ∀ i, i < top → m'.loc i = m.loc i)
    (there : ∀ {i p l v}, i < top → (At m' (home i) p l v ↔ At m (home i) p l v)) (follow : ∀ {i p l}, i < top → m.follow true (home i) p = .ok l → m'.follow true (home i) p = .ok l)
    (hcount : ∀ a, m'.count a = m.count a) (hr : I.Rooted top) : Respects I m m' where
  none_ i hi h := by rw [hloc i (Nat.lt_of_lt_of_le hi hr.below)]; exact h
  loc i hi _ := hloc i (hr.isVar i hi)
  some_ i hi := by rw [hloc i (hr.isVar i hi)]
  data i v hi _ h hd := ⟨v, by rw [hloc i (hr.isVar i hi)]; exact h, hd⟩
  bits i v hi _ h hd := ⟨v, by rw [hloc i (hr.isVar i hi)]; exact h, hd⟩
  still w e v hw h := by obtain ⟨l, hl⟩ := h; exact ⟨l, (there (hr.still w hw).1).mpr hl⟩
  way w l v hw hf hv hd ht := ⟨follow (hr.way w hw).1 hf, v, ((there (hr.way w hw).1).mpr ⟨follow_weaken hf, hv⟩).2, hd, ht⟩
  alone w hw h := by
    refine Sole.keep (id := w.root) (p := w.path) h fun q r b _ hb hc => ⟨?_, by rw [hcount]; exact hc⟩
    obtain ⟨l, hl⟩ := hb; exact ⟨l, (there (hr.alone w hw).1).mpr hl⟩
  tag w t hw h := by obtain ⟨l, hl⟩ := h; exact ⟨l, (there (hr.tag w hw).1).mpr hl⟩

theorem enter_sound {given : Nat → Nat} (h : Inv c given m s) {site : Site} {got : List (Nat × V)} (ha : Arrives c extra m m' s site got)
    (hempty : ∀ ty, (site.type ty).size = 0 → site.counted ty = false) (hdata : ∀ a o, m.heap a = some o → o.val.isData = true) (hfresh : ∀ a, m.size ≤ a → m.heap a = none)
    (htyped : Typed site m') : Inv (c.called m s site fun w => ∃ id v a, (id, v) ∈ got ∧ site.isPointer id = true ∧ a ∈ v.addrs ∧ Points c m w a) extra m' (start site) := by
  have hrooted := interest_rooted h.toInv₀
  generalize hcc : c.called m s site (fun w => ∃ id v a, (id, v) ∈ got ∧ site.isPointer id = true ∧ a ∈ v.addrs ∧ Points c m w a) = d
  have hsite : d.toSite = site := by subst hcc; rfl
  have houter : d.outer = c.interest m s := by subst hcc; rfl
  have hmem : d.mem = m := by subst hcc; rfl
  have hoff : d.off = c.top := by rw [hsite]; exact ha.off
  subst hsite
  have hlt : ∀ {i}, c.isRoot i → i < d.off := fun hi => by rw [hoff]; exact Ctx.isRoot_lt hi
  have root₁ : ∀ {i}, c.isRoot i → d.isRoot i := fun {i} hi => .inr ⟨hlt hi, by rw [houter]; simpa [Ctx.interest] using hi⟩
  have root₂ : ∀ {i}, d.isRoot i → i < d.off → c.isRoot i := by
    intro i hi hl
    rcases hi with hi | hi
    · omega
    · have := hi.2; rw [houter] at this; simpa [Ctx.interest] using this
  have hcontent : ∀ base v, (∀ i, base = .var i → i < c.top) → (m'.content base = some v ↔ m.content base = some v) := by
    intro base v hb
    cases base with
    | var i => simp only [Mem.content]; rw [ha.loc i (hb i rfl)]
    | obj a => simp only [Mem.content]; rw [ha.heap.1]
  have there : ∀ {i p l v}, i < c.top → (At m' (home i) p l v ↔ At m (home i) p l v) := by
    intro i p l v hi
    constructor <;> intro hh <;> refine hh.keep (fun base => ∀ i, base = .var i → i < c.top) ?_ (fun _ _ _ _ _ => nofun) (fun j hj => by cases hj; exact hi)
    · intro base v hb hv; exact (hcontent base v hb).mp hv
    · intro base v hb hv; exact (hcontent base v hb).mpr hv
  have hcount : ∀ a, m'.count a = m.count a := fun a => by simp only [Mem.count, ha.heap.1]
  have follow : ∀ {i p l}, i < c.top → m.follow true (home i) p = .ok l → m'.follow true (home i) p = .ok l := by
    intro i p l hi hf
    refine follow_refs hf fun q r b e ⟨l', hl'⟩ => ⟨⟨l', (there hi).mpr hl'⟩, fun hc => by rw [hcount]; exact hc⟩
  have follow' : ∀ {i p l}, i < c.top → m'.follow true (home i) p = .ok l → m.follow true (home i) p = .ok l := by
    intro i p l hi hf
    refine follow_refs hf fun q r b e ⟨l', hl'⟩ => ⟨⟨l', (there hi).mp hl'⟩, fun hc => by rw [← hcount]; exact hc⟩
  -- The variables, and the addresses that they have.
  have kind_ : ∀ {id v}, (id, v) ∈ got → id < d.width ∧ m'.loc (d.slot id) = some v := fun hg => ha.value _ _ hg
  have usable : ∀ {x}, Usable (start d) x ↔ x ∈ (start d).live := ⟨fun h => h.1, fun h => ⟨h, by simp [start]⟩⟩
  have notgiven : ∀ {id v}, id ∈ (start d).live → m'.loc (d.slot id) = some v → (∃ v', (id, v') ∈ got) ∨ v = .nil := by
    intro id v hl hv
    obtain ⟨h₁, h₂⟩ := start_live.mp hl
    cases hg : d.isGiven id with
    | true => exact .inl ((ha.given id).mp hg)
    | false =>
      right
      rw [ha.other id h₁ hg] at hv
      split at hv
      · cases hv; rfl
      · cases hv
  have mine : ∀ {id v}, id ∈ (start d).live → m'.loc (d.slot id) = some v → (id, v) ∈ got ∨ v = .nil := by
    intro id v hl hv
    rcases notgiven hl hv with ⟨v', hv'⟩ | h
    · have := (kind_ hv').2; rw [hv] at this; cases this; exact .inl hv'
    · exact .inr h
  have opens : ∀ {id v a}, (id, v) ∈ got → a ∈ v.addrs → ∃ w, Open d m' (start d) a w ∧ Points c m w a := by
    intro id v a hg hin
    obtain ⟨ls, w, ho, hfree⟩ := ha.opens a (List.mem_flatMap.mpr ⟨(id, v), hg, hin⟩)
    have hw := hlt ho.points.1
    have hw' : w.root < c.top := by rw [← hoff]; exact hw
    obtain ⟨u, hu, hd, ht⟩ := ho.content
    refine ⟨w, ⟨⟨root₁ ho.points.1, follow hw' ho.points.2⟩, fun hr => by omega, ⟨u, ((there hw').mpr ⟨follow_weaken ho.points.2, hu⟩).2, hd, ht⟩, fun r hr => ho.data r ?_, fun _ => ?_, ?_, ?_⟩, ho.points⟩
    · rw [← ha.loc _ hw']; exact hr
    · rw [houter]
      by_cases hr : c.off ≤ w.root
      · exact .inr ⟨hr, hw', .inl (ho.usable hr).1⟩
      · exact .inl ⟨by omega, ho.var (by omega)⟩
    · rintro (⟨hb, _⟩ | ⟨hr, _⟩)
      · rw [houter] at hb
        rcases hb with ⟨hb, hlt⟩ | ⟨hr, _, hb⟩
        · exact ho.bits (.inl ⟨hb, hlt⟩)
        · exact ho.bits (.inr ⟨hr, hb⟩)
      · omega
    · rw [houter]; exact core_free hfree
  have points_ : ∀ {id v a w}, (id, v) ∈ got → a ∈ v.addrs → Points d m' w a → Points c m w a ∧ w.root < d.off := by
    intro id v a w hg hin hp
    obtain ⟨w', ho, hp'⟩ := opens hg hin
    -- There is only one way to it.
    have hcounts' : Counts d m' extra := by
      refine ⟨fun a ha' => by rw [ha.heap.1]; exact hfresh a (by rw [← ha.heap.2.1]; exact ha'), fun a => ?_, fun a o ho => hdata a o (by rw [← ha.heap.1]; exact ho)⟩
      exact counts_enter ha hoff houter hcount a
    cases ho.points.unique hcounts' hp
    exact ⟨hp', hlt hp'.1⟩
  have hcounts : Counts d m' extra := by
    refine ⟨fun a ha' => by rw [ha.heap.1]; exact hfresh a (by rw [← ha.heap.2.1]; exact ha'), fun a => counts_enter ha hoff houter hcount a, fun a o ho => hdata a o (by rw [← ha.heap.1]; exact ho)⟩
  have hhas : ∀ {x w}, x ∈ (start d).live → Has d m' x w → ∃ v a, (x, v) ∈ got ∧ a ∈ v.addrs ∧ Points c m w a ∧ w.root < d.off := by
    rintro x w hx ⟨v, a, hv, hin, hp⟩
    rcases mine hx hv with hg | rfl
    · obtain ⟨h₁, h₂⟩ := points_ hg hin hp
      exact ⟨v, a, hg, hin, h₁, h₂⟩
    · cases hin
  have unique : ∀ {id v v'}, (id, v) ∈ got → (id, v') ∈ got → v = v' := fun h₁ h₂ => by
    have := (kind_ h₁).2; rw [(kind_ h₂).2] at this; cases this; rfl
  refine ⟨⟨hcounts, ⟨?_, ?_⟩, fun id hl => (start_live.mp hl).1, ?_, fun id v hl => htyped id v (start_live.mp hl).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, htyped⟩
  · intro x l z _ hl hz
    simp only [start, List.mem_map] at hl
    obtain ⟨_, _, e⟩ := hl; cases e; cases hz
  · intro q hq; simp [start] at hq
  · intro id hl
    obtain ⟨h₁, h₂⟩ := start_live.mp hl
    cases hg : d.isGiven id with
    | true => obtain ⟨v, hv⟩ := (ha.given id).mp hg; exact ⟨v, (kind_ hv).2⟩
    | false =>
      rcases h₂ with h₂ | h₂
      · rw [hg] at h₂; cases h₂
      · exact ⟨.nil, by rw [ha.other id h₁ hg, if_pos h₂]⟩
  · intro id hu hp
    obtain ⟨h₁, h₂⟩ := start_live.mp hu.1
    have hg : d.isGiven id = true := h₂.resolve_right fun h => by rw [not_pointer h.2] at hp; cases hp
    obtain ⟨v, hv⟩ := (ha.given id).mp hg
    obtain ⟨b, k, f, rfl⟩ := ha.pointer id v hv hp
    exact ⟨b, k, f, (kind_ hv).2⟩
  · intro id v hu hp hv
    rcases mine hu.1 hv with hg | rfl
    · cases hlent : (d.var id).isLent with
      | false => exact .inl (.inl (ha.data id v hg hp hlent))
      | true =>
        have hgiven := (ha.given id).mpr ⟨v, hg⟩
        by_cases hk : (d.var id).kind = .pointer
        · exact .inr ⟨⟨none, []⟩, by simp [start, hgiven, hlent, hk, (start_live.mp hu.1).1]⟩
        · exact .inl (.inr ⟨rfl, ha.still id v hg hk⟩)
    · exact .inl (.inl rfl)
  · -- Nothing has changed for the callers.
    rw [houter, hmem]
    exact respects_enter h.toInv₀.on ha.loc there follow hcount hrooted
  · rw [houter, hoff]; exact hrooted
  · intro id v a hu hv hin
    rcases mine hu.1 hv with hg | rfl
    · obtain ⟨w, ho, _⟩ := opens hg hin; exact ⟨w, ho⟩
    · cases hin
  · intro x w y hx _ hh _
    obtain ⟨_, _, _, _, _, hr⟩ := hhas hx.1 hh
    exact .inl (sep_roots fun e => by have e : w.root = d.slot y := e; simp only [Site.slot] at e; omega)
  · intro x w y b hx hy hn hh hb
    obtain ⟨v, a, h₁, h₂, h₃, _⟩ := hhas hx.1 hh
    obtain ⟨v', a', h₁', h₂', h₃', _⟩ := hhas hy.1 hb
    refine .inl (.inl ?_)
    exact flat_apart (R := fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w') (fun h w w' hw hw' => (h w' w hw' hw).symm) ha.flat h₁ h₁' (by simp [hn]) h₂ h₂' w b h₃ h₃'
  · intro x v hu hv
    rcases mine hu.1 hv with hg | rfl
    · have := flat_one ha.flat hg
      exact this.imp_of_mem fun ha' hb' h' w w' hw hw' => h' w w' (points_ hg ha' hw).1 (points_ hg hb' hw').1
    · exact .nil
  · intro x v u hu hv hin
    rcases mine hu.1 hv with hg | rfl
    · refine (ha.sources x v u hg hin).imp (fun h => h) fun ⟨w, h₁, h₂, h₃, h₄, h₅⟩ => ?_
      have hw := hlt h₁
      have hw' : w.root < c.top := by rw [← hoff]; exact hw
      refine ⟨w, root₁ h₁, fun hr => by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨l, hl⟩ := h₂; exact ⟨l, (there hw').mpr hl⟩
      · intro y _ _; exact .inl (sep_roots fun e => by have e : w.root = d.slot y := e; simp only [Site.slot] at e; omega)
      · intro y b hy _ hb
        obtain ⟨v', a', h₁', h₂', h₃', _⟩ := hhas hy.1 hb
        exact .inl (h₅ a' (List.mem_flatMap.mpr ⟨_, h₁', h₂'⟩) b h₃')
      · intro b hb
        obtain ⟨v', a', h₁', h₂', h₃', _⟩ := hhas hu.1 hb
        exact h₅ a' (List.mem_flatMap.mpr ⟨_, h₁', h₂'⟩) b h₃'
      · rintro a (ha' | ⟨q, hq, _⟩)
        · rw [houter] at ha'; exact h₃ a ha'
        · simp [start] at hq
      · intro a ha'; rw [houter] at ha'; exact h₄ a ha'
    · left
      simp only [sourcesOf, V.views, List.append_nil] at hin
      split at hin
      · simp only [List.mem_singleton] at hin; subst hin; rfl
      · cases hin
  · intro q hq; simp [start] at hq
  · intro f hf; simp [start] at hf
  · rintro q before (⟨hq, _⟩ | ⟨hq, _⟩) <;> simp [start] at hq
  · rintro q before (⟨hq, _⟩ | ⟨hq, _⟩) <;> simp [start] at hq
  · intro i v hv hb hl
    rw [houter] at hv hb
    have hi := hrooted.isVar i hv
    rw [ha.loc i hi] at hl
    rcases hb with ⟨hb, hlt'⟩ | ⟨h₁, h₂, h₃⟩
    · rcases hv with ⟨_, hv⟩ | ⟨h₁, _⟩
      · exact h.outerBits i v hv hb hl
      · omega
    · rcases hv with ⟨h', _⟩ | ⟨_, _, hv⟩
      · omega
      · refine h.allBits (i - c.off) v (by have : i < c.off + c.width := hi; omega) (not_pointer h₂) h₃ ?_
        rw [slot_sub h₁]; exact hl
  · intro x w hu hp hh
    obtain ⟨v, a, h₁, h₂, h₃, _⟩ := hhas hu.1 hh
    refine .inl ⟨w, ?_, Way.le_refl w⟩
    rw [← hcc]; exact ⟨x, v, a, h₁, hp, h₂, h₃⟩
  · intro id hid ho hl
    have hng : d.isGiven id = false := by cases hg : d.isGiven id with
      | false => rfl
      | true => exact absurd (start_live.mpr ⟨hid, .inl hg⟩) hl
    rw [ha.other id hid hng, if_neg fun h' => hl (start_live.mpr ⟨hid, .inr h'⟩)]

end Mir
