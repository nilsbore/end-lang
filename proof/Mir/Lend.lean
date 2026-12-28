import Mir.Unique
import Mir.Program

/-!
Lending parts of variables, and getting them back. Several can be lent at the same time, if the checker has made sure that they have nothing in
common.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- A function that has lent all of this. -/
def Ctx.lending (c : Ctx) (homes : List Home) : Ctx := { c with own := fun r p => ⟨r, p⟩ ∈ homes }

/-- Only `Inv.holes` is about what a function has lent. -/
theorem Inv₀.owning (h : Inv₀ c extra m s) (own : Nat → List Step → Prop) : Inv₀ { c with own } extra m s where
  counts := ⟨h.counts.fresh, h.counts.count⟩
  bound := h.bound
  owned := h.owned
  pointers := h.pointers
  dead := h.dead
  bits := h.bits
  borrowed id hu hk := by
    obtain ⟨v, hv, hc⟩ := h.borrowed id hu hk
    refine ⟨v, hv, ?_⟩
    cases hc with
    | bits h => exact .bits h
    | lent r p h₁ h₂ h₃ => exact .lent r p h₁ ⟨h₂.outside, h₂.simple, h₂.apart, h₂.clear⟩ h₃
    | place r path p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r path p h₁ h₂ h₃ h₄ h₅ h₆
    | left r p h₁ h₂ h₃ h₄ h₅ h₆ => exact .left r p h₁ h₂ h₃ h₄ h₅ h₆
  around := ⟨h.around.loc, h.around.holds, h.around.alone, h.around.hole⟩
  alone := h.alone
  cases := h.cases

/-- Nothing that can still be used, and nothing that is still known, has to do with this place. -/
structure Shut (c : Context) (s : State) (place : Place) : Prop where
  alone : ∀ q ∈ s.alone, place.contains q = false ∧ ∀ id, place.root = some id → q.isIndexedBy id = false
  cases : ∀ f ∈ s.cases, place.contains f.1 = false ∧ ∀ id, place.root = some id → f.1.isIndexedBy id = false
  loans : ∀ x loan, (x, loan) ∈ s.loans → loan.kind = .like → Usable s x → loan.conflicts place .write = false

theorem Shut.after (s : State) (place : Place) : Shut c ((touch c s place .write).changed place) place := by
  obtain ⟨hw, hconf⟩ := touch_spec (c := c) s place .write
  refine ⟨fun q hq => changed_still hq, fun f hf => ?_, fun x loan hl _ hu => hconf x loan (invalidate_loans _ _ _ _ hl) hu⟩
  have := (List.mem_filter.mp hf).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  refine ⟨this.1, fun id hid => ?_⟩
  simpa [hid] using this.2

/-- Put something else into a place that the checker has shut. What was there can also be missing. -/
theorem change_sound {new old : V} (hI : Inv c (fun a => extra a + occ a new) m s) {place : Place} {id : Nat} (hroot : place.root = some id)
    (hu : Usable s id) (hk : (c.var id).kind ≠ .borrowed) (hshut : Shut c s place) {p : List Step} (hfit : Fits anyIndex place.path p) {loc : Loc}
    (hl : m.follow true ⟨.var id, []⟩ p = .ok loc) (hv : m.at? loc = .ok old) (htag : ∀ t, old ≠ .tag t)
    (hbits : c.counted (c.var id).ty = false → ∀ a, occ a new = 0) :
    ∃ m', m.put loc new = .ok m' ∧ Changed m m' loc new ∧ Inv₀ c (fun a => extra a + occ a old) m' s ∧ m'.pending = m.pending ∧
      (∀ a, m'.count a = m.count a) ∧ (∀ i, i ≠ id → m'.loc i = m.loc i) ∧
      (∀ x q w, Usable s x → (x = id → relation q p = .disjoint) → Holds m x q w → Holds m' x q w) ∧
      (∀ r q q₁ r' b, c.isRoot r → simple q → (r = id → ¬ p <+: q) → q ++ [.inside] = q₁ ++ .inside :: r' → Holds m r q₁ (.ref b) → Holds m' r q₁ (.ref b)) := by
  have hid : c.isRoot id := Ctx.isRoot_own (hI.bound id hu.1) hk
  have hbase := root_of_follow hI.counts hid hl hv
  have hhere : Holds m id p old := ⟨loc, follow_weaken hl, hv⟩
  obtain ⟨m', hput, hchanged, howners, hcount, hsize, hpend, hfresh, hother, hsome⟩ := put_effect (c := c) (new := new) hI.counts.fresh hbase hv
  have apart : ∀ {q w}, relation q p = .disjoint → Holds m id q w → Holds m' id q w := by
    rintro q w hr ⟨l, hf, hlv⟩
    obtain ⟨e₁, e₂⟩ := follow_change hI.counts hid hid hl hchanged hf hlv fun _ => hr
    exact ⟨l, e₁, e₂⟩
  have others : ∀ {r q w}, r ≠ id → c.isRoot r → Holds m r q w → Holds m' r q w := by
    rintro r q w hr hri ⟨l, hf, hlv⟩
    obtain ⟨e₁, e₂⟩ := follow_change hI.counts hid hri hl hchanged hf hlv fun h' => absurd h'.symm hr
    exact ⟨l, e₁, e₂⟩
  have hstay : ∀ x r path p₀ q v w, Usable s x → (x, ⟨.like, ⟨some r, path⟩⟩) ∈ s.loans → Fits anyIndex path p₀ → c.isRoot r → Holds m r p₀ v →
      Holds m r (p₀ ++ q) w → Holds m' r (p₀ ++ q) w := by
    intro x r path p₀ q v w hux hmem hfit' hri hv₀ hh
    by_cases hr : r = id
    · subst hr
      have hno := hshut.loans x _ hmem rfl hux
      simp only [Loan.conflicts, Bool.or_eq_false_iff, Place.overlaps, hroot, decide_true, Bool.true_and, decide_eq_false_iff_not, ne_eq,
        Classical.not_not] at hno
      have := (fits_disjoint hfit' hfit hno.1).resolve_right (relation_clear hfit'.simple hfit.simple hv₀ hhere)
      exact apart (relation_more q this) hh
    · exact others hr hri hh
  have base : ∀ i, loc.base = .var i → i = id := by
    intro i hi
    rcases follow_split hl with ⟨h₁, _⟩ | ⟨_, a, _, h₁, _⟩
    · rw [h₁] at hi; cases hi; rfl
    · rw [h₁] at hi; cases hi
  refine ⟨m', hput, hchanged, ?_, hpend, hcount, fun i hi => hother i fun hb => hi (base i hb), ?_, ?_⟩
  · refine changed_inv hI hu.1 (hI.bound id hu.1) hk hfit.simple hl hv hchanged howners hcount hsize hpend hfresh hother hsome hbits (Weaker.refl _) ?_ ?_ ?_ hstay
    · intro q hq q' hr hfit' hpre
      have := contains_of_prefix (p := place) (q := q) (by rw [hroot, hr]) hfit hfit' hpre
      rw [(hshut.alone q hq).1] at this; cases this
    · rintro f (hf | hf) hx
      · rw [(hshut.alone f hf).2 id hroot] at hx; cases hx
      · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
        rw [(hshut.cases f' hf').2 id hroot] at hx; cases hx
    · intro f hf hr before q t hb hfit' hh
      have hsimple : simple (q ++ [Step.field 0]) := (hfit'.append (.field (n := 0) .nil)).simple
      rcases paths_cases hsimple hfit.simple hh hhere with hr' | hpre | ⟨x, t', e⟩
      · exact apart hr' hh
      · exfalso
        obtain ⟨t', ht⟩ := hpre
        cases t' with
        | nil => simp at ht; subst ht; exact htag t (hhere.unique hh)
        | cons x t' => exact tag_end (fun y hy => hfit.simple y (by rw [← ht]; simp only [List.mem_append]; exact .inr hy)) hh (by rw [ht]; exact hhere)
      · exfalso
        have hpre : p <+: q := by
          rcases List.append_eq_append_iff.mp e with ⟨y, h₃, h₄⟩ | ⟨y, h₃, h₄⟩
          · exact ⟨[], by cases y with
              | nil => simp at h₃; simp [h₃]
              | cons z y => simp at h₄⟩
          · exact ⟨y, h₃.symm⟩
        obtain ⟨more, hmore⟩ := hb
        have := contains_of_prefix (p := place) (q := ⟨some id, before⟩) hroot hfit hfit' hpre
        have := contains_more (t := more) this
        rw [hmore, show (⟨some id, f.1.path⟩ : Place) = f.1 by rw [← hr], (hshut.cases f hf).1] at this; cases this
  · intro x q w hux hd hh
    by_cases hx : x = id
    · subst hx; exact apart (hd rfl) hh
    · refine hI.view hux (fun hkx => hother x fun hb => hx (base x hb)) (fun r p₀ hfrom ⟨v, h₁, h₂⟩ => ?_) hh
      have stay : ∀ q w, Holds m r (p₀ ++ q) w → Holds m' r (p₀ ++ q) w := by
        intro q w hq
        by_cases hr : r = id
        · rcases hfrom with ⟨rfl, _⟩ | ⟨_, hri, hr' | ⟨_, path, hloan, hfit'⟩ | ⟨_, _, hdead⟩⟩
          · exact absurd hr hx
          · have := hI.bound id hu.1; omega
          · exact hstay x r path p₀ q v w hux hloan hfit' hri h₂ hq
          · rw [hr] at hdead; exact absurd hu.1 hdead
        · exact others hr hfrom.root hq
      exact ⟨⟨v, h₁, by simpa using stay [] v (by simpa using h₂)⟩, stay _ _⟩
  · intro r q q₁ r' b hr hsq hn e hb
    exact still_there hI.counts hid hfit.simple hl hv hchanged hr hsq hn e hb

/-- The way to a place is the same, if everything on it is still there and has one owner. -/
theorem follow_true_keep {r : Nat} {p : List Step} {l : Loc} (hf : m.follow true ⟨.var r, []⟩ p = .ok l)
    (hk : ∀ q r' b, p = q ++ .inside :: r' → Holds m r q (.ref b) → m.count b = 1 → Holds m' r q (.ref b) ∧ m'.count b = 1) :
    m'.follow true ⟨.var r, []⟩ p = .ok l := by
  have hc := follow_counts hf
  have key : ∀ (p₂ p₁ : List Step) (l₁ : Loc), p = p₁ ++ p₂ → m.follow false ⟨.var r, []⟩ p₁ = .ok l₁ → m'.follow false ⟨.var r, []⟩ p₁ = .ok l₁ →
      m.follow false l₁ p₂ = .ok l → m'.follow false l₁ p₂ = .ok l := by
    intro p₂
    induction p₂ with
    | nil => intro _ _ _ _ _ h; exact h
    | cons st p₂ ih =>
      intro p₁ l₁ e h₁ h₁' h₂
      cases st with
      | field n =>
        simp only [Mem.follow] at h₂ ⊢
        exact ih (p₁ ++ [.field n]) _ (by simp [e]) (by rw [follow_append, h₁]; rfl) (by rw [follow_append, h₁']; rfl) h₂
      | inside =>
        obtain ⟨b, hb, h₃⟩ := follow_inside h₂
        obtain ⟨⟨l₂, h₄, h₅⟩, _⟩ := hk p₁ p₂ b e ⟨l₁, h₁, hb⟩ (hc p₁ p₂ b e ⟨l₁, h₁, hb⟩)
        rw [h₁'] at h₄; cases h₄
        simp only [Mem.follow, bind, Except.bind, h₅, Bool.false_and, Bool.false_eq_true, if_false]
        exact ih (p₁ ++ [.inside]) ⟨.obj b, []⟩ (by simp [e]) (by rw [follow_append, h₁]; simp [Except.bind, Mem.follow, bind, hb, pure, Except.pure])
          (by rw [follow_append, h₁']; simp [Except.bind, Mem.follow, bind, h₅, pure, Except.pure]) h₃
      | value | part | element => cases h₂
  have hf' := key p [] _ rfl rfl rfl (follow_weaken hf)
  refine follow_sole hf' fun q r' b e hb => ?_
  obtain ⟨b', hb'⟩ := on_the_way (follow_weaken hf) e
  obtain ⟨h₁, h₂⟩ := hk q r' b' e hb' (hc q r' b' e hb')
  have := h₁.unique hb; cases this; exact h₂

/-- A place that is lent right now. -/
structure There (c : Ctx) (m : Mem) (s : State) (place : Place) (home : Home) : Prop where
  root : place.root = some home.root
  fit : Fits anyIndex place.path home.path
  usable : Usable s home.root
  holder : (c.var home.root).kind ≠ .borrowed
  shut : Shut c s place
  hole : ∃ l, m.follow true ⟨.var home.root, []⟩ home.path = .ok l ∧ m.at? l = .ok .lent
  /-- The checker knows that nobody else sees what is on the way. -/
  before : ∀ q r, home.path = q ++ .inside :: r → Known c m s home.root q

/-- What was a fact about a caller or an own place is still one. -/
theorem known_keep {i : Nat} {q : List Step} (h : Known c m s i q) (hfit : ∀ place ∈ s.alone, Fits m.now place.path q → Fits m'.now place.path q)
    (hs : Sole m i q → Sole m' i q) : Known c m' s i q :=
  h.imp (fun ⟨place, h₁, h₂, h₃, h₄, h₅⟩ => ⟨place, h₁, h₂, h₃, hfit place h₁ h₄, hs h₅⟩) id

theorem relation_symm : ∀ {p q : List Step}, relation p q = .disjoint → relation q p = .disjoint := by
  intro p
  induction p with
  | nil => intro q h; simp [relation] at h
  | cons s p ih =>
    intro q h
    cases q with
    | nil => simp [relation] at h
    | cons t q => cases s <;> cases t <;> simp only [relation] at h ⊢ <;> (try (repeat' (split at h))) <;> first | (exact ih h) | (simp_all; done) | (simp_all; intro h'; exact absurd h'.symm (by assumption))

/-- Places that the checker keeps apart have no paths in common. -/
theorem overlaps_free {a b : Place} {id : Nat} (ha : a.root = some id) (hb : b.root = some id) (h : a.overlaps b = false) {p q : List Step}
    (hp : Fits anyIndex a.path p) (hq : Fits anyIndex b.path q) : ¬ p <+: q ∧ ¬ q <+: p := by
  simp only [Place.overlaps, ha, hb, decide_true, Bool.true_and, decide_eq_false_iff_not, ne_eq, Classical.not_not] at h
  constructor
  · intro hpre
    rcases fits_prefix hp hq hpre with h' | h' <;> rw [h] at h' <;> cases h'
  · intro hpre
    have := relation_symm h
    rcases fits_prefix hq hp hpre with h' | h' <;> rw [this] at h' <;> cases h'

/-- Every pointer on the way to a place that can be changed is one that the checker knows to have no other owners. -/
theorem way_known {id : Nat} (rest before : List Step) {loc : Loc} {ty : Nat} {q₀ t : List Step}
    (hg : m.go c false ⟨.var id, []⟩ (c.var id).ty before = .ok loc) (ht : typeAt c (c.var id).ty before = some ty) (hq₀ : Fits m.now before q₀)
    (ha : aloneOnTheWay c s id before rest = true) (hok : ∃ l, m.go c false loc ty rest = .ok l) (htr : m.trail c loc ty rest = .ok t) :
    ∀ q r, t = q ++ .inside :: r → ∃ place ∈ s.alone, place.root = some id ∧ Fits m.now place.path (q₀ ++ q) := by
  induction rest generalizing before loc ty q₀ t with
  | nil => intro q r e; cases htr; simp at e
  | cons step rest ih =>
    simp only [aloneOnTheWay, Bool.and_eq_true] at ha
    obtain ⟨h₁, h₂⟩ := ha
    obtain ⟨l, hl⟩ := hok
    simp only [Mem.go] at hl
    simp only [Mem.trail] at htr
    cases hst : stepType c ty step with
    | none => rw [hst] at hl; cases hl
    | some next =>
      simp only [hst, bind, Except.bind] at hl htr
      cases hs : m.step c false loc ty step with
      | error e => rw [hs] at hl; cases hl
      | ok loc' =>
        rw [hs] at hl
        obtain ⟨q₁, hfit₁, _, hplain⟩ := step_ok hs
        rw [hplain, hs] at htr
        dsimp only at htr hl
        cases ht' : m.trail c loc' next rest with
        | error e => rw [ht'] at htr; cases htr
        | ok t₂ =>
          rw [ht'] at htr
          cases htr
          have hnext := ih (before ++ [step]) (loc := loc') (ty := next) (q₀ := q₀ ++ q₁) (t := t₂)
            (by rw [go_last false _ ht step hst, hg]; exact hs) (by rw [typeAt_append, ht]; simp [typeAt, hst]) (hq₀.append hfit₁) h₂ ⟨l, hl⟩ ht'
          intro q r e
          -- The pointer is in this step, or after it.
          have here : (⟨some id, before⟩ : Place) ∈ s.alone → ∃ place ∈ s.alone, place.root = some id ∧ Fits m.now place.path (q₀ ++ []) :=
            fun h => ⟨_, h, rfl, by simpa using hq₀⟩
          have later : ∀ q', q = q₁ ++ q' → t₂ = q' ++ .inside :: r → ∃ place ∈ s.alone, place.root = some id ∧ Fits m.now place.path (q₀ ++ q) := by
            intro q' e₁ e₂
            obtain ⟨place, h₃, h₄, h₅⟩ := hnext q' r e₂
            exact ⟨place, h₃, h₄, by rw [e₁, ← List.append_assoc]; exact h₅⟩
          rcases List.append_eq_append_iff.mp e with ⟨x, h₃, h₄⟩ | ⟨x, h₃, h₄⟩
          · exact later x h₃ h₄
          · -- It is in this step, which starts with it.
            have hempty : x ≠ [] → q = [] ∧ (⟨some id, before⟩ : Place) ∈ s.alone := by
              intro hx
              cases x with
              | nil => exact absurd rfl hx
              | cons z x =>
                simp only [List.cons_append, List.cons.injEq] at h₄
                obtain ⟨rfl, _⟩ := h₄
                cases step with
                | inside =>
                  cases hplain
                  cases q with
                  | nil => exact ⟨rfl, by simpa using h₁⟩
                  | cons a q => simp at h₃
                | field n => cases hplain; cases q <;> simp at h₃
                | value k n => cases hplain; cases q <;> simp at h₃
                | part k => cases hplain; simp at h₃
                | element i =>
                  simp only [Mem.plainStep, bind, Except.bind] at hplain
                  cases hi : m.index i with
                  | error e => rw [hi] at hplain; cases hplain
                  | ok n =>
                    rw [hi] at hplain
                    dsimp only at hplain
                    split at hplain
                    · rename_i hshape
                      cases hplain
                      have : q = [] := by
                        cases q with
                        | nil => rfl
                        | cons a q =>
                          simp only [List.cons_append, List.cons.injEq] at h₃
                          obtain ⟨_, h₃⟩ := h₃
                          cases q <;> simp at h₃
                      refine ⟨this, ?_⟩
                      cases hw : walk c s id before.reverse with
                      | error e => rw [hw] at h₁; cases h₁
                      | ok res =>
                        obtain ⟨ty', known⟩ := res
                        have := walk_type hw
                        rw [ht] at this; cases this
                        rw [hw] at h₁
                        simp only [hshape] at h₁
                        simpa using h₁
                    · cases hplain
                      cases q <;> simp at h₃
            by_cases hx : x = []
            · subst hx
              simp at h₃ h₄
              exact later [] (by simp [h₃]) (by simpa using h₄.symm)
            · obtain ⟨hq, hin⟩ := hempty hx
              subst hq; exact here hin

theorem set_hole {v old : V} {p q : List Nat} (hp : v.get p = some old) (h : (v.set p .lent).get q = some .lent) : v.get q = some .lent ∨ q = p := by
  induction p generalizing v q with
  | nil =>
    cases q with
    | nil => exact .inr rfl
    | cons n q => simp [V.set, V.get, V.field] at h
  | cons n p ih =>
    simp only [V.get, Option.bind_eq_some_iff] at hp
    obtain ⟨part, hf, hp⟩ := hp
    simp only [V.set, hf] at h
    cases q with
    | nil =>
      have h : v.setField n (part.set p .lent) = .lent := by simpa [V.get] using h
      cases v with
      | cons x t => cases n <;> simp [V.setField] at h
      | num | tag | code | lent | ref | nil => simp [V.field] at hf
    | cons k q =>
      simp only [V.get, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨w, h₁, h₂⟩ := h
      by_cases hk : k = n
      · subst hk
        rw [field_setField hf] at h₁; cases h₁
        rcases ih hp h₂ with h' | rfl
        · exact .inl ⟨part, hf, h'⟩
        · exact .inr rfl
      · rw [field_setField_other hk] at h₁; exact .inl ⟨w, h₁, h₂⟩

/-- A place that is lent stays so while something else changes. -/
theorem There.keep {place other : Place} {home : Home} (h : There c m s other home) {id : Nat} (hroot : place.root = some id) {p : List Step}
    (hfit : Fits anyIndex place.path p) (hshut : Shut c s place) (hdisjoint : other.overlaps place = false) {old : V} (hhere : Holds m id p old)
    (hcount : ∀ a, m'.count a = m.count a) (hother : ∀ i, i ≠ id → m'.loc i = m.loc i)
    (hview : ∀ x q w, Usable s x → (x = id → relation q p = .disjoint) → Holds m x q w → Holds m' x q w)
    (hstill : ∀ r q q₁ r' b, c.isRoot r → simple q → (r = id → ¬ p <+: q) → q ++ [.inside] = q₁ ++ .inside :: r' → Holds m r q₁ (.ref b) → Holds m' r q₁ (.ref b))
    (hbound : home.root < c.width) : There c m' s other home := by
  have hr : c.isRoot home.root := Ctx.isRoot_own hbound h.holder
  obtain ⟨l, hl, hlv⟩ := h.hole
  have hno : ∀ q r, home.path = q ++ .inside :: r → home.root = id → ¬ p <+: q := by
    intro q r e hid hpre
    exact (overlaps_free (by rw [h.root, hid]) hroot hdisjoint h.fit hfit).2 (hpre.trans ⟨.inside :: r, e.symm⟩)
  have hsimple : ∀ q r, home.path = q ++ .inside :: r → simple q := fun q r e x hx => h.fit.simple x (by rw [e]; simp [hx])
  have hway := follow_true_keep (m' := m') hl fun q r b e hb hone =>
    ⟨hstill _ q q [] b hr (hsimple q r e) (hno q r e) rfl hb, by rw [hcount]; exact hone⟩
  refine ⟨h.root, h.fit, h.usable, h.holder, h.shut, ⟨l, hway, ?_⟩, fun q r e => ?_⟩
  · have hh := hview home.root home.path .lent h.usable (fun hid => ?_) ⟨l, follow_weaken hl, hlv⟩
    · obtain ⟨l', h₁, h₂⟩ := hh
      rw [follow_weaken hway] at h₁; cases h₁; exact h₂
    · have hrel : relation (bare other.path) (bare place.path) = .disjoint := by
        simpa [Place.overlaps, h.root, hroot, hid] using hdisjoint
      exact (fits_disjoint h.fit hfit hrel).resolve_right (relation_clear h.fit.simple hfit.simple ⟨l, by rw [← hid]; exact follow_weaken hl, hlv⟩ hhere)
  · refine known_keep (h.before q r e) (fun fact hin hf => hf.still fun j hj _ => hother j ?_) fun hs => ?_
    · rintro rfl
      have := (hshut.alone fact hin).2 j hroot
      rw [indexed_iff.mpr hj] at this; cases this
    · exact hs.keep fun q₁ r₁ b e₁ hb hone => ⟨hstill _ q q₁ r₁ b hr (hsimple q r e) (hno q r e) e₁ hb, by rw [hcount]; exact hone⟩

/-- What else is known about the memory after a part was lent or came back. -/
structure Else (c : Ctx) (m m' : Mem) (s : State) (place : Place) : Prop where
  view : ∀ other x q w, other.root = some x → Fits anyIndex other.path q → Usable s x → place.overlaps other = false → Holds m x q w → Holds m' x q w
  there : ∀ other home, There c m s other home → other.overlaps place = false → home.root < c.width → There c m' s other home
  pending : m'.pending = m.pending

/-- To take the value out of a place that the checker has shut. -/
theorem takeOut_sound {homes : List Home} (h : Inv (c.lending homes) extra m s) {place : Place} {id : Nat} (hroot : place.root = some id)
    (hk : (c.var id).kind ≠ .borrowed) (hu : Usable s id) (hshut : Shut c s place) (hfree : Free (c.lending homes) id place.path) {loc : Loc} {p' : List Step}
    (hfit : Fits anyIndex place.path p') (hl : m.follow true ⟨.var id, []⟩ p' = .ok loc) (hfine : Fine m loc.base)
    (hknown : ∀ q r, p' = q ++ .inside :: r → ∃ fact ∈ s.alone, fact.root = some id ∧ Fits m.now fact.path q) :
    (∀ e, m.takeOut loc ⟨id, p'⟩ = .error e → e ≠ .memory) ∧ ∀ m' v home, m.takeOut loc ⟨id, p'⟩ = .ok (m', v, home) →
      Inv (c.lending (home :: homes)) (fun a => extra a + occ a v) m' s ∧ v.whole = true ∧ There c m' s place home ∧ Else c m m' s place := by
  have hid := h.bound id hu.1
  obtain ⟨huerr, huok⟩ := use_sound (c := c.lending homes) h hu hfree hfit (follow_weaken hl) hfine
  simp only [Mem.takeOut, bind, Except.bind]
  cases hv : m.use loc with
  | error e => exact ⟨fun e' h' => (by cases h'; exact huerr e hv), fun _ _ _ h' => by cases h'⟩
  | ok v =>
    obtain ⟨hat, hwhole⟩ := huok v hv
    dsimp only
    by_cases htag : ∃ t, v = .tag t
    · obtain ⟨t, rfl⟩ := htag
      exact ⟨fun e' h' => (by cases h'; nofun), fun _ _ _ h' => by cases h'⟩
    have hhere : Holds m id p' v := ⟨loc, follow_weaken hl, hat⟩
    obtain ⟨m', hput, hchanged, hcore, hpend, hcount, hother, hview, hstill⟩ :=
      change_sound (c := c.lending homes) (new := .lent) (by simpa [occ] using h) hroot hu hk hshut hfit hl hat (fun t ht => htag ⟨t, ht⟩) (fun _ _ => rfl)
    have goal : ∀ m₁ v₁ home, (Except.ok (m', v, Home.mk id p') : Run (Mem × V × Home)) = .ok (m₁, v₁, home) →
        Inv (c.lending (home :: homes)) (fun a => extra a + occ a v₁) m₁ s ∧ v₁.whole = true ∧ There c m₁ s place home ∧ Else c m m₁ s place := by
      rintro _ _ _ ⟨⟩
      -- The place itself.
      have hway : ∀ {r : Nat} {q₀ : List Step} {l : Loc}, c.isRoot r → simple q₀ → (r = id → ∀ q r', q₀ = q ++ .inside :: r' → ¬ p' <+: q) →
          m.follow true ⟨.var r, []⟩ q₀ = .ok l → m'.follow true ⟨.var r, []⟩ q₀ = .ok l := by
        intro r q₀ l hr hs hn hl
        refine follow_true_keep hl fun q r' b e hb hone => ⟨hstill _ q q [] b hr (fun x hx => hs x (by rw [e]; simp [hx])) (fun hid => hn hid q r' e) rfl hb, by rw [hcount]; exact hone⟩
      have hroot' : c.isRoot id := Ctx.isRoot_own hid hk
      have hself := hway hroot' hfit.simple (fun _ q r' e hpre => by have := hpre.length_le; rw [e] at this; simp at this; omega) hl
      have hhole : m'.at? loc = .ok .lent := by
        obtain ⟨x, hx, hg⟩ := at_ok hat
        exact at_of (hchanged.here x hx) (get_set hg _)
      refine ⟨⟨hcore.owning _, fun l hlent => ?_⟩, hwhole, ⟨hroot, hfit, hu, hk, hshut, ⟨loc, hself, hhole⟩, fun q r e => ?_⟩, ?_⟩
      · -- What is missing was missing before, or is this.
        have hold : m.at? l = .ok .lent ∨ l = loc := by
          obtain ⟨x, hx, hg⟩ := at_ok hlent
          obtain ⟨y, hy, hgy⟩ := at_ok hat
          by_cases hb : l.base = loc.base
          · rw [hb, hchanged.here y hy] at hx; cases hx
            rcases set_hole hgy hg with h' | h'
            · exact .inl (at_of (by rw [hb]; exact hy) h')
            · right; cases l; cases loc; simp_all
          · rw [hchanged.same _ hb] at hx; exact .inl (at_of hx hg)
        rcases hold with hold | rfl
        · obtain ⟨r, q₀, hh, hr, hs, hf⟩ := h.holes l hold
          refine ⟨r, q₀, ?_, hr, hs, hway hr hs (fun hrid q r' e hpre => ?_) hf⟩
          · exact hh.imp (fun h' => List.mem_cons_of_mem _ h') fun h' => h'
          · rcases hh with hh | ⟨hw, _⟩
            · exact ((hfree r q₀ hh).2 hrid p' hfit).2 (hpre.trans ⟨.inside :: r', e.symm⟩)
            · subst hrid; exact absurd hid (Nat.not_lt.mpr hw)
        · exact ⟨id, p', .inl (List.mem_cons_self ..), hroot', hfit.simple, hself⟩
      · obtain ⟨fact, hin, hr, hf⟩ := hknown q r e
        obtain ⟨i, q', hi, _, _, hf', hsole⟩ := h.alone fact hin
        rw [hr] at hi; cases hi
        obtain ⟨b, hb⟩ := on_the_way (follow_weaken hl) e
        obtain ⟨b', hb'⟩ := hsole.1
        have : q = q' := hf.unique hf' hb hb'
        subst this
        refine .inl ⟨fact, hin, hr, hid, hf.still fun j hj _ => hother j ?_, hsole.keep fun q₁ r₁ b₁ e₁ hb₁ hone => ⟨?_, by rw [hcount]; exact hone⟩⟩
        · rintro rfl
          have := (hshut.alone fact hin).2 j hroot
          rw [indexed_iff.mpr hj] at this; cases this
        · refine hstill _ q q₁ r₁ b₁ hroot' hf.simple (fun _ hpre => ?_) e₁ hb₁
          have := hpre.length_le; have e : p' = q ++ .inside :: r := e; rw [e] at this; simp at this; omega
      · refine ⟨fun other x q w hx hfq hux hd hh => hview x q w hux (fun hxid => ?_) hh, fun other home ht hd hb => ?_, hpend⟩
        · subst hxid
          have hrel : relation (bare place.path) (bare other.path) = .disjoint := by simpa [Place.overlaps, hroot, hx] using hd
          exact (fits_disjoint hfq hfit (relation_symm hrel)).resolve_right (relation_clear hfq.simple hfit.simple hh hhere)
        · exact ht.keep hroot hfit hshut hd hhere hcount hother hview hstill hb
    rw [hput]
    cases v with
    | tag t => exact absurd ⟨t, rfl⟩ htag
    | num | code | lent | ref | nil | cons => exact ⟨fun e' h' => (by cases h'), fun m₁ v₁ home h' => goal m₁ v₁ home h'⟩

/-- A place that can be lent: one that can be changed, or what a function has got itself. -/
def CanLend (c : Context) (s : State) (place : Place) : Prop :=
  (∃ ty, Mir.write c s place = .ok ty) ∨ ∃ id k, place = ⟨some id, [.value 0 k]⟩ ∧ c.isLentVar id = true ∧ Usable s id

theorem lentVar_kind {id : Nat} (h : c.isLentVar id = true) : (c.var id).kind = .pointer := by
  simp only [Context.isLentVar, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- To lend a place that the checker has shut. -/
theorem lendOne_sound {homes : List Home} (h : Inv (c.lending homes) extra m s) {place : Place} (hw : CanLend c s place)
    (hshut : Shut c s place) (hfree : ∀ id, place.root = some id → Free (c.lending homes) id place.path) :
    (∀ e, m.lendOne c place = .error e → e ≠ .memory) ∧ ∀ m' v home, m.lendOne c place = .ok (m', v, home) →
      Inv (c.lending (home :: homes)) (fun a => extra a + occ a v) m' s ∧ v.whole = true ∧ There c m' s place home ∧ Else c m m' s place := by
  have part : ∀ {id k}, place = ⟨some id, [.value 0 k]⟩ → Usable s id → (c.var id).kind ≠ .borrowed →
      (∀ e, m.takeOut ⟨.var id, [k + 1]⟩ ⟨id, [.field (k + 1)]⟩ = .error e → e ≠ .memory) ∧
      ∀ m' v home, m.takeOut ⟨.var id, [k + 1]⟩ ⟨id, [.field (k + 1)]⟩ = .ok (m', v, home) →
      Inv (c.lending (home :: homes)) (fun a => extra a + occ a v) m' s ∧ v.whole = true ∧ There c m' s place home ∧ Else c m m' s place := by
    rintro id k rfl hu hk
    refine takeOut_sound h rfl hk hu hshut (hfree id rfl) (.value .nil) rfl ?_ fun q r e => ?_
    · obtain ⟨v, hv, ho⟩ := h.fine hu; exact ⟨v, hv, ho⟩
    · cases q with
      | nil => cases e
      | cons x q => cases q <;> cases e
  rcases hw with ⟨ty, hw⟩ | ⟨id, k, rfl, hlent, hu⟩
  · obtain ⟨id, hroot, hk, hu, hlerr, hlok⟩ := write_sound (c := c.lending homes) h hfree hw
    simp only [Mem.lendOne, hroot]
    split
    · rename_i k hlent hpath
      exact part (by cases place; simp_all) hu hk
    · simp only [bind, Except.bind]
      cases hloc : m.locate c true place with
      | error e => exact ⟨fun e' h' => (by cases h'; exact hlerr e hloc), fun _ _ _ h' => by cases h'⟩
      | ok loc =>
        obtain ⟨hfine, p, hfit, hl⟩ := hlok loc hloc
        dsimp only
        -- The way there without looking at owners.
        have hwrite := hw
        unfold Mir.write at hwrite
        rw [hroot] at hwrite
        obtain ⟨_, h₁⟩ := ok_if hwrite
        obtain ⟨_, _, h₃⟩ := ok_bind h₁
        obtain ⟨ha, _⟩ := ok_if h₃
        have ha : aloneOnTheWay c s id [] place.path = true := by simpa using ha
        have same := go_alone (c := c.lending homes) h place.path [] (loc := ⟨.var id, []⟩) (ty := (c.var id).ty) rfl rfl ha
        have hgo : m.go c false ⟨.var id, []⟩ (c.var id).ty place.path = .ok loc := by
          rw [locate_ok hroot] at hloc
          exact same.symm.trans hloc
        obtain ⟨p', htrail, hfit', hl'⟩ := trail_ok hgo
        obtain ⟨huerr, huok⟩ := use_sound (c := c.lending homes) h hu (hfree id hroot) hfit.any (follow_weaken hl) hfine
        rw [htrail]
        dsimp only
        cases hv : m.use loc with
        | error e =>
          simp only [Mem.takeOut, bind, Except.bind, hv]
          exact ⟨fun e' h' => (by cases h'; exact huerr e hv), fun _ _ _ h' => by cases h'⟩
        | ok v =>
          have hhere : Holds m id p v := ⟨loc, follow_weaken hl, (huok v hv).1⟩
          have : p' = p := hfit'.unique hfit ⟨loc, hl', (huok v hv).1⟩ hhere
          subst this
          have hknown := way_known (c := c.lending homes) place.path [] rfl rfl .nil ha ⟨loc, hgo⟩ htrail
          exact takeOut_sound h hroot hk hu hshut (hfree id hroot) hfit.any hl hfine fun q r e => by simpa using hknown q r e
  · simp only [Mem.lendOne, hlent]
    exact part rfl hu (by rw [lentVar_kind hlent]; nofun)

/-- The owners in what is lent. -/
def lentOwners (a : Nat) (args : List Arg) (vs : List V) : List Nat :=
  List.zipWith (fun arg v => match arg with | .mut _ => occ a v | _ => 0) args vs

theorem Inv.sameHoles {a b : List Home} (h : Inv (c.lending a) extra m s) (hab : ∀ x, x ∈ a → x ∈ b) : Inv (c.lending b) extra m s :=
  ⟨h.toInv₀.owning _, fun l hl => by
    obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := h.holes l hl
    exact ⟨r, p, hh.imp (hab _) fun h => h, h₁, h₂, h₃⟩⟩

theorem overlaps_symm {a b : Place} (h : a.overlaps b = false) : b.overlaps a = false := by
  simp only [Place.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq, Classical.not_not] at h ⊢
  rcases h with h | h
  · exact .inl fun h' => h h'.symm
  · exact .inr (relation_symm h)

theorem free_of {done : List (Place × Home)} (hdone : ∀ d ∈ done, There c m s d.1 d.2) {place : Place} (hk : ∀ id, place.root = some id → (c.var id).kind ≠ .borrowed)
    (hd : ∀ d ∈ done, d.1.overlaps place = false) : ∀ id, place.root = some id → Free (c.lending (done.map (·.2))) id place.path := by
  intro id hroot r p hown
  obtain ⟨⟨other, home⟩, hin, hhome⟩ := List.mem_map.mp hown
  dsimp only at hhome; subst hhome
  have ht := hdone _ hin
  refine ⟨hk id hroot, fun hr q hq => ?_⟩
  subst hr
  exact overlaps_free ht.root hroot (hd _ hin) ht.fit hq

/-- To lend all `mut` arguments, one after the other. -/
theorem lend_sound {args : List Arg} {vs : List V} (hlen₀ : vs.length = args.length) {done : List (Place × Home)}
    (h : Inv (c.lending (done.map (·.2))) extra m s) (hdone : ∀ d ∈ done, There c m s d.1 d.2)
    (hargs : ∀ place, Arg.mut place ∈ args → CanLend c s place ∧ Shut c s place ∧ (∀ id, place.root = some id → (c.var id).kind ≠ .borrowed) ∧
      ∀ d ∈ done, d.1.overlaps place = false)
    (hpairs : (args.filterMap (·.mut?)).Pairwise fun a b => a.overlaps b = false) :
    (∀ e, m.lend c args vs = .error e → e ≠ .memory) ∧ ∀ m' vs' homes, m.lend c args vs = .ok (m', vs', homes) →
      ∃ out : List (Place × Home), out.map (·.1) = args.filterMap (·.mut?) ∧ out.map (·.2) = homes.filterMap id ∧
        Inv (c.lending ((out ++ done).map (·.2))) (fun a => extra a + (lentOwners a args vs').sum) m' s ∧ (∀ d ∈ out ++ done, There c m' s d.1 d.2) ∧
        m'.pending = m.pending ∧ vs'.length = args.length ∧ homes.length = args.length ∧
        (∀ (i : Nat) arg, args[i]? = some arg → ∃ v v' home, vs[i]? = some v ∧ vs'[i]? = some v' ∧ homes[i]? = some home ∧
          ((∃ place, arg = .mut place) ∧ v'.whole = true ∧ home.isSome = true ∨ (∀ place, arg ≠ .mut place) ∧ v' = v ∧ home = none)) ∧
        ∀ other x q w, other.root = some x → Fits anyIndex other.path q → Usable s x → (∀ place, Arg.mut place ∈ args → place.overlaps other = false) →
          Holds m x q w → Holds m' x q w := by
  induction args generalizing vs done extra m with
  | nil =>
    simp only [Mem.lend]
    refine ⟨fun e h' => (by cases h'), fun m' vs' homes h' => ?_⟩
    cases h'
    exact ⟨[], rfl, rfl, by simpa [lentOwners] using h, by simpa using hdone, rfl, rfl, rfl, fun i arg h => by simp at h, fun _ _ _ _ _ _ _ _ h => h⟩
  | cons arg args ih =>
    cases vs with
    | nil => simp at hlen₀
    | cons v vs =>
      have hlen : vs.length = args.length := by simpa using hlen₀
      by_cases hmut : ∃ place, arg = .mut place
      · obtain ⟨place, rfl⟩ := hmut
        obtain ⟨hw, hshut, hk, hd⟩ := hargs place (by simp)
        obtain ⟨herr, hok⟩ := lendOne_sound h hw hshut (free_of hdone hk hd)
        simp only [Mem.lend, bind, Except.bind]
        cases h₁ : m.lendOne c place with
        | error e => exact ⟨fun e' h' => (by cases h'; exact herr e h₁), fun _ _ _ h' => by cases h'⟩
        | ok r =>
          obtain ⟨m₁, v₁, home⟩ := r
          obtain ⟨hI, hwhole, hthere, helse⟩ := hok m₁ v₁ home h₁
          simp only [List.filterMap_cons, show Arg.mut? (.mut place) = some place from rfl, List.pairwise_cons] at hpairs ⊢
          have hdone' : ∀ d ∈ (place, home) :: done, There c m₁ s d.1 d.2 := by
            intro d hin
            rcases List.mem_cons.mp hin with rfl | hin
            · exact hthere
            · exact helse.there _ _ (hdone d hin) (hd d hin) (h.bound _ (hdone d hin).usable.1)
          obtain ⟨herr', hok'⟩ := ih hlen (done := (place, home) :: done) (by simpa using hI) hdone' (fun other hin => by
            obtain ⟨a₁, a₂, a₃, a₄⟩ := hargs other (by simp [hin])
            refine ⟨a₁, a₂, a₃, fun d hin' => ?_⟩
            rcases List.mem_cons.mp hin' with rfl | hin'
            · exact hpairs.1 other (List.mem_filterMap.mpr ⟨_, hin, rfl⟩)
            · exact a₄ d hin') hpairs.2
          cases h₂ : m₁.lend c args vs with
          | error e => exact ⟨fun e' h' => (by cases h'; exact herr' e h₂), fun _ _ _ h' => by cases h'⟩
          | ok r =>
            obtain ⟨m₂, vs₂, homes₂⟩ := r
            obtain ⟨out, o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈, o₉⟩ := hok' m₂ vs₂ homes₂ h₂
            refine ⟨fun e' h' => (by cases h'), fun m' vs' homes' h' => ?_⟩
            cases h'
            refine ⟨(place, home) :: out, by simp [o₁], by simp [o₂], ?_, ?_, by rw [o₅, helse.pending], by simp [o₆], by simp [o₇], ?_, ?_⟩
            · have e : (fun a => extra a + (lentOwners a (.mut place :: args) (v₁ :: vs₂)).sum) = fun a => extra a + occ a v₁ + (lentOwners a args vs₂).sum := by
                funext a; simp [lentOwners]; omega
              rw [e]
              exact o₃.sameHoles fun x hx => by simp only [List.map_append, List.map_cons, List.cons_append, List.mem_append, List.mem_cons] at hx ⊢; grind
            · intro d hin
              refine o₄ d ?_
              simp only [List.cons_append, List.mem_append, List.mem_cons] at hin ⊢; grind
            · intro i arg hi
              cases i with
              | zero => cases hi; exact ⟨v, v₁, some home, rfl, rfl, rfl, .inl ⟨⟨place, rfl⟩, hwhole, rfl⟩⟩
              | succ i => simpa using o₈ i arg (by simpa using hi)
            · intro other x q w hx hfq hux hall hh
              exact o₉ other x q w hx hfq hux (fun p hp => hall p (by simp [hp])) (helse.view other x q w hx hfq hux (hall place (by simp)) hh)
      · have hnone : arg.mut? = none := by cases arg <;> first | rfl | exact absurd ⟨_, rfl⟩ hmut
        have hrun : m.lend c (arg :: args) (v :: vs) = (do let (m, vs, homes) ← m.lend c args vs; pure (m, v :: vs, none :: homes)) := by
          cases arg <;> first | rfl | exact absurd ⟨_, rfl⟩ hmut
        rw [hrun]
        simp only [List.filterMap_cons, hnone] at hpairs ⊢
        obtain ⟨herr', hok'⟩ := ih hlen h hdone (fun other hin => hargs other (by simp [hin])) hpairs
        simp only [bind, Except.bind]
        cases h₂ : m.lend c args vs with
        | error e => exact ⟨fun e' h' => (by cases h'; exact herr' e h₂), fun _ _ _ h' => by cases h'⟩
        | ok r =>
          obtain ⟨m₂, vs₂, homes₂⟩ := r
          obtain ⟨out, o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈, o₉⟩ := hok' m₂ vs₂ homes₂ h₂
          refine ⟨fun e' h' => (by cases h'), fun m' vs' homes' h' => ?_⟩
          cases h'
          refine ⟨out, o₁, by simp [o₂], ?_, o₄, o₅, by simp [o₆], by simp [o₇], ?_, fun other x q w hx hfq hux hall => o₉ other x q w hx hfq hux fun p hp => hall p (by simp [hp])⟩
          · have e : (fun a => extra a + (lentOwners a (arg :: args) (v :: vs₂)).sum) = fun a => extra a + (lentOwners a args vs₂).sum := by
              funext a; cases arg <;> first | (simp [lentOwners]; done) | exact absurd ⟨_, rfl⟩ hmut
            rw [e]; exact o₃
          · intro i arg' hi
            cases i with
            | zero => cases hi; exact ⟨v, v, none, rfl, rfl, rfl, .inr ⟨fun place h => hmut ⟨place, h⟩, rfl, rfl⟩⟩
            | succ i => simpa using o₈ i arg' (by simpa using hi)

/-! ## Getting everything back -/

/-- The owners in what comes back. -/
def backOwners (a : Nat) (homes : List (Option Home)) (back : List (Option V)) : List Nat :=
  List.zipWith (fun home v => match home, v with | some _, some v => occ a v | _, _ => 0) homes back

/-- To put something back where a part is lent. -/
theorem fillOne_sound {homes : List Home} {home : Home} {v : V} (h : Inv (c.lending (home :: homes)) (fun a => extra a + occ a v) m s)
    {place : Place} (ht : There c m s place home) (hwhole : v.whole = true)
    (hfree : ∀ p, (⟨home.root, p⟩ : Home) ∈ homes → ¬ home.path <+: p) :
    (∀ e, m.fillOne c home v = .error e → e ≠ .memory) ∧ ∀ m', m.fillOne c home v = .ok m' →
      Inv (c.lending homes) extra m' s ∧ Else c m m' s place := by
  obtain ⟨loc, hl, hat⟩ := ht.hole
  have hid := h.bound _ ht.usable.1
  have hroot' : c.isRoot home.root := Ctx.isRoot_own hid ht.holder
  have hhere : Holds m home.root home.path .lent := ⟨loc, follow_weaken hl, hat⟩
  simp only [Mem.fillOne, hwhole, Bool.not_true, Bool.false_eq_true, if_false, hl, hat, bind, Except.bind]
  -- Whether bits are only bits is looked at before.
  have main : (c.counted (c.var home.root).ty = false → ∀ a, occ a v = 0) → ∃ m', m.put loc v = .ok m' ∧
      Inv (c.lending homes) extra m' s ∧ Else c m m' s place := by
    intro hbits
    obtain ⟨m', hput, hchanged, hcore, hpend, hcount, hother, hview, hstill⟩ :=
      change_sound (c := c.lending (home :: homes)) h ht.root ht.usable ht.holder ht.shut ht.fit hl hat (fun _ => nofun) hbits
    have hcore : Inv₀ (c.lending (home :: homes)) extra m' s := by simpa [occ] using hcore
    refine ⟨m', hput, ⟨hcore.owning _, fun l hlent => ?_⟩, ?_⟩
    · obtain ⟨r, q₀, hh, hr, hs, hf⟩ := h.holes l (changed_lent hchanged hat hwhole hlent)
      have hnot : ¬ (r = home.root ∧ q₀ = home.path) := by
        rintro ⟨rfl, rfl⟩
        have : m.follow true ⟨.var home.root, []⟩ home.path = .ok l := hf
        rw [hl] at this; cases this
        obtain ⟨x, hx, hg⟩ := at_ok hat
        have := at_of (hchanged.here x hx) (get_set hg v)
        rw [hlent] at this; cases this
        simp [whole] at hwhole
      have hh' : (c.lending homes).hole r q₀ := by
        rcases hh with hh | hh
        · left
          rcases List.mem_cons.mp hh with hh | hh
          · subst hh; exact absurd ⟨rfl, rfl⟩ hnot
          · exact hh
        · exact .inr hh
      refine ⟨r, q₀, hh', hr, hs, follow_true_keep hf fun q r' b e hb hone => ⟨hstill _ q q [] b hr (fun x hx => hs x (by rw [e]; simp [hx])) (fun hrid hpre => ?_) rfl hb,
        by rw [hcount]; exact hone⟩⟩
      rcases hh' with hh' | ⟨hw, _⟩
      · subst hrid; exact hfree q₀ hh' (hpre.trans ⟨.inside :: r', e.symm⟩)
      · subst hrid; exact absurd hid (Nat.not_lt.mpr hw)
    · refine ⟨fun other x q w hx hfq hux hd hh => hview x q w hux (fun hxid => ?_) hh, fun other home' ht' hd hb => ?_, hpend⟩
      · subst hxid
        have hrel : relation (bare place.path) (bare other.path) = .disjoint := by simpa [Place.overlaps, ht.root, hx] using hd
        exact (fits_disjoint hfq ht.fit (relation_symm hrel)).resolve_right (relation_clear hfq.simple ht.fit.simple hh hhere)
      · exact ht'.keep ht.root ht.fit ht.shut hd hhere hcount hother hview hstill hb
  by_cases hcc : c.counted (c.var home.root).ty = true
  · obtain ⟨m', hput, hgoal⟩ := main fun h' => by rw [hcc] at h'; cases h'
    simp only [hcc, Bool.not_true, Bool.false_eq_true, if_false, pure, Except.pure, hput]
    exact ⟨fun e h' => (by cases h'), fun m₁ h' => by cases h'; exact hgoal⟩
  · have hcc : c.counted (c.var home.root).ty = false := by simpa using hcc
    simp only [hcc, Bool.not_false, if_true]
    cases hb : bitsOnly v with
    | error e => exact ⟨fun e' h' => (by cases h'; exact bitsOnly_error hb), fun _ h' => by cases h'⟩
    | ok u =>
      obtain ⟨m', hput, hgoal⟩ := main fun _ => bitsOnly_ok hb
      simp only [hput]
      exact ⟨fun e h' => (by cases h'), fun m₁ h' => by cases h'; exact hgoal⟩

/-- When everything is back, nothing is missing. -/
theorem fill_sound {homes : List (Option Home)} {back : List (Option V)} {out : List (Place × Home)} (hout : out.map (·.2) = homes.filterMap id)
    (h : Inv (c.lending (out.map (·.2))) (fun a => extra a + (backOwners a homes back).sum) m s) (hthere : ∀ d ∈ out, There c m s d.1 d.2)
    (hpairs : (out.map (·.1)).Pairwise fun a b => a.overlaps b = false)
    (hback : ∀ (i : Nat) home, homes[i]? = some (some home) → ∃ v, back[i]? = some (some v) ∧ v.whole = true) :
    (∀ e, m.fill c homes back = .error e → e ≠ .memory) ∧ ∀ m', m.fill c homes back = .ok m' → Inv (c.lending []) extra m' s ∧ m'.pending = m.pending := by
  induction homes generalizing back out extra m with
  | nil =>
    simp only [Mem.fill]
    refine ⟨fun e h' => (by cases h'), fun m' h' => ?_⟩
    cases h'
    have : out = [] := by simpa using hout
    subst this
    exact ⟨by simpa [backOwners] using h, rfl⟩
  | cons home homes ih =>
    cases home with
    | none =>
      cases back with
      | nil =>
        simp only [Mem.fill]
        exact ih (by simpa using hout) (by simpa [backOwners] using h) hthere hpairs fun i home hi => by simpa using hback (i + 1) home (by simpa using hi)
      | cons v back =>
        simp only [Mem.fill]
        exact ih (by simpa using hout) (by simpa [backOwners] using h) hthere hpairs fun i home hi => by simpa using hback (i + 1) home (by simpa using hi)
    | some home =>
      obtain ⟨v, hv, hwhole⟩ := hback 0 home rfl
      cases back with
      | nil => simp at hv
      | cons v' back =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        cases out with
        | nil => simp at hout
        | cons d out =>
          obtain ⟨place, home'⟩ := d
          simp only [List.map_cons, List.filterMap_cons, id, List.cons.injEq] at hout
          obtain ⟨rfl, hout⟩ := hout
          simp only [List.map_cons, List.pairwise_cons] at hpairs
          have ht := hthere _ (List.mem_cons_self ..)
          have hI : Inv (c.lending (home' :: out.map (·.2))) (fun a => (extra a + (backOwners a homes back).sum) + occ a v) m s := by
            have e : (fun a => extra a + (backOwners a (some home' :: homes) (some v :: back)).sum) = fun a => (extra a + (backOwners a homes back).sum) + occ a v := by
              funext a; simp [backOwners]; omega
            rw [← e]; exact h
          obtain ⟨herr, hok⟩ := fillOne_sound hI ht hwhole (fun p hp => by
            obtain ⟨⟨other, home₂⟩, hin, he⟩ := List.mem_map.mp hp
            dsimp only at he; subst he
            have ht₂ := hthere _ (List.mem_cons_of_mem _ hin)
            exact (overlaps_free ht.root ht₂.root (hpairs.1 other (List.mem_map.mpr ⟨_, hin, rfl⟩)) ht.fit ht₂.fit).1)
          simp only [Mem.fill, bind, Except.bind]
          cases h₁ : m.fillOne c home' v with
          | error e => exact ⟨fun e' h' => (by cases h'; exact herr e h₁), fun _ h' => by cases h'⟩
          | ok m₁ =>
            obtain ⟨hI₁, helse⟩ := hok m₁ h₁
            obtain ⟨herr', hok'⟩ := ih hout hI₁ (fun d hin => helse.there _ _ (hthere d (List.mem_cons_of_mem _ hin))
              (overlaps_symm (hpairs.1 d.1 (List.mem_map.mpr ⟨d, hin, rfl⟩))) (h.bound _ (hthere d (List.mem_cons_of_mem _ hin)).usable.1)) hpairs.2
              fun i home hi => by simpa using hback (i + 1) home (by simpa using hi)
            exact ⟨herr', fun m' h' => by obtain ⟨a, b⟩ := hok' m' h'; exact ⟨a, by rw [b, helse.pending]⟩⟩

end Mir
