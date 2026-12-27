import Mir.Assign

/-!
Every statement that the checker accepts keeps the invariant, and does nothing wrong.
-/

namespace Mir
open V

variable {c : Context} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- Giving up an owner. It is counted later. -/
theorem Inv.giveUp {v : V} (h : Inv c (fun a => extra a + occ a v) m s) : Inv c extra (m.setPending (v.refs ++ m.pending)) s := by
  refine h.more ⟨h.counts.fresh, fun a => ?_⟩ (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl)
  have h₁ := h.counts.count a
  have h₂ := owners_pending (c := c) (m := m) (v.refs ++ m.pending) a
  rw [List.count_append, occ_refs] at h₂
  show m.count a = _
  omega

theorem release_sound (h : Inv c extra m s) (hs : Simple c) {id : Nat} (n : Int) (hc : Mir.op c s (.release id) = .ok s') :
    (∀ e, m.op c n (.release id) = .error e → e = .types) ∧ ∀ m', m.op c n (.release id) = .ok m' → Inv c extra m' s' := by
  simp only [Mir.op] at hc
  obtain ⟨hcond, h₁⟩ := ok_if hc
  have := ok_pure h₁; subst this
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, ne_eq, Classical.not_not, Bool.not_eq_false, List.contains_iff_mem] at hcond
  obtain ⟨hk, hl⟩ := hcond
  obtain ⟨v, hv⟩ := h.owned id hl hk
  refine ⟨fun e he => by simp [Mem.op, hv, pure, Except.pure] at he, fun m' hm => ?_⟩
  simp only [Mem.op, hv, pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  exact (h.gone hs hl hk hv).giveUp

/-! ## Assignments -/

theorem value_sound (h : Inv c extra m s) (hs : Simple c) {target : Nat} {v : Value} (hp : v.isSimple = true) (n : Int) {loans : Loans}
    (hc : Mir.value c s target v = .ok (s', loans)) (hn : ∀ place, v ≠ .borrow place) : ValueSound c extra m s' target (m.value c n target v) := by
  -- What makes a value that somebody owns is only for variables that own something, or for bits.
  have kinds : ∀ {e : String} {rest : Checked (State × Loans)},
      (unless' ((c.var target).kind = .owned || (c.var target).kind = .borrowed && !c.counted (c.var target).ty) e >>= fun _ => rest) = .ok (s', loans) →
      ((c.var target).kind = .owned ∨ c.counted (c.var target).ty = false) ∧ rest = .ok (s', loans) := by
    intro e rest h'
    obtain ⟨u, h₁, h₂⟩ := ok_bind h'
    refine ⟨?_, h₂⟩
    have := ok_unless h₁
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with h | h
    · exact .inl h
    · exact .inr h.2
  have owned : ∀ {r}, ((c.var target).kind = .owned ∨ c.counted (c.var target).ty = false) → OperandSound c extra m s' r →
      ValueSound c extra m s' target r := by
    intro r hk hr
    refine ⟨?_, hr.1, hr.2⟩
    rcases hk with hk | hk
    · exact .inl hk
    · exact .inr (.inl hk)
  cases v with
  | borrow place => exact absurd rfl (hn place)
  | use o =>
    simp only [Value.isSimple] at hp
    cases o with
    | const k ty =>
      -- Also for a variable that only borrows.
      refine ⟨.inr (.inr fun m' v hv => ?_), fun e he => by simp [Mem.value, Mem.operand, pure, Except.pure] at he, fun m' v hv => ?_⟩
      · simp only [Mem.value, Mem.operand, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
        obtain ⟨_, rfl⟩ := hv; intro a; rfl
      · simp only [Mem.value, Mem.operand, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        have : s' = s := by
          rcases hs.kinds target with hk | hk
          · simp only [Mir.value, hk] at hc
            obtain ⟨_, h₂⟩ := kinds (by rw [hk]; exact hc)
            obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind h₂
            obtain ⟨_, _, h₅⟩ := ok_bind h₄
            have := ok_pure h₅; simp only [Prod.mk.injEq] at this
            simp only [Mir.operand] at h₃
            obtain ⟨_, _, h₆⟩ := ok_bind h₃
            have := ok_pure h₆; simp_all
          · simp only [Mir.value, hk] at hc
            obtain ⟨_, _, h₂⟩ := ok_bind hc
            obtain ⟨_, _, h₃⟩ := ok_bind h₂
            have := ok_pure h₃; simp_all
        subst this
        exact ⟨by simpa [occ] using h, rfl⟩
    | copy place =>
      simp only [Mir.value] at hc
      obtain ⟨hk, h₂⟩ := kinds hc
      obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind h₂
      obtain ⟨_, _, h₅⟩ := ok_bind h₄
      have := ok_pure h₅; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      exact owned hk (operand_sound h hs hp n h₃)
    | move id =>
      simp only [Mir.value] at hc
      obtain ⟨hk, h₂⟩ := kinds hc
      obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind h₂
      obtain ⟨_, _, h₅⟩ := ok_bind h₄
      have := ok_pure h₅; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      exact owned hk (operand_sound h hs hp n h₃)
  | boxed o =>
    simp only [Value.isSimple] at hp
    simp only [Mir.value] at hc
    obtain ⟨hk, h₂⟩ := kinds hc
    obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind h₂
    have : s₁ = s' := by
      split at h₄
      · obtain ⟨_, _, h₅⟩ := ok_bind h₄
        have := ok_pure h₅; simp only [Prod.mk.injEq] at this
        exact this.1
      · cases h₄
    subst this
    obtain ⟨he, hok⟩ := operand_sound h hs hp n h₃
    refine owned hk ⟨fun e h' => ?_, fun m' v h' => ?_⟩
    · simp only [Mem.value, bind, Except.bind] at h'
      cases ho : m.operand c n o with
      | error e' => rw [ho] at h'; cases h'; exact he e ho
      | ok r => rw [ho] at h'; cases h'
    · simp only [Mem.value, bind, Except.bind] at h'
      cases ho : m.operand c n o with
      | error e' => rw [ho] at h'; cases h'
      | ok r =>
        obtain ⟨m₁, w⟩ := r
        rw [ho] at h'
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        obtain ⟨h₆, h₇⟩ := hok m₁ w ho
        exact ⟨h₆.alloc, h₇⟩
  | record items =>
    simp only [Value.isSimple] at hp
    simp only [Mir.value] at hc
    obtain ⟨hk, h₂⟩ := kinds hc
    have : ∃ types, Mir.operands c s items types = .ok (s', loans) := by
      split at h₂
      · exact ⟨_, h₂⟩
      · cases h₂
    obtain ⟨types, h₃⟩ := this
    obtain ⟨he, hok⟩ := operands_sound h hs hp n h₃
    refine owned hk ⟨fun e h' => ?_, fun m' v h' => ?_⟩
    · simp only [Mem.value, bind, Except.bind] at h'
      cases ho : m.operands c n items with
      | error e' => rw [ho] at h'; cases h'; exact he e ho
      | ok r => rw [ho] at h'; cases h'
    · simp only [Mem.value, bind, Except.bind] at h'
      cases ho : m.operands c n items with
      | error e' => rw [ho] at h'; cases h'
      | ok r =>
        obtain ⟨m₁, vs⟩ := r
        rw [ho] at h'
        simp only [pure, Except.pure, Except.ok.injEq] at h'
        obtain ⟨h₆, h₇⟩ := hok m₁ vs ho
        unfold Mem.build at h'
        split at h'
        · simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨h₆.alloc, h₇⟩
        · simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨h₆, h₇⟩
  | negate i =>
    simp only [Mir.value] at hc
    obtain ⟨_, h₂⟩ := kinds hc
    obtain ⟨⟨s₁, llvm⟩, h₃, h₄⟩ := ok_bind h₂
    obtain ⟨_, _, h₅⟩ := ok_bind h₄
    have := ok_pure h₅; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    obtain ⟨he, hI⟩ := plain_sound h hs h₃
    exact number_sound hI he (by simp only [Mem.value]; rfl)
  | not i =>
    simp only [Mir.value] at hc
    obtain ⟨_, h₂⟩ := kinds hc
    obtain ⟨⟨s₁, llvm⟩, h₃, h₄⟩ := ok_bind h₂
    obtain ⟨_, _, h₅⟩ := ok_bind h₄
    have := ok_pure h₅; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    obtain ⟨he, hI⟩ := plain_sound h hs h₃
    exact number_sound hI he (by simp only [Mem.value]; rfl)
  | convert i =>
    simp only [Mir.value] at hc
    obtain ⟨_, h₂⟩ := kinds hc
    obtain ⟨⟨s₁, llvm⟩, h₃, h₄⟩ := ok_bind h₂
    obtain ⟨_, _, h₅⟩ := ok_bind h₄
    have := ok_pure h₅; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    obtain ⟨he, hI⟩ := plain_sound h hs h₃
    exact number_sound hI he (by simp only [Mem.value]; rfl)
  | binary o a b =>
    simp only [Mir.value] at hc
    obtain ⟨_, h₂⟩ := kinds hc
    obtain ⟨⟨s₁, ta⟩, h₃, h₄⟩ := ok_bind h₂
    obtain ⟨⟨s₂, tb⟩, h₅, h₆⟩ := ok_bind h₄
    obtain ⟨_, _, h₇⟩ := ok_bind h₆
    have : s₂ = s' := by
      split at h₇ <;> first
        | (obtain ⟨_, _, h₈⟩ := ok_bind h₇
           have := ok_pure h₈; simp only [Prod.mk.injEq] at this
           exact this.1)
        | cases h₇
    subst this
    obtain ⟨he, hI⟩ := input_sound h hs h₃
    obtain ⟨he', hI'⟩ := input_sound hI hs h₅
    cases ha : m.input a with
    | error e =>
      have e₁ : m.value c n target (.binary o a b) = .error e := by simp only [Mem.value, ha]; rfl
      rw [e₁]
      exact ⟨.inr (.inr fun _ _ h => by cases h), fun e' h' => (by cases h'; exact he e ha), fun _ _ h' => by cases h'⟩
    | ok u =>
      exact number_sound hI' he' (by simp only [Mem.value, ha]; rfl)
  | address | widen | length | case | list | func | closure | constant | call => simp [Value.isSimple] at hp

theorem store_ok {id : Nat} {v : V} (hfree : c.isOwner id = true → m.loc id = none) :
    (∀ e, m.store c id v = .error e → e = .types) ∧ ∀ m', m.store c id v = .ok m' →
      m' = m.setLoc id (some v) ∧ (c.counted (c.var id).ty = false → ∀ a, occ a v = 0) := by
  unfold Mem.store
  by_cases ho : c.isOwner id = true
  · have hc : c.counted (c.var id).ty = true := by simp only [Context.isOwner, Bool.and_eq_true] at ho; exact ho.2
    simp only [ho, if_true, hfree ho, Option.isSome_none, Bool.false_eq_true, if_false]
    refine ⟨fun e h => (by cases h), fun m' h => ?_⟩
    cases h; exact ⟨rfl, fun h' => by rw [hc] at h'; cases h'⟩
  · simp only [ho, Bool.false_eq_true, if_false]
    split
    · cases hb : bitsOnly v with
      | error e => exact ⟨fun e' h => by cases h; exact bitsOnly_error hb, fun m' h => by cases h⟩
      | ok u => exact ⟨fun e' h => (by cases h), fun m' h => by cases h; exact ⟨rfl, fun _ => bitsOnly_ok hb⟩⟩
    · rename_i hn
      refine ⟨fun e h => (by cases h), fun m' h => ?_⟩
      cases h
      refine ⟨rfl, fun h' => absurd ?_ hn⟩
      simp [h']

theorem assignment_sound (h : Inv c extra m s) (hs : Simple c) {target : Nat} {v : Value} (hp : v.isSimple = true) (n : Int)
    (hc : Mir.op c s (.assign target v) = .ok s') :
    (∀ e, m.op c n (.assign target v) = .error e → e = .types) ∧ ∀ m', m.op c n (.assign target v) = .ok m' → Inv c extra m' s' := by
  simp only [Mir.op] at hc
  obtain ⟨_, hb, h₁⟩ := ok_bind hc
  obtain ⟨⟨s₁, loans⟩, hv, h₂⟩ := ok_bind h₁
  obtain ⟨hfree, h₃⟩ := ok_if h₂
  obtain ⟨hgiven, h₄⟩ := ok_if h₃
  obtain ⟨_, h₅⟩ := ok_if h₄
  have hstate := ok_pure h₅
  have hb : target < c.function.locals.length := by simpa using ok_unless hb
  have hfree : c.isOwner target = true → target ∉ s₁.live := by intro h'; simpa [h'] using hfree
  have hgiven : c.isGiven target = true → (c.var target).kind = .owned := by intro h'; simpa [h'] using hgiven
  change assigned c s₁ target loans = s' at hstate
  subst hstate
  by_cases hbor : ∃ place, v = .borrow place
  · obtain ⟨place, rfl⟩ := hbor
    -- Nobody counts this.
    have hk : (c.var target).kind = .borrowed := by
      rcases hs.kinds target with hk | hk
      · exfalso
        simp only [Mir.value, hk] at hv
        obtain ⟨_, _, h'⟩ := ok_bind hv
        cases h'
      · exact hk
    simp only [Mir.value, hk] at hv
    obtain ⟨ty, hr, h₆⟩ := ok_bind hv
    obtain ⟨_, _, h₇⟩ := ok_bind h₆
    have := ok_pure h₇; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, hl⟩ := this
    obtain ⟨id, hroot, hu, he, hok⟩ := read_sound h hs hr
    have hw := (touch_spec (c := c) s place .read).1.trans (weaker_shared _ place)
    have hI := h.weaken hw
    have ho : c.isOwner target = false := not_owner (by rw [hk]; simp)
    obtain ⟨hs₁, hs₂⟩ := store_ok (c := c) (m := m) (id := target) (v := .nil) (fun h' => by rw [ho] at h'; cases h')
    constructor
    · intro e h'
      simp only [Mem.op, Mem.value, bind, Except.bind] at h'
      cases hm : m.read place with
      | error e' => rw [hm] at h'; cases h'; exact he e hm
      | ok w =>
        rw [hm] at h'
        exact (store_ok (c := c) (m := m) (id := target) (v := w) (fun h' => by rw [ho] at h'; cases h')).1 e h'
    · intro m' h'
      simp only [Mem.op, Mem.value, bind, Except.bind] at h'
      cases hm : m.read place with
      | error e' => rw [hm] at h'; cases h'
      | ok w =>
        rw [hm] at h'
        obtain ⟨rfl, hbits⟩ := (store_ok (c := c) (m := m) (id := target) (v := w) (fun h' => by rw [ho] at h'; cases h')).2 m' h'
        obtain ⟨hholds, _⟩ := hok w hm
        refine assign_sound hI hb hfree hgiven (fun a => by simp [hk]) hbits fun _ => ?_
        have hsimple : simple place.path := simple_steps hp
        have outside : ∀ q ∈ ((touch c s place .read).shared place).alone, q.root = some id → ¬ place.path <+: q.path := by
          intro q hq hqr hpre
          have := contains_of_prefix (p := place) (q := q) (by rw [hroot, hqr]) hpre
          rw [shared_alone hq] at this; cases this
        rcases hs.kinds id with hkid | hkid
        · refine .place id place.path ?_ ⟨h.bound id hu.1, .inl hkid⟩ hkid hsimple hholds outside
          rw [← hl]
          simp only [hroot, hkid]
          simp [← hroot]
        · obtain ⟨x, hx, hcomes⟩ := h.borrowed id hu hkid
          cases hcomes with
          | bits h0 => exact .bits (holds_bits hx h0 hholds)
          | lent r p e₁ e₂ e₃ => exact .lent r (p ++ place.path) e₁ e₂ (e₃.trans hx hholds)
          | place r p e₁ e₂ e₃ e₄ e₅ e₆ =>
            -- It comes from the same place as that variable, or a part of it. That one can still be used.
            refine .place r (p ++ place.path) ?_ e₂ e₃ ?_ (e₅.trans hx hholds) ?_
            · rw [← hl]
              simp only [hroot, hkid, if_true]
              refine List.mem_map.mpr ⟨(id, ⟨.like, ⟨some r, p⟩⟩), List.mem_filter.mpr ⟨e₁, by simp⟩, by simp⟩
            · intro st hst'
              rcases List.mem_append.mp hst' with h' | h'
              · exact e₄ st h'
              · exact hsimple st h'
            · intro q hq hqr hpre
              exact e₆ q (hw.alone q hq) hqr ((List.prefix_append p place.path).trans hpre)
  · have hn : ∀ place, v ≠ .borrow place := fun place e => hbor ⟨place, e⟩
    obtain ⟨hkinds, he, hok⟩ := value_sound h hs hp n hv hn
    constructor
    · intro e h'
      simp only [Mem.op, bind, Except.bind] at h'
      cases hm : m.value c n target v with
      | error e' => rw [hm] at h'; cases h'; exact he e hm
      | ok r =>
        obtain ⟨m₁, w⟩ := r
        rw [hm] at h'
        obtain ⟨hI, _⟩ := hok m₁ w hm
        exact (store_ok fun ho => hI.dead target ho (hfree ho)).1 e h'
    · intro m' h'
      simp only [Mem.op, bind, Except.bind] at h'
      cases hm : m.value c n target v with
      | error e' => rw [hm] at h'; cases h'
      | ok r =>
        obtain ⟨m₁, w⟩ := r
        rw [hm] at h'
        obtain ⟨hI, _⟩ := hok m₁ w hm
        obtain ⟨rfl, hbits⟩ := (store_ok fun ho => hI.dead target ho (hfree ho)).2 m' h'
        by_cases hk : (c.var target).kind = .owned
        · exact assign_sound hI hb hfree hgiven (fun a => by simp [hk]) hbits (fun h' => by rw [hk] at h'; cases h')
        · have h0 : ∀ a, occ a w = 0 := by
            rcases hkinds with h' | h' | h'
            · exact absurd h' hk
            · exact hbits h'
            · exact h' m₁ w hm
          exact assign_sound hI hb hfree hgiven (fun a => by simp [hk, h0 a]) hbits (fun _ => .bits h0)

/-! ## Changes in place -/

/-- What the checker makes sure of before something changes: nobody else has anything on the way. -/
theorem alone_way (h : Inv c extra m s) {id : Nat} (before rest : List Step) (ha : aloneOnTheWay c s id before rest = true) :
    ∀ q r b, rest = q ++ .inside :: r → Holds m id (before ++ q) (.ref b) → m.count b = 1 := by
  induction rest generalizing before with
  | nil => intro q r b e; simp at e
  | cons st rest ih =>
    intro q r b e hb
    simp only [aloneOnTheWay, Bool.and_eq_true] at ha
    obtain ⟨h₁, h₂⟩ := ha
    cases q with
    | cons x q =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact ih (before ++ [st]) h₂ q r b e (by simpa using hb)
    | nil =>
      simp only [List.nil_append, List.cons.injEq, List.append_nil] at e hb
      obtain ⟨rfl, _⟩ := e
      obtain ⟨i, hi, _, _, _, hsole⟩ := h.alone _ (by simpa using h₁)
      simp only [Option.some.injEq] at hi; subst hi
      exact hsole.2 before [] b rfl hb

/-- What the checker has looked at when it lets somebody change a place. -/
theorem write_ok (h : Inv c extra m s) (hs : Simple c) {place : Place} {ty : Nat} (hw : Mir.write c s place = .ok ty) :
    ∃ id, place.root = some id ∧ (c.var id).kind = .owned ∧ Usable s id ∧ Mir.read c s place = .ok ty ∧
      ∀ q r b, place.path = q ++ .inside :: r → Holds m id q (.ref b) → m.count b = 1 := by
  unfold Mir.write at hw
  split at hw
  · cases hw
  · rename_i id hroot
    obtain ⟨hk, h₁⟩ := ok_if hw
    obtain ⟨ty', h₂, h₃⟩ := ok_bind h₁
    obtain ⟨ha, h₄⟩ := ok_if h₃
    have ha : aloneOnTheWay c s id [] place.path = true := by simpa using ha
    have := ok_pure h₄; subst this
    obtain ⟨id', _, hr', hu, _⟩ := read_ok h₂
    rw [hroot] at hr'; cases hr'
    refine ⟨id, hroot, ?_, hu, h₂, fun q r b e hb => ?_⟩
    · rcases hs.kinds id with hk' | hk'
      · exact hk'
      · exact absurd hk' hk
    · exact alone_way h [] place.path ha q r b e (by simpa using hb)

/-- There are no fields in a pointer. -/
theorem no_fields {base : Base} {k : List Nat} {a : Nat} (h : m.at? ⟨base, k⟩ = .ok (.ref a)) (n : Nat) (ks : List Nat) (r : List Step) {l : Loc}
    {v : V} (hf : m.follow false ⟨base, k ++ n :: ks⟩ r = .ok l) (hv : m.at? l = .ok v) : False := by
  have none_ : ∀ ks u, m.at? ⟨base, k ++ n :: ks⟩ ≠ .ok u := by
    intro ks u hu
    obtain ⟨x, hx, hg⟩ := at_ok hu
    obtain ⟨y, hy, hg'⟩ := at_ok h
    dsimp only at hx hy hg hg'
    rw [hx] at hy; cases hy
    simp [get_append, hg', V.get, V.field] at hg
  induction r generalizing ks with
  | nil => simp [Mem.follow, pure, Except.pure] at hf; subst hf; exact none_ _ _ hv
  | cons s r ih =>
    cases s with
    | field j => simp only [Mem.follow] at hf; exact ih (ks ++ [j]) (by simpa using hf)
    | inside =>
      simp only [Mem.follow, bind, Except.bind] at hf
      cases hu : m.at? ⟨base, k ++ n :: ks⟩ with
      | error e => rw [hu] at hf; cases hf
      | ok u => exact none_ _ _ hu
    | value | part | element => cases hf

/-- Two simple paths that both lead somewhere can only differ in which fields they take. -/
theorem relation_clear {id : Nat} {p q : List Step} (hp : simple p) (hq : simple q) {v w : V} (h₁ : Holds m id p v) (h₂ : Holds m id q w) :
    relation p q ≠ .unclear := by
  obtain ⟨l₁, hf₁, hv₁⟩ := h₁
  obtain ⟨l₂, hf₂, hv₂⟩ := h₂
  have key : ∀ (p q : List Step) (l : Loc), simple p → simple q → m.follow false l p = .ok l₁ → m.follow false l q = .ok l₂ →
      relation p q ≠ .unclear := by
    intro p
    induction p with
    | nil => intro q l _ _ _ _ h; simp [relation] at h
    | cons s p ih =>
      intro q l hp hq h₁ h₂ hr
      cases q with
      | nil => simp [relation] at hr
      | cons t q =>
        have hp' : simple p := fun x hx => hp x (by simp [hx])
        have hq' : simple q := fun x hx => hq x (by simp [hx])
        have inside : ∀ {r l₃}, m.follow false l (.inside :: r) = .ok l₃ →
            ∃ a, m.at? l = .ok (.ref a) ∧ m.follow false ⟨.obj a, []⟩ r = .ok l₃ := by
          intro r l₃ h
          simp only [Mem.follow, bind, Except.bind] at h
          cases hv : m.at? l with
          | error e => rw [hv] at h; cases h
          | ok v => rw [hv] at h; cases v with
            | ref a => exact ⟨a, rfl, by simpa using h⟩
            | num | nil | cons => cases h
        rcases hp s (by simp) with rfl | ⟨n, rfl⟩ <;> rcases hq t (by simp) with rfl | ⟨k, rfl⟩
        · obtain ⟨a, ha, h₁⟩ := inside h₁
          obtain ⟨b, hb, h₂⟩ := inside h₂
          rw [ha] at hb; cases hb
          exact ih q _ hp' hq' h₁ h₂ (by simpa [relation] using hr)
        · obtain ⟨a, ha, _⟩ := inside h₁
          exact no_fields (base := l.base) (k := l.path) ha k [] q h₂ hv₂
        · obtain ⟨a, ha, _⟩ := inside h₂
          exact no_fields (base := l.base) (k := l.path) ha n [] p h₁ hv₁
        · by_cases hnk : n = k
          · subst hnk; exact ih q _ hp' hq' h₁ h₂ (by simpa [relation] using hr)
          · simp [relation, hnk] at hr
  exact key p q _ hp hq hf₁ hf₂

/-- Whatever is still known after a place has changed is about something else, or about what is on the way there. -/
theorem still_there (h : Counts c m extra) {place : Place} {id : Nat} (hroot : place.root = some id) (hid : c.isRoot id) (hsp : simple place.path)
    {loc : Loc} {old new : V} (hf : m.follow true ⟨.var id, []⟩ place.path = .ok loc) (hv : m.at? loc = .ok old) (hc : Changed m m' loc new)
    {q : Place} {i : Nat} (hi : q.root = some i) (hri : c.isRoot i) (hsq : simple q.path) (hn : place.contains q = false)
    {q₁ r : List Step} {b : Nat} (e : q.path ++ [.inside] = q₁ ++ .inside :: r) (hb : Holds m i q₁ (.ref b)) : Holds m' i q₁ (.ref b) := by
  obtain ⟨l, hl, hlv⟩ := hb
  have hpre := prefix_of_split e
  have hs₁ : simple q₁ := fun x hx => hsq x (hpre.subset hx)
  by_cases hii : i = id
  · subst hii
    have hold : Holds m i place.path old := ⟨loc, follow_weaken hf, hv⟩
    cases hr : relation q₁ place.path with
    | disjoint =>
      obtain ⟨h₁, h₂⟩ := follow_change h hid hid hf hc hl hlv fun _ => hr
      exact ⟨l, h₁, h₂⟩
    | contains =>
      -- The place is further along this path.
      obtain ⟨t, ht⟩ := relation_cases hr hs₁ hsp
      cases t with
      | nil =>
        simp at ht
        rw [contains_of_prefix (by rw [hroot, hi]) (by rw [← ht]; exact hpre)] at hn; cases hn
      | cons s t =>
        have hs : s = .inside := by
          rcases hsp s (by rw [← ht]; simp) with rfl | ⟨n, rfl⟩
          · rfl
          · exfalso
            have hf' := follow_weaken hf
            rw [← ht, follow_append, hl] at hf'
            exact no_fields (base := l.base) (k := l.path) hlv n [] t hf' hv
        subst hs
        obtain ⟨h₁, h₂⟩ := follow_before h hid hf hc hl hlv ht.symm
        exact ⟨l, h₁, h₂⟩
    | isPart =>
      exfalso
      have : place.path <+: q₁ := by
        have : relation place.path q₁ = .contains := by
          have flip : ∀ p q : List Step, relation p q = .isPart → relation q p = .contains := by
            intro p
            induction p with
            | nil => intro q h; simp [relation] at h
            | cons s p ih =>
              intro q h
              cases q with
              | nil => rfl
              | cons t q =>
                cases s <;> cases t <;> simp only [relation] at h ⊢ <;> (try (repeat' (split at h))) <;> first | (exact ih _ h) | simp_all
          exact flip _ _ hr
        exact relation_cases this hsp hs₁
      rw [contains_of_prefix (by rw [hroot, hi]) (this.trans hpre)] at hn; cases hn
    | unclear => exact absurd hr (relation_clear hs₁ hsp ⟨l, hl, hlv⟩ hold)
  · obtain ⟨h₁, h₂⟩ := follow_change h hid hri hf hc hl hlv fun h' => absurd h'.symm hii
    exact ⟨l, h₁, h₂⟩

theorem disjoint_of_apart {p q : Place} {i : Nat} (hp : p.root = some i) (hq : q.root = some i) (h : p.overlaps q = false) :
    relation p.path q.path = .disjoint := by
  simp only [Place.overlaps, hp, hq, decide_true, Bool.true_and, decide_eq_false_iff_not, ne_eq, Classical.not_not] at h
  exact h

theorem locate_ok {alone : Bool} {place : Place} {id : Nat} (hroot : place.root = some id) :
    m.locate alone place = m.follow alone ⟨.var id, []⟩ place.path := by simp [Mem.locate, hroot]

/-- After something else was put into a place. -/
theorem changed_inv {s₁ : State} {new old : V} (hI : Inv c (fun a => extra a + occ a new) m s) {place : Place} {id : Nat} (hroot : place.root = some id)
    (hid : c.isRoot id) (hk : (c.var id).kind = .owned) (hsp : simple place.path) {loc : Loc}
    (hl : m.follow true ⟨.var id, []⟩ place.path = .ok loc) (hv : m.at? loc = .ok old) (hchanged : Changed m m' loc new)
    (howners : ∀ a, owners c m' a + occ a old = owners c m a + occ a new) (hcount : ∀ a, m'.count a = m.count a) (hsize : m'.size = m.size)
    (_ : m'.pending = m.pending) (hfresh : ∀ a, m.size ≤ a → m'.heap a = none) (hother : ∀ i, loc.base ≠ .var i → m'.loc i = m.loc i)
    (hsome : ∀ i, (m'.loc i).isSome = (m.loc i).isSome) (hbits : c.counted (c.var id).ty = false → ∀ a, occ a new = 0)
    (hw : Weaker c s s₁) (hno : ∀ q ∈ s₁.alone, place.contains q = false)
    (hstay : ∀ x r p w, Usable s₁ x → (x, ⟨.like, ⟨some r, p⟩⟩) ∈ s.loans → c.isRoot r → simple p → Holds m r p w → Holds m' r p w) :
    Inv c (fun a => extra a + occ a old) m' s₁ := by
  -- Only a variable that owns something can change.
  have base : ∀ i, loc.base = .var i → i = id := by
    intro i hi
    rcases follow_split hl with ⟨h₁, _⟩ | ⟨_, a, _, h₁, _⟩
    · rw [h₁] at hi; cases hi; rfl
    · rw [h₁] at hi; cases hi
  refine ⟨⟨by rw [hsize]; exact hfresh, fun a => ?_⟩, fun x hx => hI.bound x (hw.live x hx), ?_, ?_, ?_, ?_, ?_⟩
  · have h₁ := hI.counts.count a
    have h₂ := howners a
    rw [hcount]; omega
  · intro x hx hkx
    obtain ⟨w, hw₁⟩ := hI.owned x (hw.live x hx) hkx
    have := hsome x
    rw [hw₁] at this
    exact Option.isSome_iff_exists.mp this
  · intro x ho hx
    have := hI.dead x ho fun h' => hx (hw.owners x ho h')
    have h' := hsome x
    rw [this] at h'
    exact Option.isNone_iff_eq_none.mp (by simpa using h')
  · intro x w hx hcx hxw a
    by_cases hb : loc.base = .var x
    · have := base x hb; subst this
      -- Its bits stay bits.
      obtain ⟨u, hu⟩ : ∃ u, m.loc x = some u := Option.isSome_iff_exists.mp (by rw [← hsome x, hxw]; rfl)
      have h₁ := owners_loc (c := c) (m := m) (v := some w) (w := some u) hid hu a
      have hcu := hI.bits x u hx hcx hu
      have hnew := hbits hcx
      have hcontent := hchanged.here u (by rw [hb]; exact hu)
      rw [hb] at hcontent
      simp only [Mem.content] at hcontent
      rw [hxw] at hcontent; cases hcontent
      obtain ⟨y, hy, hg⟩ := at_ok hv
      rw [hb] at hy; simp only [Mem.content] at hy; rw [hu] at hy; cases hy
      have h₂ := occ_set hg new a
      have := hcu a; have := hnew a; have := occ_get hg a
      omega
    · rw [hother x hb] at hxw; exact hI.bits x w hx hcx hxw a
  · intro x hu hkx
    obtain ⟨w, hxv, hc⟩ := hI.borrowed x (hw.usable x hu) hkx
    refine ⟨w, ?_, ?_⟩
    · rw [hother x ?_]; exact hxv
      intro hb; have := base x hb; subst this; rw [hk] at hkx; cases hkx
    · cases hc with
      | bits h0 => exact .bits h0
      | lent r p h₁ h₂ h₃ =>
        obtain ⟨l, hf, hlv⟩ := h₃
        obtain ⟨e₁, e₂⟩ := follow_change hI.counts hid h₁ hl hchanged hf hlv (fun h' => by subst h'; rw [hk] at h₂; cases h₂)
        exact .lent r p h₁ h₂ ⟨l, e₁, e₂⟩
      | place r p h₁ h₂ h₃ h₄ h₅ h₆ =>
        exact .place r p (hw.loans x _ hu h₁) h₂ h₃ h₄ (hstay x r p w hu h₁ h₂ h₄ h₅) fun q hq => h₆ q (hw.alone q hq)
  · intro q hq
    obtain ⟨i, hi, h₁, h₂, h₃, h₄⟩ := hI.alone q (hw.alone q hq)
    refine ⟨i, hi, h₁, h₂, h₃, h₄.keep fun q₁ r b e hb hcb => ⟨?_, by rw [hcount]; exact hcb⟩⟩
    exact still_there hI.counts hroot hid hsp hl hv hchanged hi h₁ h₃ (hno q hq) e hb

theorem replace_sound (h : Inv c extra m s) (hs : Simple c) {place : Place} {o : Operand} (hp : (Op.replace place o).isSimple = true) (n : Int)
    (hc : Mir.op c s (.replace place o) = .ok s') :
    (∀ e, m.op c n (.replace place o) = .error e → e = .types) ∧ ∀ m', m.op c n (.replace place o) = .ok m' → Inv c extra m' s' := by
  simp only [Op.isSimple, Bool.and_eq_true] at hp
  simp only [Mir.op] at hc
  obtain ⟨⟨s₁, ty, loans⟩, h₁, h₂⟩ := ok_bind hc
  obtain ⟨ty', hw, h₃⟩ := ok_bind h₂
  obtain ⟨_, _, h₄⟩ := ok_bind h₃
  obtain ⟨_, h₅⟩ := ok_if h₄
  have := ok_pure h₅; subst this
  obtain ⟨he, hok⟩ := operand_sound h hs hp.2 n h₁
  simp only [Mem.op, bind, Except.bind]
  cases ho : m.operand c n o with
  | error e => exact ⟨fun e' h' => (by cases h'; exact he e ho), fun _ h' => by cases h'⟩
  | ok r =>
    obtain ⟨m₁, new⟩ := r
    obtain ⟨hI, _⟩ := hok m₁ new ho
    obtain ⟨id, hroot, hk, hu, hread, halone⟩ := write_ok hI hs hw
    have hid : c.isRoot id := ⟨hI.bound id hu.1, .inl hk⟩
    have hsp := simple_steps hp.1
    obtain ⟨x, hx⟩ := hI.owned id hu.1 hk
    obtain ⟨hf₁, hf₂⟩ := follow_fine hI.counts (loc := ⟨.var id, []⟩) (hI.counts.fine (base := .var id) hid hx) place.path
    dsimp only
    rw [locate_ok hroot]
    have hsame := follow_same halone
    cases hl : m₁.follow false ⟨.var id, []⟩ place.path with
    | error e => rw [hsame, hl]; exact ⟨fun e' h' => (by cases h'; exact hf₁ e hl), fun _ h' => by cases h'⟩
    | ok loc =>
      have hl' : m₁.follow true ⟨.var id, []⟩ place.path = .ok loc := by rw [hsame, hl]
      rw [hl']
      dsimp only
      cases hv : m₁.at? loc with
      | error e => exact ⟨fun e' h' => (by cases h'; exact at_fine (hf₂ loc hl) hv), fun _ h' => by cases h'⟩
      | ok old =>
        dsimp only
        -- Whether bits are only bits is looked at before anything changes.
        have hcheck : ∀ (r : Run Mem),
            (∀ e, r = .error e → e = .types) ∧ (∀ m', r = .ok m' → (c.counted (c.var id).ty = false → ∀ a, occ a new = 0) → Inv c extra m' ((touch c s₁ place .write).changed place)) →
            (∀ e, (if (!(place.root.any fun id => c.counted (c.var id).ty)) = true then (bitsOnly new).bind fun _ => r else r) = .error e → e = .types) ∧
            ∀ m', (if (!(place.root.any fun id => c.counted (c.var id).ty)) = true then (bitsOnly new).bind fun _ => r else r) = .ok m' →
              Inv c extra m' ((touch c s₁ place .write).changed place) := by
          intro r ⟨h₁, h₂⟩
          rw [hroot]
          simp only [Option.any_some]
          by_cases hcc : c.counted (c.var id).ty = true
          · simp only [hcc, Bool.not_true, Bool.false_eq_true, if_false]
            exact ⟨h₁, fun m' h => h₂ m' h fun h' => by rw [hcc] at h'; cases h'⟩
          · have hcc : c.counted (c.var id).ty = false := by simpa using hcc
            simp only [hcc, Bool.not_false, if_true]
            cases hb : bitsOnly new with
            | error e => exact ⟨fun e' h => (by cases h; exact bitsOnly_error hb), fun m' h => by cases h⟩
            | ok u => exact ⟨h₁, fun m' h => h₂ m' h fun _ => bitsOnly_ok hb⟩
        have hbase := root_of_follow hI.counts hid hl hv
        obtain ⟨m₂, hput, hchanged, howners, hcount, hsize, hpend, hfresh, hother, hsome⟩ := put_effect (c := c) (new := new) hI.counts.fresh hbase hv
        have goal := hcheck (m₁.put loc new >>= fun m => pure (m.setPending (old.refs ++ m.pending))) (by
          rw [hput]
          refine ⟨fun e h' => (by cases h'), fun m' h' hbits => ?_⟩
          cases h'
          apply Inv.giveUp
          obtain ⟨hw, hconf⟩ := touch_spec (c := c) s₁ place .write
          refine changed_inv hI hroot hid hk hsp hl' hv hchanged howners hcount hsize hpend hfresh hother hsome hbits
            (hw.trans (weaker_changed _ place)) (fun q hq => changed_alone hq) fun x r p w hux hmem hr hsr hh => ?_
          obtain ⟨l, hf, hlv⟩ := hh
          have hno := hconf x _ hmem hux
          obtain ⟨e₁, e₂⟩ := follow_change hI.counts hid hr hl' hchanged hf hlv (fun h' => by
            subst h'
            exact disjoint_of_apart (p := ⟨some id, p⟩) (q := place) rfl hroot (by simpa [Loan.conflicts] using hno))
          exact ⟨l, e₁, e₂⟩)
        exact goal

end Mir
