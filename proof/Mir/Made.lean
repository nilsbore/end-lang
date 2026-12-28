import Mir.Hand

/-!
What the checker knows about functions that change something, and were made here: it has a loan for everything that one takes along.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- Whoever can still be used has all of its loans. -/
structure Keeps (s s' : State) : Prop where
  usable : ∀ x, Usable s' x → Usable s x
  loans : ∀ x l, Usable s' x → (x, l) ∈ s.loans → (x, l) ∈ s'.loans

theorem Keeps.refl (s : State) : Keeps s s := ⟨fun _ h => h, fun _ _ _ h => h⟩

theorem Keeps.trans {s₁ s₂ s₃ : State} (h₁ : Keeps s₁ s₂) (h₂ : Keeps s₂ s₃) : Keeps s₁ s₃ :=
  ⟨fun x h => h₁.usable x (h₂.usable x h), fun x l hu h => h₂.loans x l hu (h₁.loans x l (h₂.usable x hu) h)⟩

theorem Weaker.keeps (h : Weaker c s s') : Keeps s s' := ⟨h.usable, h.loans⟩

theorem keeps_touch (s : State) (place : Place) (how : Use) : Keeps s (touch c s place how) := (touch_spec (c := c) s place how).1.keeps

theorem keeps_gone (s : State) (id : Nat) : Keeps s (gone c s id) := by
  refine ⟨(less_gone (c := c) s id).usable, fun x l hu h => ?_⟩
  have hx := gone_spec hu
  have hu' : Usable (touch c s ⟨some id, []⟩ .write) x := ⟨of_filter hu.1, fun h' => hu.2 (List.mem_filter.mpr ⟨h', by simpa using hx⟩)⟩
  exact List.mem_filter.mpr ⟨(keeps_touch (c := c) s ⟨some id, []⟩ .write).loans x l hu' h, by simpa using hx⟩

theorem keeps_shared (s : State) (place : Place) : Keeps s (s.shared place) := ⟨fun _ h => h, fun _ _ _ h => h⟩
theorem keeps_changed (s : State) (place : Place) : Keeps s (s.changed place) := ⟨fun _ h => h, fun _ _ _ h => h⟩

theorem keeps_operand {o : Operand} {ty : Nat} {loans : Loans} (h : Mir.operand c s o = .ok (s', ty, loans)) :
    Keeps s s' ∧ ∀ id, o = .move id → Usable s id ∧ ∀ l, (id, l) ∈ s.loans → l ∈ loans := by
  cases o with
  | const k kty =>
    obtain ⟨_, _, h⟩ := ok_bind h
    have := ok_pure h; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    exact ⟨.refl _, nofun⟩
  | move id =>
    simp only [Mir.operand] at h
    obtain ⟨_, h₁, h⟩ := ok_bind h
    obtain ⟨_, h⟩ := ok_if h
    have := ok_pure h; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _, rfl⟩ := this
    obtain ⟨id', _, hr, hu, _⟩ := read_ok h₁
    cases hr
    refine ⟨keeps_gone s id, fun id' h' => ?_⟩
    cases h'
    exact ⟨hu, fun l hl => List.mem_map.mpr ⟨(id, l), List.mem_filter.mpr ⟨hl, by simp⟩, rfl⟩⟩
  | copy place =>
    simp only [Mir.operand] at h
    obtain ⟨_, _, h⟩ := ok_bind h
    split at h
    · have := ok_pure h; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      exact ⟨keeps_touch _ _ _, nofun⟩
    · obtain ⟨_, h⟩ := ok_if h
      have := ok_pure h; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      exact ⟨(keeps_touch _ _ _).trans (keeps_shared _ _), nofun⟩

theorem keeps_input {i : Input} {ty : Nat} (h : Mir.input c s i = .ok (s', ty)) : Keeps s s' := by
  cases i with
  | const => obtain ⟨_, _, h⟩ := ok_bind h; have := ok_pure h; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, _⟩ := this; exact .refl _
  | read place => obtain ⟨_, _, h⟩ := ok_bind h; have := ok_pure h; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, _⟩ := this; exact keeps_touch _ _ _

theorem keeps_plain {i : Input} {llvm : String} (h : Mir.plain c s i = .ok (s', llvm)) : Keeps s s' := by
  simp only [Mir.plain] at h
  obtain ⟨⟨s₁, ty⟩, h₁, h⟩ := ok_bind h
  dsimp only at h
  split at h
  · have := ok_pure h; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, _⟩ := this; exact keeps_input h₁
  · cases h

theorem keeps_operands {items : List Operand} {types : List Nat} {loans : Loans} (h : Mir.operands c s items types = .ok (s', loans)) : Keeps s s' := by
  induction items generalizing s types loans with
  | nil => cases types with
    | nil => have := ok_pure h; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, _⟩ := this; exact .refl _
    | cons => cases h
  | cons item items ih => cases types with
    | nil => cases h
    | cons ty types =>
      simp only [Mir.operands] at h
      obtain ⟨⟨s₁, _, _⟩, h₁, h⟩ := ok_bind h
      obtain ⟨_, _, h⟩ := ok_bind h
      obtain ⟨⟨s₂, _⟩, h₂, h⟩ := ok_bind h
      have := ok_pure h; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      have hk := ih h₂; exact (keeps_operand h₁).1.trans hk

theorem keeps_lend {place : Place} {param : Param} (h : Mir.lend c s place param = .ok s') : Keeps s s' := (weaker_lend h).keeps

theorem keeps_arguments {args : List Arg} {params : List Param} {r : State × List Place × List Place} (h : Mir.arguments c s args params = .ok r) : Keeps s r.1 := by
  induction args generalizing s params r with
  | nil => cases params with
    | nil => cases h; exact .refl _
    | cons => cases h
  | cons arg args ih => cases params with
    | nil => cases h
    | cons param params =>
      simp only [Mir.arguments] at h
      split at h
      · obtain ⟨⟨_, _, _⟩, h₁, h⟩ := ok_bind h
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, h⟩ := ok_if h
        exact (keeps_operand h₁).1.trans (ih h)
      · rename_i b _
        obtain ⟨⟨_, _⟩, h₁, h⟩ := ok_bind h
        obtain ⟨_, _, h⟩ := ok_bind h
        cases b with
        | const => exact (keeps_input h₁).trans (ih h)
        | read place =>
          obtain ⟨_, h⟩ := ok_if h
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, h₂, h⟩ := ok_bind h
          have := ok_pure h; subst this
          have hk := ih h₂; exact ((keeps_input h₁).trans (keeps_shared _ _)).trans hk
      · obtain ⟨_, h⟩ := ok_if h
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, h₁, h⟩ := ok_bind h
        obtain ⟨_, h₂, h⟩ := ok_bind h
        have := ok_pure h; subst this
        have hk := ih h₂; exact (keeps_lend h₁).trans hk
      · obtain ⟨_, h⟩ := ok_if h
        obtain ⟨_, _, h⟩ := ok_bind h
        split at h
        · obtain ⟨_, h₁, h⟩ := ok_bind h
          obtain ⟨_, h₂, h⟩ := ok_bind h
          have := ok_pure h; subst this
          have hk := ih h₂; exact (keeps_lend h₁).trans hk
        · obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, h₂, h⟩ := ok_bind h
          have := ok_pure h; subst this
          have hk := ih h₂; exact ((keeps_touch _ _ _).trans (keeps_shared _ _)).trans hk
      · cases h

/-- What a function without a name can change is what it takes along. -/
theorem keeps_captured {args : List Arg} {params : List Param} {changed : List Place} {loans : Loans} (k : Nat)
    (h : Mir.captured c s args params = .ok (s', changed, loans)) :
    Keeps s s' ∧ (captures k args).map (·.2) = changed ∧ ∀ x ∈ captures k args, (⟨.changes, x.2⟩ : Loan) ∈ loans := by
  induction args generalizing s params changed loans k with
  | nil => cases params with
    | nil => cases h; exact ⟨.refl _, rfl, fun _ h => by simp [captures] at h⟩
    | cons => cases h
  | cons arg args ih => cases params with
    | nil => cases h
    | cons param params =>
      simp only [Mir.captured] at h
      split at h
      · obtain ⟨⟨_, _, _⟩, h₁, h⟩ := ok_bind h
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨⟨s₂, changed', more⟩, h₂, h⟩ := ok_bind h
        have := ok_pure h; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl, rfl⟩ := this
        obtain ⟨i₁, i₂, i₃⟩ := ih (k + 1) h₂
        exact ⟨(keeps_operand h₁).1.trans i₁, i₂, fun x hx => List.mem_append.mpr (.inr (i₃ x hx))⟩
      all_goals first
        | (cases h; done)
        | (obtain ⟨_, h⟩ := ok_if h
           obtain ⟨_, _, h⟩ := ok_bind h
           obtain ⟨_, h₁, h⟩ := ok_bind h
           obtain ⟨⟨s₂, changed', more⟩, h₂, h⟩ := ok_bind h
           have := ok_pure h; simp only [Prod.mk.injEq] at this
           obtain ⟨rfl, rfl, rfl⟩ := this
           obtain ⟨i₁, i₂, i₃⟩ := ih (k + 1) h₂
           refine ⟨(keeps_lend h₁).trans i₁, by simp only [captures, List.map_cons, i₂], fun x hx => ?_⟩
           simp only [captures, List.mem_cons] at hx
           rcases hx with rfl | hx
           · exact List.mem_cons_self ..
           · exact List.mem_cons_of_mem _ (i₃ x hx))

/-- What the checker knows about functions that were made here. -/
def MadeOk (c : Context) (s : State) (made : Made) : Prop := ∀ x, made x ≠ [] → x < c.width ∧ (c.var x).kind = .owned ∧
  (Usable s x → (∀ p ∈ made x, (x, (⟨.changes, p.2⟩ : Loan)) ∈ s.loans) ∧ ((made x).map (·.2)).Pairwise fun a b => a.overlaps b = false)

theorem MadeOk.keep {made : Made} (h : MadeOk c s made) (hk : Keeps s s') : MadeOk c s' made := fun x hx => by
  obtain ⟨h₁, h₂, h₃⟩ := h x hx
  refine ⟨h₁, h₂, fun hu => ?_⟩
  obtain ⟨h₄, h₅⟩ := h₃ (hk.usable x hu)
  exact ⟨fun p hp => hk.loans x _ hu (h₄ p hp), h₅⟩

theorem MadeOk.leave {made : Made} (h : MadeOk c s made) (id : Nat) : MadeOk c s (made.set id []) := fun x hx => by
  by_cases hid : x = id
  · subst hid; simp [Made.set] at hx
  · simp only [Made.set, if_neg hid] at hx ⊢; exact h x hx

/-- A variable gets a new value, which takes `places` along. -/
theorem MadeOk.gets {made : Made} (h : MadeOk c s made) {target : Nat} {loans : Loans} {places : List (Nat × Place)}
    (hplaces : places ≠ [] → target < c.width ∧ (c.var target).kind = .owned ∧ (∀ p ∈ places, (⟨.changes, p.2⟩ : Loan) ∈ loans) ∧
      (places.map (·.2)).Pairwise fun a b => a.overlaps b = false) : MadeOk c (assigned c s target loans) (made.set target places) := fun x hx => by
  by_cases hid : x = target
  · subst hid
    simp only [Made.set, if_true] at hx ⊢
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hplaces hx
    refine ⟨h₁, h₂, fun _ => ⟨fun p hp => ?_, h₄⟩⟩
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, mem_eraseDups (h₃ p hp), rfl⟩))
  · simp only [Made.set, if_neg hid] at hx ⊢
    obtain ⟨h₁, h₂, h₃⟩ := h x hx
    refine ⟨h₁, h₂, fun hu => ?_⟩
    have hw : Weaker c s (endLoans c s target) := (endLoans_spec (c := c) s target).1
    have hu' : Usable (endLoans c s target) x := by
      obtain ⟨u₁, u₂⟩ := hu
      refine ⟨?_, fun h => u₂ (List.mem_filter.mpr ⟨h, by simpa using hid⟩)⟩
      rcases List.mem_cons.mp u₁ with h | h
      · exact absurd h hid
      · exact of_filter h
    obtain ⟨h₄, h₅⟩ := h₃ (hw.usable x hu')
    exact ⟨fun p hp => List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hw.loans x _ hu' (h₄ p hp), by simpa using hid⟩)), h₅⟩

/-- A value changes nothing about functions in other variables. -/
theorem keeps_value {target : Nat} {v : Value} (hp : v.isSimple = true) {loans : Loans} (hc : Mir.value c s target v = .ok (s', loans)) : Keeps s s' := by
  have pass : ∀ {b : Bool} {e : String} {rest : Checked (State × Loans)}, (unless' b e >>= fun _ => rest) = .ok (s', loans) → rest = .ok (s', loans) := by
    intro b e rest h; obtain ⟨_, _, h⟩ := ok_bind h; exact h
  have done : ∀ {s₁ : State} {l : Loans}, (pure (s₁, l) : Checked (State × Loans)) = .ok (s', loans) → s₁ = s' := by
    intro s₁ l h; have := ok_pure h; simp only [Prod.mk.injEq] at this; exact this.1
  cases v with
  | borrow place =>
    simp only [Mir.value] at hc
    split at hc
    · rename_i heq _
      cases heq
      obtain ⟨_, _, hc⟩ := ok_bind hc
      obtain ⟨_, _, hc⟩ := ok_bind hc
      rw [← done hc]; exact (keeps_touch _ _ _).trans (keeps_shared _ _)
    all_goals first | (cases hc; done) | (obtain ⟨_, _, hc⟩ := ok_bind hc; cases hc; done) | simp_all
  | use o =>
    have operand_ : ∀ {ty}, (do let (s, found, loans) ← Mir.operand c s o; c.expect found ty; pure (s, loans)) = .ok (s', loans) → Keeps s s' := by
      intro ty h
      obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind h
      obtain ⟨_, _, h₅⟩ := ok_bind h₄
      rw [← done h₅]; exact (keeps_operand h₃).1
    cases o with
    | const k ty =>
      cases hk : (c.var target).kind with
      | borrowed =>
        simp only [Mir.value, hk] at hc
        obtain ⟨_, _, hc⟩ := ok_bind hc
        obtain ⟨_, _, hc⟩ := ok_bind hc
        rw [← done hc]; exact .refl _
      | owned | pointer => simp only [Mir.value, hk] at hc; exact operand_ (pass hc)
    | copy place => simp only [Mir.value] at hc; exact operand_ (pass hc)
    | move id => simp only [Mir.value] at hc; exact operand_ (pass hc)
  | boxed o =>
    simp only [Mir.value] at hc
    obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind (pass hc)
    have : s₁ = s' := by
      split at h₄
      · obtain ⟨_, _, h₅⟩ := ok_bind h₄; exact done h₅
      · cases h₄
    subst this; exact (keeps_operand h₃).1
  | widen o =>
    simp only [Mir.value] at hc
    obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind (pass hc)
    have : s₁ = s' := by
      split at h₄
      · obtain ⟨_, _, h₅⟩ := ok_bind h₄; exact done h₅
      · cases h₄
    subst this; exact (keeps_operand h₃).1
  | record items =>
    simp only [Mir.value] at hc
    have h := pass hc
    split at h
    · exact keeps_operands h
    · cases h
  | case k items =>
    simp only [Mir.value] at hc
    have h := pass hc
    split at h
    · split at h
      · exact keeps_operands h
      · cases h
    · cases h
  | list items =>
    simp only [Mir.value] at hc
    have h := pass hc
    split at h
    · exact keeps_operands h
    · obtain ⟨_, _, h⟩ := ok_bind h; exact keeps_operands h
    · cases h
  | negate i | not i | convert i =>
    simp only [Mir.value] at hc
    obtain ⟨⟨s₁, llvm⟩, h₃, h₄⟩ := ok_bind (pass hc)
    obtain ⟨_, _, h₅⟩ := ok_bind h₄
    rw [← done h₅]; exact keeps_plain h₃
  | binary o a b =>
    simp only [Mir.value] at hc
    obtain ⟨⟨s₁, ta⟩, h₃, h₄⟩ := ok_bind (pass hc)
    obtain ⟨⟨s₂, tb⟩, h₅, h₆⟩ := ok_bind h₄
    obtain ⟨_, _, h₇⟩ := ok_bind h₆
    have : s₂ = s' := by
      split at h₇ <;> first
        | (cases h₇; done)
        | (obtain ⟨_, _, h₈⟩ := ok_bind h₇; exact done h₈)
    subst this
    exact (keeps_input h₃).trans (keeps_input h₅)
  | length place =>
    simp only [Mir.value] at hc
    obtain ⟨_, _, h⟩ := ok_bind (pass hc)
    obtain ⟨_, _, h⟩ := ok_bind h
    obtain ⟨_, _, h⟩ := ok_bind h
    rw [← done h]; exact keeps_touch _ _ _
  | func symbol =>
    simp only [Mir.value] at hc
    have h := pass hc
    split at h
    · obtain ⟨_, _, h⟩ := ok_bind h; rw [← done h]; exact .refl _
    · cases h
  | closure symbol args =>
    simp only [Mir.value] at hc
    have h := pass hc
    split at h
    · obtain ⟨_, _, h⟩ := ok_bind h
      obtain ⟨⟨s₁, changed, l⟩, h₁, h⟩ := ok_bind h
      obtain ⟨_, _, h⟩ := ok_bind h
      rw [← done h]; exact (keeps_captured 0 h₁).1
    · cases h
  | address | constant | call => simp [Value.isSimple] at hp

theorem pairs_spec {read : List Place} {l : List Place} (h : Mir.apart.pairs read l = true) :
    l.Pairwise (fun a b => a.overlaps b = false) ∧ ∀ a ∈ l, ∀ b ∈ read, a.overlaps b = false := by
  induction l with
  | nil => exact ⟨.nil, fun _ h => by simp at h⟩
  | cons a l ih =>
    simp only [Mir.apart.pairs, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.mem_append] at h
    obtain ⟨h₁, h₂⟩ := ih h.2
    refine ⟨.cons (fun b hb => h.1 b (.inl hb)) h₁, fun x hx b hb => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1 b (.inr hb)
    · exact h₂ x hx b hb

theorem unset (made : Made) (id : Nat) (h : made id = []) : made.set id [] = made := by
  funext x; unfold Made.set; split
  · rename_i h'; rw [h', h]
  · rfl

/-- Every statement keeps what is known about functions that were made here. -/
theorem MadeOk.statement {made : Made} (h : MadeOk c s made) {o : Op} (hclear : o.isClear c s = true) (hp : o.isSimple = true) (hc : Mir.op c s o = .ok s') :
    MadeOk c s' (made.after o) := by
  cases o with
  | assign target v =>
    simp only [Mir.op] at hc
    obtain ⟨_, hb, h₁⟩ := ok_bind hc
    have hb : target < c.width := by simpa using ok_unless hb
    obtain ⟨⟨s₁, loans⟩, hv, h₂⟩ := ok_bind h₁
    obtain ⟨_, h₃⟩ := ok_if h₂
    obtain ⟨_, h₄⟩ := ok_if h₃
    obtain ⟨_, h₅⟩ := ok_if h₄
    have := ok_pure h₅
    subst this
    have hk := h.keep (keeps_value hp hv)
    have plain : MadeOk c (assigned c s₁ target loans) (made.set target []) := hk.gets fun h => absurd rfl h
    cases v with
    | closure symbol args =>
      refine hk.gets fun hne => ?_
      simp only [Mir.value] at hv
      obtain ⟨_, _, hv⟩ := ok_bind hv
      split at hv
      · obtain ⟨_, _, hv⟩ := ok_bind hv
        obtain ⟨⟨s₂, changed, l⟩, hcap, hv⟩ := ok_bind hv
        obtain ⟨_, hap, hv⟩ := ok_bind hv
        have := ok_pure hv; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨_, k₂, k₃⟩ := keeps_captured 0 hcap
        simp only [Mir.apart] at hap
        obtain ⟨hpairs, _⟩ := ok_if hap
        have hpairs := (pairs_spec (by simpa using hpairs)).1
        refine ⟨hb, ?_, k₃, by rw [k₂]; exact hpairs⟩
        -- It is an owned variable, since something is lent.
        simp only [Op.isClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hclear
        rcases hclear.2.2 with h' | h'
        · exfalso
          have none_ : ∀ (k : Nat) (args : List Arg), args.all (·.own?.isSome) = true → captures k args = [] := by
            intro k args
            induction args generalizing k with
            | nil => intro _; rfl
            | cons arg args ih =>
              intro h
              simp only [List.all_cons, Bool.and_eq_true] at h
              cases arg <;> first | exact ih _ h.2 | (simp [Arg.own?] at h; done)
          exact hne (none_ 0 args h')
        · exact h'
      · cases hv
    | use o =>
      cases o with
      | move id =>
        simp only [Made.after]
        have hm : MadeOk c s₁ (made.set id []) := hk.leave id
        refine hm.gets fun hne => ?_
        simp only [Mir.value] at hv
        obtain ⟨_, _, hv⟩ := ok_bind hv
        obtain ⟨⟨s₂, found, ls⟩, hop, hv⟩ := ok_bind hv
        obtain ⟨_, _, hv⟩ := ok_bind hv
        have := ok_pure hv; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨hu, hl⟩ := (keeps_operand hop).2 id rfl
        obtain ⟨m₁, m₂, m₃⟩ := h id hne
        obtain ⟨m₄, m₅⟩ := m₃ hu
        refine ⟨hb, ?_, fun p hp => hl _ (m₄ p hp), m₅⟩
        simp only [Op.isClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hclear
        rcases hclear.2 with h' | h'
        · exact h'
        · exfalso
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
          have : Mir.carries s ⟨some id, []⟩ = true := by
            simp only [Mir.carries, State.carries, List.any_eq_true]
            exact ⟨_, m₄ p hp, by simp⟩
          rw [this] at h'; cases h'
      | const | copy => exact plain
    | borrow | boxed | widen | record | case | list | negate | not | convert | binary | length | func => exact plain
    | address | constant | call => simp [Op.isSimple, Value.isSimple] at hp
  | replace place o =>
    simp only [Mir.op] at hc
    obtain ⟨⟨s₁, _, _⟩, h₁, h₂⟩ := ok_bind hc
    obtain ⟨_, _, h₃⟩ := ok_bind h₂
    obtain ⟨_, _, h₃⟩ := ok_bind h₃
    obtain ⟨_, h₄⟩ := ok_if h₃
    have := ok_pure h₄; subst this
    exact h.keep (((keeps_operand h₁).1.trans (keeps_touch _ _ _)).trans (keeps_changed _ _))
  | unique place =>
    simp only [Mir.op] at hc
    obtain ⟨_, _, h₁⟩ := ok_bind hc
    obtain ⟨_, _, h₁⟩ := ok_bind h₁
    split at h₁
    · have := ok_pure h₁; subst this; exact h
    · obtain ⟨_, _, h₂⟩ := ok_bind h₁
      have := ok_pure h₂; subst this
      have hk := h.keep ((keeps_touch (c := c) s place .alone).trans (keeps_shared _ place))
      exact hk.keep ⟨fun _ h => h, fun _ _ _ h => h⟩
  | release id =>
    simp only [Mir.op] at hc
    obtain ⟨_, h₁⟩ := ok_if hc
    have := ok_pure h₁; subst this
    exact (h.keep (keeps_gone s id)).leave id

/-- After a call, the result takes nothing along. -/
theorem MadeOk.called {made : Made} (h : MadeOk c s made) (hk : Keeps s s') (target : Nat) : MadeOk c (assigned c s' target []) (made.set target []) :=
  (h.keep hk).gets fun h => absurd rfl h

theorem leaveOut_loans {id x : Nat} {l : Loan} (h : (x, l) ∈ s.loans) (hx : x ≠ id) (hl : l.place.root ≠ some id) : (x, l) ∈ (leaveOut c s id).loans := by
  have hin : (x, l) ∈ s.loans.filter (·.1 ≠ id) := List.mem_filter.mpr ⟨h, by simpa using hx⟩
  simp only [leaveOut]
  split
  · exact hin
  · refine List.mem_flatMap.mpr ⟨(x, l), hin, ?_⟩
    simp [hl]

/-- What is known at the start of the next block is enough. -/
theorem MadeOk.jump {made : Made} {known needed : State} (h : MadeOk c known made) (hkept : isKept c known needed = true) (hc : enough c known needed = .ok ()) :
    MadeOk c needed made := by
  simp only [Mir.enough] at hc
  -- First, some variables are left out.
  have hfold : ∀ (l : List Nat) (s : State), (∀ x ∈ l, x ∉ needed.live ∧ (c.var x).kind ≠ .owned) →
      (∀ x p, (x, (⟨.changes, p⟩ : Loan)) ∈ known.loans → x ∈ needed.live → (x, (⟨.changes, p⟩ : Loan)) ∈ s.loans) →
      (∀ x p, (x, (⟨.changes, p⟩ : Loan)) ∈ known.loans → x ∈ needed.live → (x, (⟨.changes, p⟩ : Loan)) ∈ (l.foldl (Mir.leaveOut c) s).loans) := by
    intro l
    induction l with
    | nil => intro s _ h; exact h
    | cons id l ih =>
      intro s hl hs
      refine ih _ (fun y hy => hl y (by simp [hy])) fun x p hin hx => ?_
      obtain ⟨h₁, h₂⟩ := hl id (by simp)
      refine leaveOut_loans (hs x p hin hx) (fun h => h₁ (h ▸ hx)) fun hroot => ?_
      have := List.all_eq_true.mp hkept _ hin
      have hroot : p.root = some id := hroot
      simp [hx, hroot, h₁, h₂] at this
  have hlive : ∀ (l : List Nat) (s : State) x, x ∈ (l.foldl (Mir.leaveOut c) s).live → x ∈ s.live := by
    intro l
    induction l with
    | nil => intro s x h; exact h
    | cons id l ih => intro s x h; exact of_filter (ih _ _ h)
  have hstale : ∀ (l : List Nat) (s : State), (l.foldl (Mir.leaveOut c) s).stale = s.stale := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons id l ih => intro s; exact ih _
  have h' := hfold (known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id) known (fun x hx => by
    have := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact ⟨by simpa using this.2, this.1⟩) fun _ _ h _ => h
  have hl' := hlive (known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id) known
  have hs' := hstale (known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id) known
  generalize ((known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id).foldl (Mir.leaveOut c) known) = k at hc h' hl' hs'
  obtain ⟨_, h₁, hc⟩ := ok_bind hc
  obtain ⟨_, h₂, hc⟩ := ok_bind hc
  obtain ⟨_, _, hc⟩ := ok_bind hc
  obtain ⟨_, h₃, hc⟩ := ok_bind hc
  intro x hx
  obtain ⟨m₁, m₂, m₃⟩ := h x hx
  refine ⟨m₁, m₂, fun hu => ?_⟩
  have hlive₁ : x ∈ k.live := by simpa using ok_unless (ok_forAll h₁ x hu.1)
  have hstale₁ : x ∉ k.stale := by have := ok_unless (ok_forAll h₂ x hu.1); simpa [hu.2] using this
  obtain ⟨m₄, m₅⟩ := m₃ ⟨hl' x hlive₁, by rw [← hs']; exact hstale₁⟩
  refine ⟨fun p hp => ?_, m₅⟩
  have := ok_unless (ok_forAll h₃ _ (h' x p.2 (m₄ p hp) hu.1))
  simpa [hu.1] using this

end Mir
