import Mir.Assign

/-!
Every statement that the checker accepts keeps the invariant, and does nothing wrong.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- Giving up an owner. It is counted later. -/
theorem Inv.giveUp {v : V} (h : Inv c (fun a => extra a + occ a v) m s) (hs : Simple c) : Inv c extra (m.setPending (v.refs ++ m.pending)) s := by
  refine h.more hs ⟨h.counts.fresh, fun a => ?_⟩ (fun _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
  have h₁ := h.counts.count a
  have h₂ := owners_pending (c := c) (m := m) (v.refs ++ m.pending) a
  rw [List.count_append, occ_refs] at h₂
  show m.count a = _
  omega

theorem release_sound (h : Inv c extra m s) (hs : Simple c) {id : Nat} (n : Nat → Int) (hc : Mir.op c s (.release id) = .ok s') :
    (∀ e, m.op c n (.release id) = .error e → e ≠ .memory) ∧ ∀ m', m.op c n (.release id) = .ok m' → Inv c extra m' s' := by
  simp only [Mir.op] at hc
  obtain ⟨hcond, h₁⟩ := ok_if hc
  have := ok_pure h₁; subst this
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, ne_eq, Classical.not_not, Bool.not_eq_false, List.contains_iff_mem] at hcond
  obtain ⟨hk, hl⟩ := hcond
  have hkb : (c.var id).kind ≠ .borrowed := by rw [hk]; nofun
  obtain ⟨v, hv⟩ := h.owned id hl hkb
  simp only [Mem.op, hv, own_whole h hs (h.bound id hl) hkb hv, if_true]
  refine ⟨fun e he => (by cases he), fun m' hm => ?_⟩
  cases hm
  exact (h.gone hs hl hk hv).giveUp hs

/-! ## Assignments -/

/-- To lend a place only ends what else is known about it. -/
theorem lend_ok {place : Place} {param : Param} (hc : Mir.lend c s place param = .ok s') : s' = (touch c s place .write).changed place ∧
    (param.isLent = false → ∃ ty, Mir.write c s place = .ok ty) ∧ (param.isLent = true → ∃ ty, Mir.read c s place = .ok ty) := by
  have rest : ∀ {ty : Nat}, (do c.expect ty param.ty
                                if Mir.carries s place && !param.isLent then throw "a function that changes variables can only be lent"
                                pure ((touch c s place .write).changed place) : Checked State) = .ok s' → s' = (touch c s place .write).changed place := by
    intro ty h
    obtain ⟨_, _, h⟩ := ok_bind h
    obtain ⟨_, h⟩ := ok_if h
    have h : (pure ((touch c s place .write).changed place) : Checked State) = .ok s' := by
      first | exact h | (obtain ⟨_, _, h⟩ := ok_bind h; exact h)
    exact (ok_pure h).symm
  unfold Mir.lend at hc
  cases hl : param.isLent with
  | true =>
    simp only [hl, if_true] at hc rest
    obtain ⟨ty, hw, h₁⟩ := ok_bind hc
    exact ⟨rest h₁, nofun, fun _ => ⟨ty, hw⟩⟩
  | false =>
    simp only [hl, Bool.false_eq_true, if_false] at hc rest
    obtain ⟨ty, hw, h₁⟩ := ok_bind hc
    exact ⟨rest h₁, fun _ => ⟨ty, hw⟩, nofun⟩

theorem weaker_lend {place : Place} {param : Param} (hc : Mir.lend c s place param = .ok s') : Weaker c s s' := by
  rw [(lend_ok hc).1]; exact (touch_spec s place .write).1.trans (weaker_changed _ place)

/-- What a function captures becomes a part of it. -/
theorem captured_sound (h : Inv c extra m s) (hs : Simple c) {args : List Arg} (hp : args.all (·.isCaptured) = true) (n : Nat → Int)
    {params : List Param} {changed : List Place} {loans : Loans} (hc : Mir.captured c s args params = .ok (s', changed, loans)) :
    (∀ e, m.captured c n args = .error e → e ≠ .memory) ∧
      ∀ m' vs, m.captured c n args = .ok (m', vs) →
        Inv c (fun a => extra a + occ a (ofList vs)) m' s' ∧ m'.pending = m.pending ∧ (ofList vs).whole = true := by
  induction args generalizing m s extra params changed loans n with
  | nil =>
    cases params with
    | cons => cases hc
    | nil =>
      have := ok_pure hc; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      refine ⟨fun e he => (by cases he), fun m' vs hv => ?_⟩
      cases hv
      exact ⟨by simpa [ofList, occ] using h, rfl, rfl⟩
  | cons arg args ih =>
    cases params with
    | nil => cases hc
    | cons param params =>
      simp only [List.all_cons, Bool.and_eq_true] at hp
      -- What it can change is only lent when somebody calls it.
      have later : ∀ {s₁ : State} {changed' more}, Weaker c s s₁ → Mir.captured c s₁ args params = .ok (s', changed', more) →
          (∀ e, (m.captured c (fun i => n (i + 1)) args >>= fun r => pure (r.1, .num 0 :: r.2)) = .error e → e ≠ .memory) ∧
          ∀ m' vs, (m.captured c (fun i => n (i + 1)) args >>= fun r => pure (r.1, .num 0 :: r.2)) = .ok (m', vs) →
            Inv c (fun a => extra a + occ a (ofList vs)) m' s' ∧ m'.pending = m.pending ∧ (ofList vs).whole = true := by
        intro s₁ changed' more hw h₁
        obtain ⟨he, hok⟩ := ih (h.weaken hw) (by simpa using hp.2) (fun i => n (i + 1)) h₁
        cases ho : m.captured c (fun i => n (i + 1)) args with
        | error e => exact ⟨fun e' h' => (by cases h'; exact he e ho), fun _ _ h' => by cases h'⟩
        | ok r =>
          obtain ⟨hI, hpend, hwhole⟩ := hok r.1 r.2 ho
          refine ⟨fun e' h' => (by cases h'), fun m' vs' h' => ?_⟩
          cases h'
          exact ⟨by simpa [ofList, occ] using hI, hpend, by rw [show ofList (.num 0 :: r.2) = cons (.num 0) (ofList r.2) from rfl, whole_cons, hwhole]; simp [whole]⟩
      cases arg with
      | borrow => simp [Arg.isCaptured] at hp
      | «mut» place =>
        simp only [Mir.captured] at hc
        split at hc
        · simp_all
        · simp_all
        · rename_i place' heq hk
          cases heq
          obtain ⟨_, hc⟩ := ok_if hc
          obtain ⟨_, _, hc⟩ := ok_bind hc
          obtain ⟨s₁, h₁, h₂⟩ := ok_bind hc
          obtain ⟨⟨s₂, changed', more⟩, h₃, h₄⟩ := ok_bind h₂
          have := ok_pure h₄; simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, _⟩ := this
          simp only [Mem.captured]
          exact later (weaker_lend h₁) h₃
        · cases hc
      | lend place =>
        simp only [Mir.captured] at hc
        split at hc
        · simp_all
        · rename_i place' heq hk
          cases heq
          obtain ⟨_, hc⟩ := ok_if hc
          obtain ⟨_, _, hc⟩ := ok_bind hc
          obtain ⟨s₁, h₁, h₂⟩ := ok_bind hc
          obtain ⟨⟨s₂, changed', more⟩, h₃, h₄⟩ := ok_bind h₂
          have := ok_pure h₄; simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, _⟩ := this
          simp only [Mem.captured]
          exact later (weaker_lend h₁) h₃
        · simp_all
        · cases hc
      | own o =>
        simp only [Mir.captured] at hc
        split at hc
        · rename_i o' heq hk
          cases heq
          obtain ⟨⟨s₁, found, ls⟩, h₁, h₂⟩ := ok_bind hc
          obtain ⟨_, _, h₃⟩ := ok_bind h₂
          obtain ⟨⟨s₂, changed', more⟩, h₄, h₅⟩ := ok_bind h₃
          have := ok_pure h₅; simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, _⟩ := this
          obtain ⟨he, hok⟩ := operand_sound h hs (by simpa [Arg.isCaptured] using hp.1) (n 0) h₁
          simp only [Mem.captured, bind, Except.bind]
          cases ho : m.operand c (n 0) o with
          | error e => exact ⟨fun e' h' => (by cases h'; exact he e ho), fun _ _ h' => by cases h'⟩
          | ok r =>
            obtain ⟨m₁, v⟩ := r
            obtain ⟨hI, hpend, hwhole⟩ := hok m₁ v ho
            obtain ⟨he', hok'⟩ := ih hI (by simpa using hp.2) (fun i => n (i + 1)) h₄
            dsimp only
            cases ho' : m₁.captured c (fun i => n (i + 1)) args with
            | error e => exact ⟨fun e' h' => (by cases h'; exact he' e ho'), fun _ _ h' => by cases h'⟩
            | ok r =>
              obtain ⟨m₂, vs⟩ := r
              refine ⟨fun e' h' => (by cases h'), fun m' vs' h' => ?_⟩
              cases h'
              obtain ⟨hI', hpend', hwhole'⟩ := hok' m₂ vs ho'
              refine ⟨?_, by rw [hpend', hpend], by rw [show ofList (v :: vs) = cons v (ofList vs) from rfl, whole_cons, hwhole, hwhole']; simp⟩
              have e : (fun a => extra a + occ a (ofList (v :: vs))) = fun a => extra a + occ a v + occ a (ofList vs) := by
                funext a; simp [ofList, occ]; omega
              rw [e]; exact hI'
        all_goals first | (cases hc; done) | simp_all

/-- A value can go into a box right away. -/
theorem build_sound {m₀ : Mem} {id : Nat} {v : V} (h : Inv c (fun a => extra a + occ a v) m s) (hs : Simple c) (hp : m.pending = m₀.pending) (hwhole : v.whole = true) :
    OperandSound c extra m₀ s (pure (m.build c id v)) := by
  refine ⟨fun e h' => (by cases h'), fun m' w h' => ?_⟩
  simp only [pure, Except.pure, Except.ok.injEq] at h'
  unfold Mem.build at h'
  split at h' <;> (simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h')
  · exact ⟨h.alloc hs hwhole, hp, rfl⟩
  · exact ⟨h, hp, hwhole⟩

/-- Only a call or `address` could give a pointer a value. -/
theorem value_kind {target : Nat} {v : Value} (hp : v.isSimple = true) {loans : Loans} (hc : Mir.value c s target v = .ok (s', loans)) :
    (c.var target).kind ≠ .pointer := by
  intro hk
  have no : ∀ {e : String} {rest : Checked (State × Loans)},
      (unless' ((c.var target).kind = .owned || (c.var target).kind = .borrowed && !c.counted (c.var target).ty) e >>= fun _ => rest) ≠ .ok (s', loans) := by
    intro e rest h
    obtain ⟨_, h₁, _⟩ := ok_bind h
    have := ok_unless h₁
    simp [hk] at this
  cases v with
  | address | constant | call => simp [Value.isSimple] at hp
  | use o => cases o <;> (simp only [Mir.value, hk] at hc; exact no (by rw [hk]; exact hc))
  | _ => simp only [Mir.value, hk] at hc; exact no (by rw [hk]; exact hc)

theorem value_sound (h : Inv c extra m s) (hs : Simple c) {target : Nat} {v : Value} (hp : v.isSimple = true) (n : Nat → Int) {loans : Loans}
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
          cases hk : (c.var target).kind with
          | pointer => exact absurd hk (value_kind (by simp [Value.isSimple, Operand.isSimple]) hc)
          | owned =>
            simp only [Mir.value, hk] at hc
            obtain ⟨_, h₂⟩ := kinds (by rw [hk]; exact hc)
            obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind h₂
            obtain ⟨_, _, h₅⟩ := ok_bind h₄
            have := ok_pure h₅; simp only [Prod.mk.injEq] at this
            simp only [Mir.operand] at h₃
            obtain ⟨_, _, h₆⟩ := ok_bind h₃
            have := ok_pure h₆; simp_all
          | borrowed =>
            simp only [Mir.value, hk] at hc
            obtain ⟨_, _, h₂⟩ := ok_bind hc
            obtain ⟨_, _, h₃⟩ := ok_bind h₂
            have := ok_pure h₃; simp_all
        subst this
        exact ⟨by simpa [occ] using h, rfl, rfl⟩
    | copy place =>
      simp only [Mir.value] at hc
      obtain ⟨hk, h₂⟩ := kinds hc
      obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind h₂
      obtain ⟨_, _, h₅⟩ := ok_bind h₄
      have := ok_pure h₅; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      exact owned hk (operand_sound h hs hp (n 0) h₃)
    | move id =>
      simp only [Mir.value] at hc
      obtain ⟨hk, h₂⟩ := kinds hc
      obtain ⟨⟨s₁, found, ls⟩, h₃, h₄⟩ := ok_bind h₂
      obtain ⟨_, _, h₅⟩ := ok_bind h₄
      have := ok_pure h₅; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      exact owned hk (operand_sound h hs hp (n 0) h₃)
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
    obtain ⟨he, hok⟩ := operand_sound h hs hp (n 0) h₃
    refine owned hk ⟨fun e h' => ?_, fun m' v h' => ?_⟩
    · simp only [Mem.value, bind, Except.bind] at h'
      cases ho : m.operand c (n 0) o with
      | error e' => rw [ho] at h'; cases h'; exact he e ho
      | ok r => rw [ho] at h'; cases h'
    · simp only [Mem.value, bind, Except.bind] at h'
      cases ho : m.operand c (n 0) o with
      | error e' => rw [ho] at h'; cases h'
      | ok r =>
        obtain ⟨m₁, w⟩ := r
        rw [ho] at h'
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        obtain ⟨h₆, h₇⟩ := hok m₁ w ho
        exact ⟨h₆.alloc hs h₇.2, h₇.1, rfl⟩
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
          exact ⟨h₆.alloc hs h₇.2, h₇.1, rfl⟩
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
    obtain ⟨hk, h₂⟩ := kinds hc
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
    cases ha : m.input c a with
    | error e =>
      have e₁ : m.value c n target (.binary o a b) = .error e := by simp only [Mem.value, ha]; rfl
      rw [e₁]
      exact ⟨.inr (.inr fun _ _ h => by cases h), fun e' h' => (by cases h'; exact he e ha), fun _ _ h' => by cases h'⟩
    | ok u =>
      by_cases ht : ∃ x, x = m.input c b ∧ c.shape (c.var target).ty = .text
      · obtain ⟨_, _, ht⟩ := ht
        refine owned hk ?_
        simp only [Mem.value, ha, ht, bind, Except.bind]
        cases hb : m.input c b with
        | error e => exact ⟨fun e' h' => (by cases h'; exact he' e hb), fun _ _ h' => by cases h'⟩
        | ok u =>
          refine ⟨fun e' h' => (by cases h'), fun m' v h' => ?_⟩
          cases h'
          exact ⟨Inv.alloc (v := .num (n 0)) (by simpa [occ] using hI') hs rfl, rfl, rfl⟩
      · have ht : c.shape (c.var target).ty ≠ .text := fun h => ht ⟨_, rfl, h⟩
        refine number_sound (n := n 0) hI' he' ?_
        simp only [Mem.value, ha, bind, Except.bind]
  | widen o =>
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
    exact owned hk (operand_sound h hs hp (n 0) h₃)
  | length place =>
    simp only [Mir.value] at hc
    obtain ⟨_, h₂⟩ := kinds hc
    obtain ⟨found, h₃, h₄⟩ := ok_bind h₂
    obtain ⟨_, _, h₅⟩ := ok_bind h₄
    obtain ⟨_, _, h₆⟩ := ok_bind h₅
    have := ok_pure h₆; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    obtain ⟨_, _, _, he, _⟩ := read_sound h hs h₃
    have hI := h.weaken (touch_spec (c := c) s place .read).1
    refine number_sound (i := .read place) hI (fun e h' => ?_) (by simp only [Mem.value, Mem.input, bind, Except.bind]; cases m.read c place <;> rfl)
    simp only [Mem.input, bind, Except.bind] at h'
    cases hr : m.read c place with
    | error e' => rw [hr] at h'; cases h'; exact he _ hr
    | ok v => rw [hr] at h'; cases h'
  | case k items =>
    simp only [Value.isSimple] at hp
    simp only [Mir.value] at hc
    obtain ⟨hk, h₂⟩ := kinds hc
    have : ∃ types, Mir.operands c s items types = .ok (s', loans) := by
      split at h₂
      · split at h₂
        · exact ⟨_, h₂⟩
        · cases h₂
      · cases h₂
    obtain ⟨types, h₃⟩ := this
    obtain ⟨he, hok⟩ := operands_sound h hs hp n h₃
    simp only [Mem.value, bind, Except.bind]
    cases ho : m.operands c n items with
    | error e => exact owned hk ⟨fun e' h' => (by cases h'; exact he e ho), fun _ _ h' => by cases h'⟩
    | ok r =>
      obtain ⟨m₁, vs⟩ := r
      obtain ⟨h₆, h₇⟩ := hok m₁ vs ho
      dsimp only
      split
      · split
        · rename_i case₀ _
          refine owned hk (build_sound (v := .cons (.tag case₀.number) (ofList vs)) (by simpa [occ] using h₆) hs h₇.1 (by rw [whole_cons, h₇.2]; simp [whole]))
        · exact owned hk ⟨fun e' h' => (by cases h'; nofun), fun _ _ h' => by cases h'⟩
      · exact owned hk ⟨fun e' h' => (by cases h'; nofun), fun _ _ h' => by cases h'⟩
  | list items =>
    simp only [Value.isSimple] at hp
    simp only [Mir.value] at hc
    obtain ⟨hk, h₂⟩ := kinds hc
    have : ∃ types, Mir.operands c s items types = .ok (s', loans) := by
      split at h₂
      · exact ⟨_, h₂⟩
      · obtain ⟨_, _, h₃⟩ := ok_bind h₂; exact ⟨_, h₃⟩
      · cases h₂
    obtain ⟨types, h₃⟩ := this
    obtain ⟨he, hok⟩ := operands_sound h hs hp n h₃
    simp only [Mem.value, bind, Except.bind]
    cases ho : m.operands c n items with
    | error e => exact owned hk ⟨fun e' h' => (by cases h'; exact he e ho), fun _ _ h' => by cases h'⟩
    | ok r =>
      obtain ⟨m₁, vs⟩ := r
      obtain ⟨h₆, h₇⟩ := hok m₁ vs ho
      refine owned hk ⟨fun e' h' => (by cases h'), fun m' v h' => ?_⟩
      simp only [pure, Except.pure, Except.ok.injEq] at h'
      unfold Mem.buildList at h'
      split at h' <;> (simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h')
      · exact ⟨h₆.alloc hs h₇.2, h₇.1, rfl⟩
      · exact ⟨h₆, h₇⟩
  | func symbol =>
    simp only [Mir.value] at hc
    obtain ⟨_, h₂⟩ := kinds hc
    have : s = s' := by
      split at h₂
      · obtain ⟨_, _, h₃⟩ := ok_bind h₂
        have := ok_pure h₃; simp only [Prod.mk.injEq] at this
        exact this.1
      · cases h₂
    subst this
    refine ⟨.inr (.inr fun m' v h' => ?_), fun e h' => (by cases h'), fun m' v h' => ?_⟩
    · cases h'; intro a; rfl
    · cases h'; exact ⟨by simpa [occ] using h, rfl, rfl⟩
  | closure symbol args =>
    simp only [Value.isSimple] at hp
    simp only [Mir.value] at hc
    obtain ⟨hk, h₂⟩ := kinds hc
    split at h₂
    · rename_i expected found params _ _ _
      obtain ⟨_, _, h₃⟩ := ok_bind h₂
      obtain ⟨⟨s₁, changed, loans'⟩, h₄, h₅⟩ := ok_bind h₃
      obtain ⟨_, _, h₆⟩ := ok_bind h₅
      have := ok_pure h₆; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      obtain ⟨he, hok⟩ := captured_sound h hs hp n h₄
      simp only [Mem.value, bind, Except.bind]
      cases ho : m.captured c n args with
      | error e => exact owned hk ⟨fun e' h' => (by cases h'; exact he e ho), fun _ _ h' => by cases h'⟩
      | ok r =>
        obtain ⟨m₁, vs⟩ := r
        obtain ⟨h₇, h₈⟩ := hok m₁ vs ho
        dsimp only
        have hwhole : (V.cons (.code symbol) (ofList vs)).whole = true := by rw [whole_cons, h₈.2]; simp [whole]
        split
        · refine owned hk ⟨fun e' h' => (by cases h'), fun m' v h' => ?_⟩
          cases h'
          exact ⟨Inv.alloc (v := .cons (.code symbol) (ofList vs)) (by simpa [occ] using h₇) hs hwhole, h₈.1, rfl⟩
        · refine owned hk ⟨fun e' h' => (by cases h'), fun m' v h' => ?_⟩
          cases h'
          exact ⟨by simpa [occ] using h₇, h₈.1, hwhole⟩
    · cases h₂
  | address | constant | call => simp [Value.isSimple] at hp

theorem store_ok {id : Nat} {v : V} (hfree : c.isOwner id = true → m.loc id = none) :
    (∀ e, m.store c id v = .error e → e ≠ .memory) ∧ ∀ m', m.store c id v = .ok m' →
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

theorem assignment_sound (h : Inv c extra m s) (hs : Simple c) {target : Nat} {v : Value} (hp : v.isSimple = true) (n : Nat → Int)
    (hc : Mir.op c s (.assign target v) = .ok s') :
    (∀ e, m.op c n (.assign target v) = .error e → e ≠ .memory) ∧ ∀ m', m.op c n (.assign target v) = .ok m' → Inv c extra m' s' := by
  simp only [Mir.op] at hc
  obtain ⟨_, hb, h₁⟩ := ok_bind hc
  obtain ⟨⟨s₁, loans⟩, hv, h₂⟩ := ok_bind h₁
  obtain ⟨hfree, h₃⟩ := ok_if h₂
  obtain ⟨hgiven, h₄⟩ := ok_if h₃
  obtain ⟨_, h₅⟩ := ok_if h₄
  have hstate := ok_pure h₅
  have hb : target < c.width := by simpa using ok_unless hb
  have hfree : c.isOwner target = true → target ∉ s₁.live := by intro h'; simpa [h'] using hfree
  change assigned c s₁ target loans = s' at hstate
  subst hstate
  by_cases hbor : ∃ place, v = .borrow place
  · obtain ⟨place, rfl⟩ := hbor
    -- Nobody counts this.
    have hk : (c.var target).kind = .borrowed := by
      cases hk : (c.var target).kind with
      | borrowed => rfl
      | pointer | owned =>
        exfalso
        simp only [Mir.value, hk] at hv
        obtain ⟨_, _, h'⟩ := ok_bind hv
        cases h'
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
      cases hm : m.read c place with
      | error e' => rw [hm] at h'; cases h'; exact he e hm
      | ok w =>
        rw [hm] at h'
        exact (store_ok (c := c) (m := m) (id := target) (v := w) (fun h' => by rw [ho] at h'; cases h')).1 e h'
    · intro m' h'
      simp only [Mem.op, Mem.value, bind, Except.bind] at h'
      cases hm : m.read c place with
      | error e' => rw [hm] at h'; cases h'
      | ok w =>
        rw [hm] at h'
        obtain ⟨rfl, hbits⟩ := (store_ok (c := c) (m := m) (id := target) (v := w) (fun h' => by rw [ho] at h'; cases h')).2 m' h'
        obtain ⟨hholds, _, hwhole⟩ := hok w hm
        refine assign_sound hI hs hb (by rw [hk]; nofun) hwhole hfree (fun a => by simp [hk]) hbits fun _ => ?_
        obtain ⟨q, hfit, hholds⟩ := hholds
        rcases holder_or c id with hkid | hkid
        · refine .place id place.path q ?_ (h.bound id hu.1) hkid hfit.any hholds fun known hq => ?_
          · rw [← hl]
            simp only [hroot, if_neg hkid]
            simp [← hroot]
          · have := shared_alone hq
            rwa [show place = ⟨some id, place.path⟩ by rw [← hroot]] at this
        · obtain ⟨x, hx, hcomes⟩ := h.borrowed id hu hkid
          cases hcomes with
          | bits h0 => exact .bits (holds_bits hx h0 hholds)
          | lent r p e₁ e₂ e₃ => exact .lent r (p ++ q) e₁ (e₂.part hfit.simple) (e₃.trans hx hholds)
          | place r path p e₁ e₂ e₃ e₄ e₅ e₆ =>
            -- It comes from the same place as that variable, or a part of it. That one can still be used.
            refine .place r (path ++ place.path) (p ++ q) ?_ e₂ e₃ (e₄.append hfit.any) (e₅.trans hx hholds) fun known hq => ?_
            · rw [← hl]
              simp only [hroot, hkid, if_true]
              refine List.mem_map.mpr ⟨(id, ⟨.like, ⟨some r, path⟩⟩), List.mem_filter.mpr ⟨e₁, by simp⟩, by simp⟩
            · cases hcon : Place.contains ⟨some r, path ++ place.path⟩ known with
              | false => rfl
              | true => have := contains_start hcon; rw [e₆ known (hw.alone _ hq)] at this; cases this
          | left r p e₁ e₂ e₃ e₄ e₅ e₆ =>
            exact .left r (p ++ q) e₁ e₂ (fun h' => e₃ (hw.live r h')) (fun known hq => e₄ known (hw.alone _ hq))
              (fun st hst => (List.mem_append.mp hst).elim (e₅ st) (hfit.simple st)) (e₆.trans hx hholds)
  · have hn : ∀ place, v ≠ .borrow place := fun place e => hbor ⟨place, e⟩
    obtain ⟨hkinds, he, hok⟩ := value_sound h hs hp n hv hn
    have hnp := value_kind hp hv
    constructor
    · intro e h'
      simp only [Mem.op, bind, Except.bind] at h'
      cases hm : m.value c n target v with
      | error e' => rw [hm] at h'; cases h'; exact he e hm
      | ok r =>
        obtain ⟨m₁, w⟩ := r
        rw [hm] at h'
        obtain ⟨hI, _⟩ := hok m₁ w hm
        exact (store_ok fun ho => hI.dead target hb ho (hfree ho)).1 e h'
    · intro m' h'
      simp only [Mem.op, bind, Except.bind] at h'
      cases hm : m.value c n target v with
      | error e' => rw [hm] at h'; cases h'
      | ok r =>
        obtain ⟨m₁, w⟩ := r
        rw [hm] at h'
        obtain ⟨hI, _, hwhole⟩ := hok m₁ w hm
        obtain ⟨rfl, hbits⟩ := (store_ok fun ho => hI.dead target hb ho (hfree ho)).2 m' h'
        by_cases hk : (c.var target).kind = .owned
        · exact assign_sound hI hs hb hnp hwhole hfree (fun a => by simp [hk]) hbits (fun h' => by rw [hk] at h'; cases h')
        · have h0 : ∀ a, occ a w = 0 := by
            rcases hkinds with h' | h' | h'
            · exact absurd h' hk
            · exact hbits h'
            · exact h' m₁ w hm
          exact assign_sound hI hs hb hnp hwhole hfree (fun a => by simp [hk, h0 a]) hbits (fun _ => .bits h0)

/-! ## Changes in place -/

/-- With `alone`, following a place looks at the owners of what is on the way. The checker has made sure that there is only one each time. -/
theorem go_alone (h : Inv c extra m s) {id : Nat} (rest before : List Step) {loc : Loc} {ty : Nat} (hg : m.go c false ⟨.var id, []⟩ (c.var id).ty before = .ok loc)
    (ht : typeAt c (c.var id).ty before = some ty) (ha : aloneOnTheWay c s id before rest = true) : m.go c true loc ty rest = m.go c false loc ty rest := by
  induction rest generalizing before loc ty with
  | nil => rfl
  | cons step rest ih =>
    simp only [aloneOnTheWay, Bool.and_eq_true] at ha
    obtain ⟨h₁, h₂⟩ := ha
    simp only [Mem.go]
    cases hst : stepType c ty step with
    | none => rfl
    | some next =>
      dsimp only
      -- What is behind the pointer here has one owner.
      have deref : (⟨some id, before⟩ : Place) ∈ s.alone → m.deref true loc = m.deref false loc := by
        intro hin
        obtain ⟨i, q, hi, _, _, hfit, hsole⟩ := h.alone _ hin
        simp only [Option.some.injEq] at hi; subst hi
        simp only [Mem.deref, bind, Except.bind]
        cases hv : m.at? loc with
        | error e => rfl
        | ok v =>
          cases v with
          | ref a =>
            obtain ⟨q', hfit', hholds⟩ := Holds.fits hg hv
            obtain ⟨a', ha'⟩ := hsole.1
            have : q' = q := hfit'.unique hfit hholds ha'
            subst this
            have := hsole.2 q' [] a rfl hholds
            simp [this]
          | num | tag | code | lent | nil | cons => rfl
      have same : m.step c true loc ty step = m.step c false loc ty step := by
        cases step with
        | inside => exact deref (by simpa using h₁)
        | field | value | part => rfl
        | element i =>
          simp only [Mem.step]
          split
          · rename_i e hs
            rw [deref ?_]
            cases hw : walk c s id before.reverse with
            | error e => rw [hw] at h₁; cases h₁
            | ok r =>
              obtain ⟨ty', known⟩ := r
              have := walk_type hw
              rw [ht] at this; cases this
              rw [hw] at h₁
              simp only [hs] at h₁
              simpa using h₁
          · rfl
      rw [same]
      cases hl : m.step c false loc ty step with
      | error e => rfl
      | ok loc' =>
        refine ih (before ++ [step]) ?_ ?_ h₂
        · rw [go_last false _ ht step hst, hg]; exact hl
        · rw [typeAt_append, ht]; simp [typeAt, hst]

/-- What the checker has looked at when it lets somebody change a place. -/
theorem write_sound (h : Inv c extra m s) {place : Place} (hfree : ∀ id, place.root = some id → Free c id place.path) {ty : Nat} (hw : Mir.write c s place = .ok ty) :
    ∃ id, place.root = some id ∧ (c.var id).kind ≠ .borrowed ∧ Usable s id ∧ (∀ e, m.locate c true place = .error e → e ≠ .memory) ∧
      ∀ loc, m.locate c true place = .ok loc → Fine m loc.base ∧ ∃ p, Fits m.now place.path p ∧ m.follow true ⟨.var id, []⟩ p = .ok loc := by
  unfold Mir.write at hw
  split at hw
  · cases hw
  · rename_i id hroot
    obtain ⟨hk, h₁⟩ := ok_if hw
    obtain ⟨ty', h₂, h₃⟩ := ok_bind h₁
    obtain ⟨ha, h₄⟩ := ok_if h₃
    have ha : aloneOnTheWay c s id [] place.path = true := by simpa using ha
    obtain ⟨id', known, hr', hu, hwalk⟩ := read_ok h₂
    rw [hroot] at hr'; cases hr'
    obtain ⟨x, hx⟩ := h.owned id hu.1 hk
    obtain ⟨he, hok⟩ := go_sound h hu (h.counts.fine (base := .var id) (Ctx.isRoot_own (h.bound id hu.1) hk) hx) (hfree id hroot) hwalk
    have same := go_alone h place.path [] (loc := ⟨.var id, []⟩) (ty := (c.var id).ty) rfl rfl ha
    refine ⟨id, hroot, hk, hu, ?_, ?_⟩
    · intro e h'; rw [locate_ok hroot, same] at h'; exact he e h'
    · intro loc h'
      rw [locate_ok hroot] at h'
      exact ⟨hok loc (by rw [← same]; exact h'), go_ok h'⟩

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
        rcases hp s (by simp) with rfl | ⟨n, rfl⟩ <;> rcases hq t (by simp) with rfl | ⟨k, rfl⟩
        · obtain ⟨a, ha, h₁⟩ := follow_inside h₁
          obtain ⟨b, hb, h₂⟩ := follow_inside h₂
          rw [ha] at hb; cases hb
          exact ih q _ hp' hq' h₁ h₂ (by simpa [relation] using hr)
        · obtain ⟨a, ha, _⟩ := follow_inside h₁
          exact no_fields (base := l.base) (k := l.path) ha k [] q h₂ hv₂
        · obtain ⟨a, ha, _⟩ := follow_inside h₂
          exact no_fields (base := l.base) (k := l.path) ha n [] p h₁ hv₁
        · by_cases hnk : n = k
          · subst hnk; exact ih q _ hp' hq' h₁ h₂ (by simpa [relation] using hr)
          · simp [relation, hnk] at hr
  exact key p q _ hp hq hf₁ hf₂

theorem relation_flip : ∀ {p q : List Step}, relation p q = .isPart → relation q p = .contains := by
  intro p
  induction p with
  | nil => intro q h; simp [relation] at h
  | cons s p ih =>
    intro q h
    cases q with
    | nil => rfl
    | cons t q => cases s <;> cases t <;> simp only [relation] at h ⊢ <;> (try (repeat' (split at h))) <;> first | (exact ih h) | simp_all

theorem relation_more : ∀ {p q : List Step} (r : List Step), relation p q = .disjoint → relation (p ++ r) q = .disjoint := by
  intro p
  induction p with
  | nil => intro q r h; simp [relation] at h
  | cons s p ih =>
    intro q r h
    cases q with
    | nil => simp [relation] at h
    | cons t q => cases s <;> cases t <;> simp only [List.cons_append, relation] at h ⊢ <;> (try (repeat' (split at h))) <;> first | (exact ih r h) | simp_all

/-- For the paths of two values, there are only three possibilities. -/
theorem paths_cases {id : Nat} {p q : List Step} (hp : simple p) (hq : simple q) {v w : V} (h₁ : Holds m id p v) (h₂ : Holds m id q w) :
    relation p q = .disjoint ∨ p <+: q ∨ ∃ s r, p = q ++ s :: r := by
  cases hr : relation p q with
  | disjoint => exact .inl rfl
  | contains => exact .inr (.inl (relation_cases hr hp hq))
  | unclear => exact absurd hr (relation_clear hp hq h₁ h₂)
  | isPart =>
    obtain ⟨t, ht⟩ := relation_cases (relation_flip hr) hq hp
    cases t with
    | nil => exact .inr (.inl (by rw [← ht]; simp))
    | cons s r => exact .inr (.inr ⟨s, r, ht.symm⟩)

/-- Whatever is still known after a place has changed is about something else, or about what is on the way there. -/
theorem still_there (h : Counts c m extra) {id : Nat} (hid : c.isRoot id) {p : List Step} (hsp : simple p)
    {loc : Loc} {old new : V} (hf : m.follow true ⟨.var id, []⟩ p = .ok loc) (hv : m.at? loc = .ok old) (hc : Changed m m' loc new)
    {q : List Step} {i : Nat} (hri : c.isRoot i) (hsq : simple q) (hn : i = id → ¬ p <+: q)
    {q₁ r : List Step} {b : Nat} (e : q ++ [.inside] = q₁ ++ .inside :: r) (hb : Holds m i q₁ (.ref b)) : Holds m' i q₁ (.ref b) := by
  have hpre := prefix_of_split e
  have hs₁ : simple q₁ := fun x hx => hsq x (hpre.subset hx)
  by_cases hii : i = id
  · subst hii
    have hb' := hb
    obtain ⟨l, hl, hlv⟩ := hb
    rcases paths_cases hs₁ hsp hb' ⟨loc, follow_weaken hf, hv⟩ with hr | ⟨t, ht⟩ | ⟨x, t, ht⟩
    · obtain ⟨h₁, h₂⟩ := follow_change h hid hid hf hc hl hlv fun _ => hr
      exact ⟨l, h₁, h₂⟩
    · cases t with
      | nil => simp at ht; exact absurd (by rw [← ht]; exact hpre) (hn rfl)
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
    · exact absurd (List.IsPrefix.trans ⟨x :: t, ht.symm⟩ hpre) (hn rfl)
  · obtain ⟨l, hl, hlv⟩ := hb
    obtain ⟨h₁, h₂⟩ := follow_change h hid hri hf hc hl hlv fun h' => absurd h'.symm hii
    exact ⟨l, h₁, h₂⟩

/-- There is nothing in the number of a case. -/
theorem tag_end {id : Nat} {q r : List Step} {x : Step} {t : Int} {w : V} (hr : simple (x :: r)) (h₁ : Holds m id q (.tag t)) (h₂ : Holds m id (q ++ x :: r) w) : False := by
  obtain ⟨l, hf, hv⟩ := h₁
  obtain ⟨l', hf', hw⟩ := h₂
  rw [follow_append, hf] at hf'
  simp only [Except.bind] at hf'
  obtain ⟨y, hy, hg⟩ := at_ok hv
  have none_ : ∀ n ks u, m.at? ⟨l.base, l.path ++ n :: ks⟩ ≠ .ok u := by
    intro n ks u hu
    obtain ⟨x, hx, hg'⟩ := at_ok hu
    dsimp only at hx hg'
    rw [hx] at hy; cases hy
    simp [get_append, hg, V.get, V.field] at hg'
  rcases hr x (by simp) with rfl | ⟨n, rfl⟩
  · obtain ⟨a, ha, _⟩ := follow_inside hf'
    rw [hv] at ha; cases ha
  · have key : ∀ (r : List Step) (ks : List Nat), simple r → m.follow false ⟨l.base, l.path ++ n :: ks⟩ r = .ok l' → False := by
      intro r
      induction r with
      | nil => intro ks _ h; simp [Mem.follow, pure, Except.pure] at h; subst h; exact none_ _ _ _ hw
      | cons s r ih =>
        intro ks hs h
        rcases hs s (by simp) with rfl | ⟨j, rfl⟩
        · obtain ⟨a, ha, _⟩ := follow_inside h; exact none_ _ _ _ ha
        · simp only [Mem.follow] at h; exact ih (ks ++ [j]) (fun x hx => hs x (by simp [hx])) (by simpa using h)
    exact key r [] (fun x hx => hr x (by simp [hx])) (by simpa [Mem.follow] using hf')

/-- After something else was put into a place. What stays as it was depends on what the checker has forgotten. -/
theorem changed_inv {s₁ : State} {new old : V} (hI : Inv c (fun a => extra a + occ a new) m s) {id : Nat} (hlive : id ∈ s.live)
    (hlt : id < c.width) (hk : (c.var id).kind ≠ .borrowed) {p : List Step} (hsp : simple p) {loc : Loc}
    (hl : m.follow true ⟨.var id, []⟩ p = .ok loc) (hv : m.at? loc = .ok old) (hchanged : Changed m m' loc new)
    (howners : ∀ a, owners c m' a + occ a old = owners c m a + occ a new) (hcount : ∀ a, m'.count a = m.count a) (hsize : m'.size = m.size)
    (_ : m'.pending = m.pending) (hfresh : ∀ a, m.size ≤ a → m'.heap a = none) (hother : ∀ i, loc.base ≠ .var i → m'.loc i = m.loc i)
    (hsome : ∀ i, (m'.loc i).isSome = (m.loc i).isSome) (hbits : c.counted (c.var id).ty = false → ∀ a, occ a new = 0)
    (hw : Weaker c s s₁) (hno : ∀ q ∈ s₁.alone, ∀ q', q.root = some id → Fits m.now q.path q' → ¬ p <+: q')
    (hindex : ∀ f, f ∈ s₁.alone ∨ f ∈ s₁.cases.map (·.1) → f.isIndexedBy id = true → ∀ n, m.loc id ≠ some (.num n))
    (hcase : ∀ f ∈ s₁.cases, f.1.root = some id → ∀ before q t, before <+: f.1.path → Fits m.now before q → Holds m id (q ++ [.field 0]) (.tag t) →
      Holds m' id (q ++ [.field 0]) (.tag t))
    (hstay : ∀ x r path p₀ q v w, Usable s₁ x → (x, ⟨.like, ⟨some r, path⟩⟩) ∈ s.loans → Fits anyIndex path p₀ → c.isRoot r → Holds m r p₀ v →
      Holds m r (p₀ ++ q) w → Holds m' r (p₀ ++ q) w) :
    Inv₀ c (fun a => extra a + occ a old) m' s₁ := by
  have hid : c.isRoot id := Ctx.isRoot_own hlt hk
  -- Only a variable that owns something can change.
  have base : ∀ i, loc.base = .var i → i = id := by
    intro i hi
    rcases follow_split hl with ⟨h₁, _⟩ | ⟨_, a, _, h₁, _⟩
    · rw [h₁] at hi; cases hi; rfl
    · rw [h₁] at hi; cases hi
  have others : ∀ {r q w}, r ≠ id → c.isRoot r → Holds m r q w → Holds m' r q w := by
    rintro r q w hr hri ⟨l, hf, hlv⟩
    obtain ⟨e₁, e₂⟩ := follow_change hI.counts hid hri hl hchanged hf hlv fun h' => absurd h'.symm hr
    exact ⟨l, e₁, e₂⟩
  have index : ∀ {f : Place}, f ∈ s₁.alone ∨ f ∈ s₁.cases.map (·.1) → ∀ j, .element (.var j) ∈ f.path → (∃ n, m.loc j = some (.num n)) → m'.loc j = m.loc j := by
    rintro f hf j hj ⟨n, hn⟩
    refine hother j fun hb => ?_
    have := base j hb; subst this
    exact hindex f hf (indexed_iff.mpr hj) n hn
  refine ⟨⟨by rw [hsize]; exact hfresh, fun a => ?_⟩, fun x hx => hI.bound x (hw.live x hx), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h₁ := hI.counts.count a
    have h₂ := howners a
    rw [hcount]; omega
  · intro x hx hkx
    obtain ⟨w, hw₁⟩ := hI.owned x (hw.live x hx) hkx
    have := hsome x
    rw [hw₁] at this
    exact Option.isSome_iff_exists.mp this
  · intro x hx hkx
    obtain ⟨w, hw₁⟩ := hI.pointers x hx hkx
    have := hsome x
    rw [hw₁] at this
    exact Option.isSome_iff_exists.mp this
  · intro x hxb ho hx
    have := hI.dead x hxb ho fun h' => hx (hw.owners x ho h')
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
      intro hb; have := base x hb; subst this; exact hk hkx
    · cases hc with
      | bits h0 => exact .bits h0
      | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (others (by have := h₂.outside; omega) h₁ h₃)
      | place r path p h₁ h₂ h₃ h₄ h₅ h₆ =>
        have := hstay x r path p [] w w hu h₁ h₄ (Ctx.isRoot_own h₂ h₃) h₅ (by simpa using h₅)
        exact .place r path p (hw.loans x _ hu h₁) h₂ h₃ h₄ (by simpa using this) fun q hq => h₆ q (hw.alone q hq)
      | left r p h₁ h₂ h₃ h₄ h₅ h₆ =>
        exact .left r p h₁ h₂ (fun h' => h₃ (hw.live r h')) (fun q hq => h₄ q (hw.alone q hq)) h₅
          (others (by rintro rfl; exact h₃ hlive) (Ctx.isRoot_own h₁ (by rw [h₂]; nofun)) h₆)
  · exact hI.around.keep (fun i hi => hother i fun hb => by have := base i hb; omega) (fun r p v hr hri => others (by omega) hri)
      fun _ _ _ _ _ _ b _ _ hb => by rw [hcount]; exact hb
  · intro q hq
    obtain ⟨i, q', hi, h₁, h₂, h₃, h₄⟩ := hI.alone q (hw.alone q hq)
    refine ⟨i, q', hi, h₁, h₂, h₃.still (index (.inl hq)), h₄.keep fun q₁ r b e hb hcb => ⟨?_, by rw [hcount]; exact hcb⟩⟩
    exact still_there hI.counts hid hsp hl hv hchanged (Ctx.isRoot_own h₁ h₂) h₃.simple (fun h' => hno q hq q' (by rw [hi, h']) h₃) e hb
  · intro f hf i hi hu
    have hu' := hw.usable i hu
    refine (hI.cases f (hw.cases f hf) i hi hu').keep (index (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))) fun before q t hb hfit hh => ?_
    by_cases hii : i = id
    · subst hii; exact hcase f hf hi before q t hb hfit hh
    · refine hI.view hu' (fun hki => hother i fun hb => hii (base i hb)) (fun r p₀ hfrom ⟨v, h₁, h₂⟩ => ?_) hh
      have stay : ∀ q w, Holds m r (p₀ ++ q) w → Holds m' r (p₀ ++ q) w := by
        intro q w hq
        by_cases hr : r = id
        · rcases hfrom with ⟨rfl, _⟩ | ⟨_, hroot, hr' | ⟨_, path, hloan, hfit'⟩ | ⟨_, _, hdead⟩⟩
          · exact absurd hr hii
          · omega
          · exact hstay i r path p₀ q v w hu hloan hfit' hroot h₂ hq
          · rw [hr] at hdead; exact absurd hlive hdead
        · exact others hr hfrom.root hq
      exact ⟨⟨v, h₁, by simpa using stay [] v (by simpa using h₂)⟩, stay _ _⟩

theorem replace_sound (h : Inv c extra m s) (hs : Simple c) {place : Place} {o : Operand} (hp : (Op.replace place o).isSimple = true) (n : Nat → Int)
    (hc : Mir.op c s (.replace place o) = .ok s') :
    (∀ e, m.op c n (.replace place o) = .error e → e ≠ .memory) ∧ ∀ m', m.op c n (.replace place o) = .ok m' → Inv c extra m' s' := by
  simp only [Op.isSimple, Bool.and_eq_true] at hp
  simp only [Mir.op] at hc
  obtain ⟨⟨s₁, ty, loans⟩, h₁, h₂⟩ := ok_bind hc
  obtain ⟨ty', hw, h₃⟩ := ok_bind h₂
  obtain ⟨_, _, h₄⟩ := ok_bind h₃
  obtain ⟨_, h₅⟩ := ok_if h₄
  have := ok_pure h₅; subst this
  obtain ⟨he, hok⟩ := operand_sound h hs hp.2 (n 0) h₁
  simp only [Mem.op, bind, Except.bind]
  cases ho : m.operand c (n 0) o with
  | error e => exact ⟨fun e' h' => (by cases h'; exact he e ho), fun _ h' => by cases h'⟩
  | ok r =>
    obtain ⟨m₁, new⟩ := r
    obtain ⟨hI, _, hnewwhole⟩ := hok m₁ new ho
    obtain ⟨id, hroot, hk, hu, hlerr, hlok⟩ := write_sound hI (fun id _ => hs.free id _) hw
    have hid : c.isRoot id := Ctx.isRoot_own (hI.bound id hu.1) hk
    dsimp only
    cases hloc : m₁.locate c true place with
    | error e => exact ⟨fun e' h' => (by cases h'; exact hlerr e hloc), fun _ h' => by cases h'⟩
    | ok loc =>
      obtain ⟨hfine, p, hfit, hl⟩ := hlok loc hloc
      dsimp only
      obtain ⟨huerr, huok⟩ := use_sound hI hu (hs.free id place.path) hfit.any (follow_weaken hl) hfine
      cases hv : m₁.use loc with
      | error e => exact ⟨fun e' h' => (by cases h'; exact huerr e hv), fun _ h' => by cases h'⟩
      | ok old =>
        have hv := (huok old hv).1
        dsimp only
        by_cases htag : ∃ t, old = .tag t
        · obtain ⟨t, rfl⟩ := htag
          exact ⟨fun e' h' => (by cases h'; nofun), fun _ h' => by cases h'⟩
        -- Whether bits are only bits is looked at before anything changes.
        have hcheck : ∀ (r : Run Mem),
            (∀ e, r = .error e → e ≠ .memory) ∧ (∀ m', r = .ok m' → (c.counted (c.var id).ty = false → ∀ a, occ a new = 0) → Inv c extra m' ((touch c s₁ place .write).changed place)) →
            (∀ e, (if (!(place.root.any fun id => c.counted (c.var id).ty)) = true then (bitsOnly new).bind fun _ => r else r) = .error e → e ≠ .memory) ∧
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
        have hhere : Holds m₁ id p old := ⟨loc, follow_weaken hl, hv⟩
        obtain ⟨m₂, hput, hchanged, howners, hcount, hsize, hpend, hfresh, hother, hsome⟩ := put_effect (c := c) (new := new) hI.counts.fresh hbase hv
        have goal := hcheck (m₁.put loc new >>= fun m => pure (m.setPending (old.refs ++ m.pending))) (by
          rw [hput]
          refine ⟨fun e h' => (by cases h'), fun m' h' hbits => ?_⟩
          cases h'
          refine Inv.giveUp ?_ hs
          obtain ⟨hw, hconf⟩ := touch_spec (c := c) s₁ place .write
          have apart : ∀ {q w}, relation q p = .disjoint → Holds m₁ id q w → Holds m₂ id q w := by
            rintro q w hr ⟨l, hf, hlv⟩
            obtain ⟨e₁, e₂⟩ := follow_change hI.counts hid hid hl hchanged hf hlv fun _ => hr
            exact ⟨l, e₁, e₂⟩
          have still : ∀ {f : Place}, f ∈ ((touch c s₁ place .write).changed place).alone ∨ f ∈ ((touch c s₁ place .write).changed place).cases.map (·.1) →
              place.contains f = false ∧ f.isIndexedBy id = false := by
            rintro f (hf | hf)
            · exact ⟨(changed_still hf).1, (changed_still hf).2 id hroot⟩
            · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
              have := (List.mem_filter.mp hf').2
              simp only [hroot, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at this
              exact this
          have hcore := changed_inv (s₁ := (touch c s₁ place .write).changed place) hI hu.1 (hI.bound id hu.1) hk hfit.simple hl hv hchanged howners hcount hsize hpend hfresh hother hsome hbits
            (hw.trans (weaker_changed _ place)) ?_ ?_ ?_ ?_
          · exact ⟨hcore, (hI.weaken (hw.trans (weaker_changed _ place))).holesKeep hs hcore.around fun l hl => changed_lent hchanged hv hnewwhole hl⟩
          · intro q hq q' hr hfit' hpre
            have := contains_of_prefix (p := place) (q := q) (by rw [hroot, hr]) hfit hfit' hpre
            rw [(still (.inl hq)).1] at this; cases this
          · intro f hf hx; rw [(still hf).2] at hx; cases hx
          · intro f hf hr before q t hb hfit' hh
            have hsimple : simple (q ++ [Step.field 0]) := (hfit'.append (.field (n := 0) .nil)).simple
            rcases paths_cases hsimple hfit.simple hh hhere with hr' | hpre | ⟨x, t', e⟩
            · exact apart hr' hh
            · exfalso
              obtain ⟨t', ht⟩ := hpre
              cases t' with
              | nil => simp at ht; subst ht; exact htag ⟨t, (hhere.unique hh)⟩
              | cons x t' => exact tag_end (fun y hy => hfit.simple y (by rw [← ht]; simp only [List.mem_append]; exact .inr hy)) hh (by rw [ht]; exact hhere)
            · -- The whole value was replaced, which the checker has noticed.
              exfalso
              have hpre : p <+: q := by
                rcases List.append_eq_append_iff.mp e with ⟨y, h₃, h₄⟩ | ⟨y, h₃, h₄⟩
                · exact ⟨[], by cases y with
                    | nil => simp at h₃; simp [h₃]
                    | cons z y => simp at h₄⟩
                · exact ⟨y, h₃.symm⟩
              have hin := (still (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))).1
              obtain ⟨more, hmore⟩ := hb
              have := contains_of_prefix (p := place) (q := ⟨some id, before⟩) hroot hfit hfit' hpre
              have := contains_more (t := more) this
              rw [hmore, show (⟨some id, f.1.path⟩ : Place) = f.1 by rw [← hr], hin] at this; cases this
          · intro x r path p₀ q v w hux hmem hfit' hri hv₀ hh
            by_cases hr : r = id
            · subst hr
              have hno := hconf x _ hmem hux
              simp only [Loan.conflicts, Bool.or_eq_false_iff, Place.overlaps, hroot, decide_true, Bool.true_and, decide_eq_false_iff_not, ne_eq,
                Classical.not_not] at hno
              have := (fits_disjoint hfit' hfit hno.1).resolve_right (relation_clear hfit'.simple hfit.simple hv₀ hhere)
              exact apart (relation_more q this) hh
            · obtain ⟨l, hf, hlv⟩ := hh
              obtain ⟨e₁, e₂⟩ := follow_change hI.counts hid hri hl hchanged hf hlv fun h' => absurd h'.symm hr
              exact ⟨l, e₁, e₂⟩)
        have : ∀ (r : Run Mem), (match old, r with | .tag _, _ => throw Fault.types | _, r => r) = r := by
          intro r; cases old <;> first | rfl | exact absurd ⟨_, rfl⟩ htag
        cases old with
        | tag t => exact absurd ⟨t, rfl⟩ htag
        | num | code | lent | ref | nil | cons => exact goal

end Mir
