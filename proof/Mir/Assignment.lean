import Mir.Looks

/-!
All statements that give a variable a value without asking others.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat} {ls : List Loan}

@[simp] theorem isOwn_own (o : Operand) : (Arg.own o).isOwn = true := rfl
@[simp] theorem isOwn_borrow (i : Input) : (Arg.borrow i).isOwn = false := rfl
@[simp] theorem isOwn_mut (p : Place) : (Arg.mut p).isOwn = false := rfl
@[simp] theorem isOwn_lend (p : Place) : (Arg.lend p).isOwn = false := rfl

theorem views_ofList (vs : List V) : (ofList vs).views = vs.flatMap (·.views) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ofList, V.views, ih]

/-- A function without a name owns what it was given, and nothing else. -/
theorem captured_occ {args : List Arg} {params : List Param} {ch rd : List Place} (hp : Passed c true s args params ch rd) {vs : List V} (hlen : args.length = vs.length)
    (hshape : ∀ (i : Nat) (arg : Arg) (v : V), args[i]? = some arg → vs[i]? = some v → Shape' c true arg v) :
    (∀ a, occ a (ofList (List.zipWith (fun arg v => if arg.isOwn then v else .nil) args vs)) = occ a (ofList vs)) ∧
      ∀ u ∈ (ofList vs).views, u ∈ allSeen true args vs := by
  induction hp generalizing vs with
  | nil => cases vs with | nil => exact ⟨fun _ => rfl, by simp [ofList, V.views]⟩ | cons => cases hlen
  | @own o param args params ch rd _ hp ih =>
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      obtain ⟨i₁, i₂⟩ := ih (by simpa using hlen) fun i arg v h₁ h₂ => hshape (i + 1) arg v (by simpa using h₁) (by simpa using h₂)
      cases hshape 0 _ v (by simp; rfl) (by simp) with
      | own hd => exact ⟨fun a => by simp [ofList, occ, i₁ a], fun u hu => by simp [ofList, V.views, data_views hd] at hu; simp [allSeen, i₂ u hu]⟩
  | const _ h => cases h
  | «mut» _ _ _ _ _ hp ih =>
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      obtain ⟨i₁, i₂⟩ := ih (by simpa using hlen) fun i arg v h₁ h₂ => hshape (i + 1) arg v (by simpa using h₁) (by simpa using h₂)
      cases hshape 0 _ v (by simp; rfl) (by simp)
      exact ⟨fun a => by simp [ofList, occ, i₁ a], fun u hu => by simp [ofList, V.views] at hu; simp [allSeen, i₂ u hu]⟩
  | lend _ _ _ hp ih | view _ _ _ _ hp ih | read _ _ _ hp ih =>
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      obtain ⟨i₁, i₂⟩ := ih (by simpa using hlen) fun i arg v h₁ h₂ => hshape (i + 1) arg v (by simpa using h₁) (by simpa using h₂)
      cases hshape 0 _ v (by simp; rfl) (by simp)
      refine ⟨fun a => by simp [ofList, occ, i₁ a], fun u hu => ?_⟩
      simp only [ofList, V.views, List.mem_append] at hu
      simp only [allSeen, seenIn, List.mem_append]
      exact hu.imp (fun h => by simpa [V.views] using h) (i₂ u)

theorem mem_captured {args : List Arg} {l : Loan} : l ∈ captured args ↔ ∃ arg ∈ args, arg.loan? = some l ∨ arg.seen? = some l := by
  simp only [captured, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (⟨a, h₁, h₂⟩ | ⟨a, h₁, h₂⟩)
    · exact ⟨a, h₁, .inl h₂⟩
    · exact ⟨a, h₁, .inr h₂⟩
  · rintro ⟨a, h₁, h₂ | h₂⟩
    · exact .inl ⟨a, h₁, h₂⟩
    · exact .inr ⟨a, h₁, h₂⟩

theorem passed_loans {isCaptured : Bool} {args : List Arg} {params : List Param} {ch rd : List Place} (hp : Passed c isCaptured s args params ch rd) :
    (∀ p ∈ ch, (⟨.changes, p⟩ : Loan) ∈ captured args) ∧ (∀ p ∈ rd, ∃ k, (⟨k, p⟩ : Loan) ∈ captured args) ∧ ∀ l ∈ captured args, l.place ∈ ch ++ rd := by
  have more : ∀ {l : Loan} {arg : Arg} {args : List Arg}, l ∈ captured args → l ∈ captured (arg :: args) := fun h => by
    obtain ⟨a, h₁, h₂⟩ := mem_captured.mp h; exact mem_captured.mpr ⟨a, List.mem_cons_of_mem _ h₁, h₂⟩
  induction hp with
  | nil => exact ⟨by simp, by simp, by simp [captured]⟩
  | own _ _ ih | const _ _ _ ih =>
    refine ⟨fun p h => more (ih.1 p h), fun p h => (ih.2.1 p h).imp fun _ h => more h, fun l hl => ?_⟩
    obtain ⟨a, h₁, h₂⟩ := mem_captured.mp hl
    rcases List.mem_cons.mp h₁ with rfl | h₁
    · simp [Arg.loan?, Arg.seen?] at h₂
    · exact ih.2.2 l (mem_captured.mpr ⟨a, h₁, h₂⟩)
  | @«mut» place _ args₀ _ _ _ _ _ _ _ _ _ ih | @lend place _ args₀ _ _ _ _ _ _ _ ih =>
    refine ⟨fun p h => ?_, fun p h => (ih.2.1 p h).imp fun _ h => more h, fun l hl => ?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · first | exact mem_captured.mpr ⟨.mut p, List.mem_cons_self, .inl rfl⟩ | exact mem_captured.mpr ⟨.lend p, List.mem_cons_self, .inl rfl⟩
      · exact more (ih.1 p h)
    · obtain ⟨a, h₁, h₂⟩ := mem_captured.mp hl
      rcases List.mem_cons.mp h₁ with rfl | h₁
      · simp [Arg.loan?, Arg.seen?] at h₂; subst h₂; simp
      · exact List.mem_cons_of_mem _ (ih.2.2 l (mem_captured.mpr ⟨a, h₁, h₂⟩))
  | @read place _ _ _ _ _ _ _ _ _ ih | @view place _ _ _ _ _ _ _ _ _ _ ih =>
    refine ⟨fun p h => more (ih.1 p h), fun p h => ?_, fun l hl => ?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · first | exact ⟨.changes, mem_captured.mpr ⟨.lend p, List.mem_cons_self, .inl rfl⟩⟩ | exact ⟨.like, mem_captured.mpr ⟨.borrow (.read p), List.mem_cons_self, .inr rfl⟩⟩
      · exact (ih.2.1 p h).imp fun _ h => more h
    · obtain ⟨a, h₁, h₂⟩ := mem_captured.mp hl
      rcases List.mem_cons.mp h₁ with rfl | h₁
      · simp [Arg.loan?, Arg.seen?] at h₂; subst h₂; simp
      · have := ih.2.2 l (mem_captured.mpr ⟨a, h₁, h₂⟩)
        simp only [List.mem_append, List.mem_cons] at this ⊢
        exact this.imp (fun h => h) .inr

theorem all_own {args : List Arg} (h : args.all (·.isOwn) = true) : captured args = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl
  obtain ⟨a, ha, h'⟩ := mem_captured.mp hl
  have := List.all_eq_true.mp h a ha
  cases a <;> simp_all [Arg.isOwn, Arg.loan?, Arg.seen?]

/-- To make a function without a name. -/
theorem closure_sound (h : Inv c extra m s) {t : Nat} (hk : (c.var t).kind = .owned ∨ (c.var t).kind = .borrowed ∧ c.counted (c.var t).ty = false) {symbol : String}
    {args : List Arg} {params : List Param} (n : Nat → Int) (hc : give c true s args params = .ok s')
    (hlt : (c.var t).isLent = true ∨ args.all (·.seen?.isNone) = true) :
    ValueSound c extra m s' t (captured args) (m.value c n t (.closure symbol args)) := by
  obtain ⟨⟨s₁, ch, rd⟩, hc, ha⟩ := ok_bind hc
  obtain ⟨_, ha, hs⟩ := ok_bind ha
  cases ok_pure hs
  obtain ⟨_, hp⟩ := pass_state hc
  obtain ⟨he, hok⟩ := pass_sound h n hc
  obtain ⟨h₁, h₂, h₃⟩ := apart_ok ha
  obtain ⟨hl₁, hl₂, hl₃⟩ := passed_loans hp
  have hnp : c.isPointer t = false := by rcases hk with hk | ⟨hk, _⟩ <;> simp [Context.isPointer, hk]
  refine ValueSound.bind (fun e h' => ?_) ?_
  · rcases run_error h' with h' | ⟨⟨m₁, vs₀⟩, hv, h'⟩
    · exact he e h'
    · obtain ⟨hI, _, hg⟩ := hok m₁ vs₀ hv
      have hroots : ∀ p ∈ ch ++ rd, ∀ x, p.root = some x → Usable s' x := fun p hp x hx => by
        obtain ⟨_, hr⟩ := h₂ p hp; obtain ⟨_, _, hr', hu, _⟩ := read_ok hr; rw [hx] at hr'; cases hr'; exact hu
      rcases run_error h' with h' | ⟨_, _, h'⟩
      · exact (looks_sound hI (Less.refl s') hp h₁ h₂ h₃ ⟨hl₁, hl₂⟩ hroots hg).1 e h'
      · exact (run_no_error h').elim
  · rintro ⟨m₁, vs⟩ hv
    obtain ⟨⟨m₂, vs₀⟩, hv₀, hv⟩ := run_ok hv
    obtain ⟨vs', hvs, hv⟩ := run_ok hv
    cases run_pure hv
    obtain ⟨hI, hpend, hg⟩ := hok _ vs₀ hv₀
    -- What is true in every state that knows less.
    have gifts : ∀ s₀, Less c s' s₀ → (∀ p ∈ ch ++ rd, ∀ x, p.root = some x → Usable s₀ x) → Gifts c m₁ s₀ (captured args) true ch rd args vs ∧ _ :=
      fun s₀ h₀ hr => (looks_sound hI h₀ hp h₁ h₂ h₃ ⟨hl₁, hl₂⟩ hr hg).2 vs hvs
    have hroots' : ∀ p ∈ ch ++ rd, ∀ x, p.root = some x → Usable s' x := fun p hp x hx => by
      obtain ⟨_, hr⟩ := h₂ p hp; obtain ⟨_, _, hr', hu, _⟩ := read_ok hr; rw [hx] at hr'; cases hr'; exact hu
    obtain ⟨g₀, hocc⟩ := gifts s' (Less.refl s') hroots'
    obtain ⟨hocc₂, hviews⟩ := captured_occ hp g₀.shapes.1 g₀.shapes.2
    have hI : Inv c (fun a => extra a + occ a (.cons (.code symbol) (ofList vs))) m₁ s' := by
      have : (fun a => extra a + occ a (.cons (.code symbol) (ofList vs))) = fun a => extra a + occ a (ofList vs₀) := by
        funext a; simp only [occ]; rw [hocc a, hocc₂ a]; omega
      rw [this]; exact hI
    by_cases hown : (args.all (·.isOwn) && !(c.var t).isLent) = true
    · -- It has only what it owns, and is on the heap.
      obtain ⟨hown', hlent⟩ := Bool.and_eq_true_iff.mp hown
      have hnone : captured args = [] := all_own hown'
      have hd : (V.cons (.code symbol) (ofList vs)).isData = true := by
        simp only [V.isData, Bool.true_and]
        refine data_ofList fun v hv => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        have hi' : i < args.length := by rw [g₀.shapes.1]; exact hi
        have hs := g₀.shapes.2 i args[i] vs[i] (by simp [hi']) (by simp [hi])
        have := List.all_eq_true.mp hown' args[i] (List.getElem_mem hi')
        cases hs' : args[i] <;> rw [hs'] at hs this <;> simp [Arg.isOwn] at this
        cases hs; assumption
      dsimp only
      rw [if_pos hown, hnone]
      exact data_sound hk (hI.alloc hd) hpend rfl
    · dsimp only
      rw [if_neg hown]
      refine ⟨fun e he => (run_no_error he).elim, fun m' v' he => ?_⟩
      cases run_pure he
      refine ⟨hpend, _, hI, fun hbits => ⟨fun a => ?_, fun s₀ h₀ hr => ?_⟩⟩
      · rcases hk with hk | ⟨hk, hcn⟩
        · simp [hk]
        · simp only [hk, reduceCtorEq, if_false, Nat.add_zero]
          rw [(isBits_spec (hbits hnp hcn)).2 a]; rfl
      · obtain ⟨g, _⟩ := gifts s₀ h₀ fun p hp x hx => by
          rcases List.mem_append.mp hp with hp | hp
          · exact hr _ (hl₁ p hp) x hx
          · obtain ⟨_, hk⟩ := hl₂ p hp; exact hr _ hk x hx
        have haddrs : (V.cons (.code symbol) (ofList vs)).addrs = vs.flatMap (·.addrs) := by simp [V.addrs, addrs_ofList]
        have hI₀ := hI.less h₀
        have hfree : ∀ a ∈ (V.cons (.code symbol) (ofList vs)).addrs, ∀ b, Points c m₁ b a → (c.core m₁ s₀).Free b := by
          intro a ha b hb
          rw [haddrs] at ha
          obtain ⟨w, h₁, h₂, _⟩ := g.opens a ha
          cases h₁.points.unique hI₀.counts hb; exact h₂
        refine ⟨fun h => (by rw [hnp] at h; cases h), fun _ => ?_, hbits, hr, fun a ha => ?_, by rw [haddrs]; exact g.self, fun u hu => ?_, seen_of hI₀.toInv₀ hfree,
          fun h => by rw [hnp] at h; cases h⟩
        · by_cases hchange : ∃ p, (⟨.changes, p⟩ : Loan) ∈ captured args
          · exact .inr hchange
          · refine .inl (.inr ⟨?_, ?_⟩)
            · -- Otherwise it would be on the heap.
              cases hlent : (c.var t).isLent with
              | true => rfl
              | false =>
                exfalso
                have hnone := hlt.resolve_left (by simp [hlent])
                simp only [hlent, Bool.not_false, Bool.and_true, List.all_eq_true, Classical.not_forall] at hown
                obtain ⟨arg, harg, hno⟩ := hown
                have hnone := List.all_eq_true.mp hnone arg harg
                cases arg with
                | own => simp [Arg.isOwn] at hno
                | «mut» p | lend p => exact hchange ⟨p, mem_captured.mpr ⟨_, harg, .inl rfl⟩⟩
                | borrow i =>
                  cases i with
                  | read p => simp [Arg.seen?] at hnone
                  | const => exact absurd harg (no_const hp _ _)
            · rw [haddrs, List.eq_nil_iff_forall_not_mem]
              intro a ha
              obtain ⟨_, _, _, p, hp', _⟩ := g.opens a ha
              exact hchange ⟨p, hl₁ p hp'⟩
        · rw [haddrs] at ha
          obtain ⟨w, h₁, _⟩ := g.opens a ha; exact ⟨w, h₁⟩
        · have hall : u ∈ allSeen true args vs ∨ u.refs = [] := by
            simp only [sourcesOf, List.mem_append] at hu
            rcases hu with hu | hu
            · right
              rcases hk with hk | ⟨hk, hcn⟩
              · simp [hk] at hu
              · split at hu
                · simp only [List.mem_singleton] at hu; subst hu; exact isBits_refs (hbits hnp hcn)
                · cases hu
            · exact .inl (hviews u (by simpa [V.views] using hu))
          rcases hall with hall | hall
          · refine (g.sources u hall).imp (fun h => h) fun ⟨w, h₁, _⟩ => ⟨w, h₁.all fun a ha b hb => h₁.self a (by simpa [V.addrs] using ha) b hb⟩
          · exact .inl hall
where
  no_const : ∀ {args : List Arg} {params : List Param} {ch rd : List Place}, Passed c true s' args params ch rd → ∀ k ty, Arg.borrow (.const k ty) ∉ args := by
    intro args params ch rd hp
    generalize hcap : true = isCaptured at hp
    induction hp with
    | nil => simp
    | const _ h => rw [← hcap] at h; cases h
    | own _ _ ih | «mut» _ _ _ _ _ _ ih | lend _ _ _ _ ih | view _ _ _ _ _ ih | read _ _ _ _ ih => intro k ty; simpa using ih k ty

theorem plain_sound (h : Inv c extra m s) {i : Input} {llvm : String} (hc : Mir.plain c s i = .ok (s', llvm)) : (∀ e, m.input c i = .error e → e ≠ .memory) ∧ Inv c extra m s' := by
  obtain ⟨⟨s₁, ty⟩, h₁, h₂⟩ := ok_bind hc
  dsimp only at h₂
  split at h₂
  · cases ok_pure h₂; exact input_sound h h₁
  · cases h₂

/-- Whether a value is made by others. -/
def Value.asks : Value → Bool
  | .call _ _ => true
  | _ => false

theorem ValueSound.pure_ {t : Nat} {m₁ : Mem} {v : V} (hk : (c.var t).kind = .owned ∨ (c.var t).kind = .borrowed ∧ c.counted (c.var t).ty = false)
    (h : Inv c extra m₁ s') (hp : m₁.pending = m.pending) (hd : v.isBits = true) : ValueSound c extra m s' t [] (pure (m₁, v)) :=
  data_sound hk (by simpa [(isBits_spec hd).2] using h) hp (isBits_spec hd).1

theorem operand_value (h : Inv c extra m s) {t : Nat} (hk : (c.var t).kind = .owned ∨ (c.var t).kind = .borrowed ∧ c.counted (c.var t).ty = false) {o : Operand} {n : Int}
    {ty : Nat} (hc : Mir.operand c s o = .ok (s', ty, [])) : ValueSound c extra m s' t [] (m.operand c n o) := by
  obtain ⟨he, hok⟩ := operand_sound h n hc
  refine ⟨he, fun m' v hv => ?_⟩
  obtain ⟨hI, hp, hd, _⟩ := hok m' v hv
  exact (data_sound (m := m) hk hI hp hd).2 _ _ rfl

/-- **Every value that is made without asking others.** -/
theorem value_sound (h : Inv c extra m s) {t : Nat} {v : Value} (hlent : (c.var t).kind = .pointer → (c.var t).isLent = false) (n : Nat → Int) (hno : v.asks = false)
    (hc : Mir.value c s t v = .ok (s', ls)) : ValueSound c extra m s' t ls (m.value c n t v) := by
  have mine : ((c.var t).kind = .owned || (c.var t).kind = .borrowed && !c.counted (c.var t).ty) = true →
      (c.var t).kind = .owned ∨ (c.var t).kind = .borrowed ∧ c.counted (c.var t).ty = false := by simp
  cases v with
  | call => cases hno
  | borrow place =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    obtain ⟨ty, h₁, hc⟩ := ok_bind hc
    obtain ⟨_, _, hc⟩ := ok_bind hc
    obtain ⟨_, hlt, hc⟩ := ok_bind hc
    obtain ⟨s₁, h₂, hc⟩ := ok_bind hc
    have hc := ok_pure hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨x, _, hr, _⟩ := read_ok h₁
    have := borrow_sound h (by simpa using ok_unless hk) h₁ h₂ (by simpa using ok_unless hlt) hr
    simp only [borrowed, hr]; exact this
  | address place =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    obtain ⟨ty, h₁, hc⟩ := ok_bind hc
    obtain ⟨_, _, hc⟩ := ok_bind hc
    obtain ⟨_, hcar, hc⟩ := ok_bind hc
    obtain ⟨s₁, h₂, hc⟩ := ok_bind hc
    have hc := ok_pure hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hk : (c.var t).kind = .pointer := by simpa using ok_unless hk
    exact address_sound h (by simp [Context.isPointer, hk, hlent hk]) h₁ (by simpa using ok_unless hcar) h₂
  | use v =>
    cases v with
    | const k found =>
      obtain ⟨_, hk, hc⟩ := ok_bind hc
      obtain ⟨_, _, hc⟩ := ok_bind hc
      obtain ⟨_, _, hc⟩ := ok_bind hc
      cases ok_pure hc
      have hk : (c.var t).kind ≠ .pointer := by simpa using ok_unless hk
      have hnp : c.isPointer t = false := by simp [Context.isPointer, hk]
      refine ⟨fun e he => (run_no_error he).elim, fun m' v' he => ?_⟩
      cases run_pure he
      exact ⟨rfl, extra, h, fun hbits => ⟨fun a => by simp [occ], fun s₀ h₀ _ => new_data (h.less h₀).toInv₀ (by simp) rfl (.inr rfl) hnp fun _ => rfl⟩⟩
    | copy place =>
      obtain ⟨_, hk, hc⟩ := ok_bind hc
      obtain ⟨⟨s₁, found, loans⟩, h₁, hc⟩ := ok_bind hc
      obtain ⟨_, _, hc⟩ := ok_bind hc
      have hc := ok_pure hc
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hl : loans = [] := by
        obtain ⟨_, _, h₂⟩ := ok_bind h₁
        split at h₂
        · obtain ⟨_, _, h₂⟩ := ok_bind h₂; cases ok_pure h₂; rfl
        · obtain ⟨_, h₂⟩ := ok_if h₂; obtain ⟨_, _, h₂⟩ := ok_bind h₂; cases ok_pure h₂; rfl
      subst hl
      exact operand_value (n := n 0) h (mine (ok_unless hk)) h₁
    | move id =>
      obtain ⟨_, hk, hc⟩ := ok_bind hc
      obtain ⟨⟨s₁, found, loans⟩, h₁, hc⟩ := ok_bind hc
      obtain ⟨_, _, hc⟩ := ok_bind hc
      have hc := ok_pure hc
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact move_sound (n := n 0) h (mine (ok_unless hk)) h₁
  | widen v =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    obtain ⟨⟨s₁, found, loans⟩, h₁, hc⟩ := ok_bind hc
    dsimp only at hc
    split at hc
    · obtain ⟨_, _, hc⟩ := ok_bind hc
      obtain ⟨_, hl, hc⟩ := ok_bind hc
      cases ok_pure hc
      have hl : loans = [] := by simpa using ok_unless hl
      subst hl
      exact operand_value (n := n 0) h (mine (ok_unless hk)) h₁
    · cases hc
  | boxed v =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    split at hc
    · obtain ⟨s₁, h₁, hc⟩ := ok_bind hc
      cases ok_pure hc
      obtain ⟨_, h₂, _⟩ := whole_ok h₁
      obtain ⟨he, hok⟩ := operand_sound h (n 0) h₂
      refine ValueSound.bind he fun ⟨m₁, v'⟩ hv => ?_
      obtain ⟨hI, hp, hd, _⟩ := hok m₁ v' hv
      exact data_sound (mine (ok_unless hk)) (hI.alloc hd) hp rfl
    · cases hc
  | negate v | not v | convert v =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    obtain ⟨⟨s₁, llvm⟩, h₁, hc⟩ := ok_bind hc
    obtain ⟨_, _, hc⟩ := ok_bind hc
    cases ok_pure hc
    obtain ⟨he, hI⟩ := plain_sound h h₁
    exact ValueSound.bind he fun _ _ => .pure_ (mine (ok_unless hk)) hI rfl rfl
  | binary op a b =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    obtain ⟨⟨s₁, ty₁⟩, h₁, hc⟩ := ok_bind hc
    obtain ⟨⟨s₂, ty₂⟩, h₂, hc⟩ := ok_bind hc
    obtain ⟨_, _, hc⟩ := ok_bind hc
    obtain ⟨_, _, hc⟩ := ok_bind hc
    cases ok_pure hc
    obtain ⟨he₁, hI₁⟩ := input_sound h h₁
    obtain ⟨he₂, hI₂⟩ := input_sound hI₁ h₂
    refine ValueSound.bind he₁ fun _ _ => ValueSound.bind he₂ fun _ _ => ?_
    split
    · exact data_sound (mine (ok_unless hk)) (Inv.alloc (v := .num (n 0)) (by simpa [occ] using hI₂) rfl) rfl rfl
    · exact .pure_ (mine (ok_unless hk)) hI₂ rfl rfl
  | length place =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    obtain ⟨ty, h₁, hc⟩ := ok_bind hc
    obtain ⟨_, _, hc⟩ := ok_bind hc
    obtain ⟨_, _, hc⟩ := ok_bind hc
    obtain ⟨s₁, h₂, hc⟩ := ok_bind hc
    cases ok_pure hc
    obtain ⟨_, _, _, _, _, _, he, _⟩ := read_sound h.toInv₀ h₁
    exact ValueSound.bind he fun _ _ => .pure_ (mine (ok_unless hk)) (h.less (use_ok h₂).1) rfl rfl
  | record items =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    split at hc
    · obtain ⟨s₁, h₁, hc⟩ := ok_bind hc
      cases ok_pure hc
      obtain ⟨he, hok⟩ := operands_sound h n h₁
      refine ValueSound.bind he fun ⟨m₁, vs⟩ hv => ?_
      obtain ⟨hI, hp, hd⟩ := hok m₁ vs hv
      obtain ⟨j₁, j₂, j₃⟩ := build_sound (id := t) hI hd
      exact data_sound (mine (ok_unless hk)) j₁ (j₂.trans hp) j₃
    · cases hc
  | case k items =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    split at hc
    · split at hc
      · obtain ⟨s₁, h₁, hc⟩ := ok_bind hc
        cases ok_pure hc
        obtain ⟨he, hok⟩ := operands_sound h n h₁
        refine ValueSound.bind he fun ⟨m₁, vs⟩ hv => ?_
        obtain ⟨hI, hp, hd⟩ := hok m₁ vs hv
        dsimp only
        split
        · split
          · rename_i case _
            obtain ⟨j₁, j₂, j₃⟩ := build_sound (id := t) (v := .cons (.tag case.number) (.ofList vs)) (by simpa [occ] using hI) (by simpa [V.isData] using hd)
            exact data_sound (mine (ok_unless hk)) j₁ (j₂.trans hp) j₃
          · exact ⟨fun e he => (by cases he; nofun), fun _ _ he => by cases he⟩
        · exact ⟨fun e he => (by cases he; nofun), fun _ _ he => by cases he⟩
      · cases hc
    · cases hc
  | list items =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    have done : ∀ {types}, Mir.operands c s items types = .ok s' → ValueSound c extra m s' t [] (m.value c n t (.list items)) := by
      intro types h₁
      obtain ⟨he, hok⟩ := operands_sound h n h₁
      refine ValueSound.bind he fun ⟨m₁, vs⟩ hv => ?_
      obtain ⟨hI, hp, hd⟩ := hok m₁ vs hv
      obtain ⟨j₁, j₂, j₃⟩ := buildList_sound (id := t) hI hd
      exact data_sound (mine (ok_unless hk)) j₁ (j₂.trans hp) j₃
    split at hc
    · obtain ⟨s₁, h₁, hc⟩ := ok_bind hc
      cases ok_pure hc; exact done h₁
    · obtain ⟨_, _, hc⟩ := ok_bind hc
      obtain ⟨s₁, h₁, hc⟩ := ok_bind hc
      cases ok_pure hc; exact done h₁
    · cases hc
  | func symbol =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    split at hc
    · obtain ⟨_, _, hc⟩ := ok_bind hc
      cases ok_pure hc
      exact .pure_ (mine (ok_unless hk)) h rfl rfl
    · cases hc
  | closure symbol args =>
    obtain ⟨_, hk, hc⟩ := ok_bind hc
    split at hc
    · obtain ⟨_, _, hc⟩ := ok_bind hc
      obtain ⟨_, hlt, hc⟩ := ok_bind hc
      obtain ⟨s₁, h₁, hc⟩ := ok_bind hc
      cases ok_pure hc
      exact closure_sound h (mine (ok_unless hk)) n h₁ (by simpa only [Bool.or_eq_true] using ok_unless hlt)
    · cases hc

/-- What the checker has looked at when a variable gets a value. -/
theorem assign_ok {t : Nat} {v : Value} (hc : Mir.op c s (.assign t v) = .ok s') : ∃ s₁ loans, Mir.value c s t v = .ok (s₁, loans) ∧ t < c.width ∧
    (c.isOwner t = true → t ∉ s₁.live) ∧ ((c.var t).kind = .pointer → (c.var t).isLent = false) ∧
    (∀ l ∈ loans, ∀ x, l.place.root = some x → x ≠ t ∧ Usable ((endLoans c s₁ t).forget t) x) ∧ s' = assigned c s₁ t loans := by
  obtain ⟨_, h₁, hc⟩ := ok_bind hc
  obtain ⟨_, _, hc⟩ := ok_bind hc
  obtain ⟨⟨s₁, loans⟩, h₂, hc⟩ := ok_bind hc
  obtain ⟨h₃, hc⟩ := ok_if hc
  obtain ⟨h₄, hc⟩ := ok_if hc
  obtain ⟨h₅, hc⟩ := ok_if hc
  obtain ⟨_, _, hc⟩ := ok_bind hc
  obtain ⟨_, h₆, hc⟩ := ok_bind hc
  refine ⟨s₁, loans, h₂, by simpa using ok_unless h₁, fun ho hl => h₃ (by simp [ho, hl]), fun hk => ?_, fun l hl x hx => ⟨?_, ?_⟩, (ok_pure hc).symm⟩
  · cases hlent : (c.var t).isLent with
    | false => rfl
    | true => exact absurd (by simp [hlent, hk]) h₄
  · rintro rfl; exact h₅ (List.any_eq_true.mpr ⟨l, hl, by simp [hx]⟩)
  · have := List.all_eq_true.mp (ok_unless h₆) l hl
    simp only [hx, Option.all_some, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at this
    exact ⟨this.1, by simpa using this.2⟩

/-- A value that is right becomes that of a variable. -/
theorem ValueSound.store {t : Nat} {loans : List Loan} {r : Run (Mem × V)} (hv : ValueSound c extra m s' t loans r) (ht : t < c.width) (hfree : c.isOwner t = true → t ∉ s'.live)
    (hroots : ∀ l ∈ loans, ∀ x, l.place.root = some x → x ≠ t ∧ Usable ((endLoans c s' t).forget t) x) :
    (∀ e, (r >>= fun r => r.1.store c t r.2) = .error e → e ≠ .memory) ∧ ∀ m', (r >>= fun r => r.1.store c t r.2) = .ok m' →
      Inv c extra m' (assigned c s' t loans) ∧ m'.pending = m.pending := by
  obtain ⟨he, hok⟩ := hv
  constructor
  · intro e h'
    rcases run_error h' with h' | ⟨⟨m₁, v⟩, hv, h'⟩
    · exact he e h'
    · obtain ⟨_, _, hI, _⟩ := hok m₁ v hv
      exact (store_ok fun ho => hI.dead t ht ho (hfree ho)).1 e h'
  · intro m' h'
    obtain ⟨⟨m₁, v⟩, hv, h'⟩ := run_ok h'
    obtain ⟨hp, _, hI, hrest⟩ := hok m₁ v hv
    obtain ⟨rfl, hbits⟩ := (store_ok fun ho => hI.dead t ht ho (hfree ho)).2 m' h'
    obtain ⟨hcount, hnew⟩ := hrest hbits
    exact ⟨assign_sound hI ht hfree hroots (fun s₀ h₀ hr => (hnew s₀ h₀ hr).mono fun l => mem_eraseDups.symm) hcount, hp⟩

theorem assignment_sound (h : Inv c extra m s) {t : Nat} {v : Value} (n : Nat → Int) (hno : v.asks = false) (hc : Mir.op c s (.assign t v) = .ok s') :
    (∀ e, m.op c n (.assign t v) = .error e → e ≠ .memory) ∧ ∀ m', m.op c n (.assign t v) = .ok m' → Inv c extra m' s' := by
  obtain ⟨s₁, loans, h₁, ht, hfree, hlent, hroots, rfl⟩ := assign_ok hc
  obtain ⟨he, hok⟩ := (value_sound h hlent n hno h₁).store ht hfree hroots
  exact ⟨he, fun m' h' => (hok m' h').1⟩

/-- **Every statement that asks nobody else.** -/
theorem op_sound (h : Inv c extra m s) {o : Op} (n : Nat → Int) (hno : ∀ t v, o = .assign t v → v.asks = false) (hc : Mir.op c s o = .ok s') :
    (∀ e, m.op c n o = .error e → e ≠ .memory) ∧ ∀ m', m.op c n o = .ok m' → Inv c extra m' s' := by
  cases o with
  | assign t v => exact assignment_sound h n (hno t v rfl) hc
  | replace place v => exact replace_sound h n hc
  | unique place => exact unique_sound h n hc
  | release id => exact release_sound h n hc

end Mir
