import Mir.Lend

/-!
Calling a function, and returning from it. The caller waits meanwhile, and what it knows stays true.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-! ## Arguments -/

theorem Holds.within {i : Nat} {p q : List Step} {v w : V} (h₁ : Holds m i p v) (h₂ : m.Within v q w) : Holds m i (p ++ q) w := by
  obtain ⟨l, hf, hv⟩ := h₁
  obtain ⟨l', hf', hw⟩ := h₂
  obtain ⟨x, hx, hg⟩ := at_ok hv
  have same : ∀ (k : List Nat) (u : V), Mem.at? { m with loc := fun _ => some v } ⟨.var 0, k⟩ = .ok u → m.at? ⟨l.base, l.path ++ k⟩ = .ok u := by
    intro k u hu
    obtain ⟨y, hy, hgy⟩ := at_ok hu
    simp only [Mem.content, Option.some.injEq] at hy; subst hy
    exact at_of hx (by simp [get_append, hg, hgy])
  have key : ∀ (q : List Step) (k : List Nat) (l' : Loc), Mem.follow { m with loc := fun _ => some v } false ⟨.var 0, k⟩ q = .ok l' →
      Mem.at? { m with loc := fun _ => some v } l' = .ok w → ∃ l'', m.follow false ⟨l.base, l.path ++ k⟩ q = .ok l'' ∧ m.at? l'' = .ok w := by
    intro q
    induction q with
    | nil => intro k l' hf' hw; simp [Mem.follow, pure, Except.pure] at hf'; subst hf'; exact ⟨_, rfl, same k w hw⟩
    | cons s q ih =>
      intro k l' hf' hw
      cases s with
      | field n => simp only [Mem.follow] at hf' ⊢; simpa using ih (k ++ [n]) l' hf' hw
      | inside =>
        simp only [Mem.follow, bind, Except.bind] at hf' ⊢
        cases hu : Mem.at? { m with loc := fun _ => some v } ⟨.var 0, k⟩ with
        | error e => simp [hu] at hf'
        | ok u =>
          rw [hu] at hf'; rw [same k u hu]
          cases u with
          | ref a =>
            -- From there on, only the heap matters.
            simp only [Bool.false_and] at hf' ⊢
            have hP : ∀ base x, (∃ a, base = Base.obj a) → Mem.content { m with loc := fun _ => some v } base = some x → m.content base = some x := by
              rintro _ x ⟨a, rfl⟩ h; exact h
            obtain ⟨h₁, h₂⟩ := follow_keep (m := { m with loc := fun _ => some v }) (m' := m) (fun base => ∃ a, base = Base.obj a) hP
              (fun _ a _ _ => ⟨a, rfl⟩) (loc := ⟨.obj a, []⟩) ⟨a, rfl⟩ (by simpa using hf')
            exact ⟨l', by simpa using h₁, at_keep (m := { m with loc := fun _ => some v }) (fun base => ∃ a, base = Base.obj a) hP h₂ hw⟩
          | num | tag | code | lent | nil | cons => cases hf'
      | value | part | element => cases hf'
  obtain ⟨l'', h₄, h₅⟩ := key q [] l' hf' hw
  exact ⟨l'', by rw [follow_append, hf]; simpa using h₄, h₅⟩

theorem gone_spec {id x : Nat} (h : Usable (gone c s id) x) : x ≠ id := by
  have := (List.mem_filter.mp h.1).2
  simpa using this

/-- `s'` has nothing that `s` does not have. -/
structure Less (s s' : State) : Prop where
  alone : ∀ q ∈ s'.alone, q ∈ s.alone
  usable : ∀ x, Usable s' x → Usable s x
  cases : ∀ f ∈ s'.cases, f ∈ s.cases
  loans : ∀ l ∈ s'.loans, l ∈ s.loans

theorem Less.refl (s : State) : Less s s := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem Less.trans {s₁ s₂ s₃ : State} (h₁ : Less s₁ s₂) (h₂ : Less s₂ s₃) : Less s₁ s₃ :=
  ⟨fun q h => h₁.alone q (h₂.alone q h), fun x h => h₁.usable x (h₂.usable x h), fun f h => h₁.cases f (h₂.cases f h), fun l h => h₁.loans l (h₂.loans l h)⟩

theorem less_touch (s : State) (place : Place) (how : Use) : Less s (touch c s place how) := by
  have hw := (touch_spec (c := c) s place how).1
  exact ⟨hw.alone, hw.usable, hw.cases, invalidate_loans _ _ _⟩

theorem less_shared (s : State) (place : Place) : Less s (s.shared place) :=
  ⟨fun _ h => of_filter h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem less_changed (s : State) (place : Place) : Less s (s.changed place) :=
  ⟨fun _ h => of_filter h, fun _ h => h, fun _ h => of_filter h, fun _ h => h⟩

theorem less_gone (s : State) (id : Nat) : Less s (gone c s id) := by
  have h := less_touch (c := c) s ⟨some id, []⟩ .write
  refine h.trans ⟨fun _ h => of_filter h, fun x hu => ?_, fun _ h => of_filter h, fun _ h => of_filter h⟩
  have hx := gone_spec hu
  exact ⟨of_filter hu.1, fun h' => hu.2 (List.mem_filter.mpr ⟨h', by simpa using hx⟩)⟩

theorem Shut.less {place : Place} (h : Shut c s place) (hl : Less s s') : Shut c s' place :=
  ⟨fun q hq => h.alone q (hl.alone q hq), fun f hf => h.cases f (hl.cases f hf), fun x loan hx hu => h.loans x loan (hl.loans _ hx) (hl.usable x hu)⟩

/-- What a variable has stays where it is, if it can still be used after an operand was given away. -/
theorem operand_keeps (h : Inv c extra m s) (hs : Simple c) {o : Operand} (hp : o.isSimple = true) {n : Int} {ty : Nat} {loans : Loans}
    (hc : Mir.operand c s o = .ok (s', ty, loans)) {v : V} (hm : m.operand c n o = .ok (m', v)) :
    (∀ x p w, Usable s' x → Holds m x p w → Holds m' x p w) ∧ Less s s' := by
  cases o with
  | const k kty =>
    obtain ⟨t, _, h₂⟩ := ok_bind hc
    have := ok_pure h₂; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    cases hm
    exact ⟨fun _ _ _ _ h => h, .refl _⟩
  | move id =>
    simp only [Mir.operand] at hc
    obtain ⟨t, h₁, h₂⟩ := ok_bind hc
    obtain ⟨_, h₃⟩ := ok_if h₂
    have := ok_pure h₃; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    refine ⟨fun x p w hu hh => ?_, less_gone s id⟩
    have hx := gone_spec hu
    simp only [Mem.operand] at hm
    split at hm
    · split at hm <;> cases hm
      refine hh.keep (· ≠ .var id) ?_ (fun _ _ _ _ => by simp) (by simpa using hx)
      intro base w hb hw
      cases base with
      | var j => have : j ≠ id := by simpa using hb
                 simpa [Mem.content, Mem.setLoc, this] using hw
      | obj b => exact hw
    · cases hm
  | copy place =>
    simp only [Mir.operand] at hc
    obtain ⟨t, h₁, h₂⟩ := ok_bind hc
    obtain ⟨hw, _⟩ := touch_spec (c := c) s place .read
    constructor
    · intro x p w _ hh
      obtain ⟨id, hroot, hu, he, hv⟩ := read_sound h hs h₁
      simp only [Mem.operand, bind, Except.bind] at hm
      cases hr : m.read c place with
      | error e' => rw [hr] at hm; cases hm
      | ok u =>
        rw [hr] at hm
        dsimp only at hm
        split at hm
        · obtain ⟨m₁, hm₁, hcontent, _⟩ := retain_effect (Counts.there_refs (hv u hr).2.1) h.counts.fresh
          rw [hm₁] at hm
          cases hm
          exact hh.more fun base v hb => by rw [hcontent]; exact hb
        · cases hb : bitsOnly u with
          | error e' => rw [hb] at hm; cases hm
          | ok _ => rw [hb] at hm; cases hm; exact hh
    · split at h₂
      · have := ok_pure h₂; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, _⟩ := this
        exact less_touch s place .read
      · obtain ⟨_, h₃⟩ := ok_if h₂
        have := ok_pure h₃; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, _⟩ := this
        exact (less_touch s place .read).trans (less_shared _ place)

/-- What is known about an argument that is only lent: it has no pointers, or is at a place that can still be read. -/
def LentAs (m : Mem) (s : State) (read : List Place) (v : V) : Prop :=
  (∀ a, occ a v = 0) ∨ ∃ place ∈ read, ∃ x p, place.root = some x ∧ Fits anyIndex place.path p ∧ (Usable s x → Holds m x p v) ∧
    ∀ q ∈ s.alone, place.contains q = false

/-- What the arguments of a call are. -/
structure ArgsSound (c : Ctx) (extra : Nat → Nat) (m m' : Mem) (s s' : State) (args : List Arg) (params : List Param) (read : List Place) (vs : List V) : Prop where
  inv : Inv c (fun a => extra a + (given a args vs).sum) m' s'
  pending : m'.pending = m.pending
  length : vs.length = args.length
  keeps : ∀ x p w, Usable s' x → Holds m x p w → Holds m' x p w
  less : Less s s'
  kinds : ∀ (i : Nat) param, params[i]? = some param → ∃ v, vs[i]? = some v ∧
    (param.kind = .owned ∧ (∀ a, (given a args vs)[i]? = some (occ a v)) ∧ (∃ o, args[i]? = some (.own o)) ∨
     param.kind = .borrowed ∧ (∀ a, (given a args vs)[i]? = some 0) ∧ LentAs m' s' read v ∧ (∃ b, args[i]? = some (.borrow b)) ∨
     param.kind = .pointer ∧ (∀ a, (given a args vs)[i]? = some 0) ∧ ∃ place, args[i]? = some (.mut place))
  /-- The same, for those who do not know the parameters. -/
  lent : ∀ arg v, (arg, v) ∈ args.zip vs → (¬ ∃ b, arg = .borrow b) ∨ LentAs m' s' read v
  whole : ∀ v ∈ vs, v.whole = true
  /-- The places of `mut` arguments are free, whatever the other arguments are. -/
  shut : ∀ place, Arg.mut place ∈ args → Shut c s' place ∧ ∀ id, place.root = some id → (c.var id).kind ≠ .borrowed
  params : params.length = args.length

theorem LentAs.more {read read' : List Place} {v : V} (h : LentAs m s read v) (hk : ∀ x p w, Usable s' x → Holds m x p w → Holds m' x p w)
    (hl : Less s s') (hr : ∀ p ∈ read, p ∈ read') : LentAs m' s' read' v := by
  rcases h with h | ⟨place, h₁, x, p, h₂, h₃, h₄, h₅⟩
  · exact .inl h
  · exact .inr ⟨place, hr _ h₁, x, p, h₂, h₃, fun h => hk _ _ _ h (h₄ (hl.usable x h)), fun q hq => h₅ q (hl.alone q hq)⟩

theorem args_sound (h : Inv c extra m s) (hs : Simple c) {args : List Arg} (hp : args.all (·.isSimple) = true) (n : Nat → Int)
    {params : List Param} {changed read : List Place} (hc : Mir.arguments c s args params = .ok (s', changed, read)) :
    (∀ e, m.args c n args = .error e → e ≠ .memory) ∧ ∀ m' vs, m.args c n args = .ok (m', vs) → ArgsSound c extra m m' s s' args params read vs := by
  induction args generalizing m s extra params changed read n with
  | nil =>
    cases params with
    | cons => cases hc
    | nil =>
      have := ok_pure hc; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      refine ⟨fun e he => (by cases he), fun m' vs hv => ?_⟩
      cases hv
      exact ⟨by simpa [given] using h, rfl, rfl, fun _ _ _ _ h => h, .refl _, fun i param hi => by simp at hi, fun _ _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, rfl⟩
  | cons arg args ih =>
    cases params with
    | nil => cases hc
    | cons param params =>
      simp only [List.all_cons, Bool.and_eq_true] at hp
      -- How the first one goes together with the others.
      have together : ∀ {m₁ s₁ v changed' read'} (_ : Inv c (fun a => extra a + (given a [arg] [v]).sum) m₁ s₁) (_ : m₁.pending = m.pending)
          (_ : ∀ x p w, Usable s₁ x → Holds m x p w → Holds m₁ x p w) (_ : Less s s₁) (_ : v.whole = true)
          (_ : param.kind = .owned ∧ (∃ o, arg = .own o) ∨ param.kind = .borrowed ∧ (∀ a, given a [arg] [v] = [0]) ∧ LentAs m₁ s₁ read v ∧ (∃ b, arg = .borrow b) ∨
            param.kind = .pointer ∧ (∀ a, given a [arg] [v] = [0]) ∧ ∃ place, arg = .mut place ∧ Shut c s₁ place ∧ ∀ id, place.root = some id → (c.var id).kind ≠ .borrowed)
          (_ : ∀ p ∈ read', p ∈ read) (_ : Mir.arguments c s₁ args params = .ok (s', changed', read')),
          (∀ e, (m₁.args c (fun i => n (i + 1)) args >>= fun r => pure (r.1, v :: r.2)) = .error e → e ≠ .memory) ∧
          ∀ m' vs, (m₁.args c (fun i => n (i + 1)) args >>= fun r => pure (r.1, v :: r.2)) = .ok (m', vs) →
            ArgsSound c extra m m' s s' (arg :: args) (param :: params) read vs := by
        intro m₁ s₁ v changed' read' hI hpend hkeeps hless hwhole hkind hread hrest
        obtain ⟨he, hok⟩ := ih hI (by simpa using hp.2) (fun i => n (i + 1)) hrest
        cases ha : m₁.args c (fun i => n (i + 1)) args with
        | error e => exact ⟨fun e' h' => (by cases h'; exact he e ha), fun _ _ h' => by cases h'⟩
        | ok r =>
          obtain ⟨m₂, vs⟩ := r
          have hr := hok m₂ vs ha
          refine ⟨fun e' h' => (by cases h'), fun m' vs' h' => ?_⟩
          cases h'
          have hgiven : ∀ a, given a (arg :: args) (v :: vs) = given a [arg] [v] ++ given a args vs := fun a => by simp [given]
          have lentAs : LentAs m₁ s₁ read v → LentAs m₂ s' read v := fun h => h.more hr.keeps hr.less fun _ h => h
          have lentIn : ∀ {w}, LentAs m₂ s' read' w → LentAs m₂ s' read w :=
            fun h => h.more (fun _ _ _ _ h => h) (.refl _) hread
          refine ⟨?_, by rw [hr.pending, hpend], by simp [hr.length], fun x p w hu hh => hr.keeps x p w hu (hkeeps x p w (hr.less.usable x hu) hh),
            hless.trans hr.less, ?_, ?_, ?_, ?_, by simp [hr.params]⟩
          · have e : (fun a => extra a + (given a (arg :: args) (v :: vs)).sum) = fun a => extra a + (given a [arg] [v]).sum + (given a args vs).sum := by
              funext a; rw [hgiven]; simp; omega
            rw [e]; exact hr.inv
          · intro i param' hi
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
              refine ⟨v, by simp, ?_⟩
              rcases hkind with ⟨h₁, o, rfl⟩ | ⟨h₁, h₂, h₃, b, rfl⟩ | ⟨h₁, h₂, place, rfl, _⟩
              · exact .inl ⟨h₁, fun a => by simp [given], o, rfl⟩
              · exact .inr (.inl ⟨h₁, fun a => by rw [hgiven, h₂]; simp, lentAs h₃, b, rfl⟩)
              · exact .inr (.inr ⟨h₁, fun a => by rw [hgiven, h₂]; simp, place, rfl⟩)
            | succ i =>
              simp only [List.getElem?_cons_succ] at hi
              obtain ⟨w, hw, hkinds⟩ := hr.kinds i param' hi
              have shift : ∀ a, (given a (arg :: args) (v :: vs))[i + 1]? = (given a args vs)[i]? := fun a => by simp [given]
              refine ⟨w, by simpa using hw, ?_⟩
              rcases hkinds with ⟨h₁, h₂, o, h₃⟩ | ⟨h₁, h₂, h₃, b, h₄⟩ | ⟨h₁, h₂, place, h₃⟩
              · exact .inl ⟨h₁, fun a => by rw [shift]; exact h₂ a, o, by simpa using h₃⟩
              · exact .inr (.inl ⟨h₁, fun a => by rw [shift]; exact h₂ a, lentIn h₃, b, by simpa using h₄⟩)
              · exact .inr (.inr ⟨h₁, fun a => by rw [shift]; exact h₂ a, place, by simpa using h₃⟩)
          · intro arg' w hw
            simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hw
            rcases hw with ⟨rfl, rfl⟩ | hw
            · rcases hkind with ⟨_, o, rfl⟩ | ⟨_, _, h, _⟩ | ⟨_, _, place, rfl, _⟩
              · exact .inl nofun
              · exact .inr (lentAs h)
              · exact .inl nofun
            · exact (hr.lent arg' w hw).imp (fun h => h) lentIn
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hwhole
            · exact hr.whole w hw
          · intro place hin
            rcases List.mem_cons.mp hin with hin | hin
            · rcases hkind with ⟨_, o, rfl⟩ | ⟨_, _, _, b, rfl⟩ | ⟨_, _, place', rfl, h₁, h₂⟩
              · cases hin
              · cases hin
              · cases hin; exact ⟨h₁.less hr.less, h₂⟩
            · exact hr.shut place hin
      cases arg with
      | «mut» place =>
        simp only [Mir.arguments] at hc
        split at hc
        · simp_all
        · simp_all
        · rename_i place' heq hk
          cases heq
          obtain ⟨hlent, hc⟩ := ok_if hc
          obtain ⟨_, _, hc⟩ := ok_bind hc
          obtain ⟨s₁, h₁, h₂⟩ := ok_bind hc
          obtain ⟨⟨s₂, changed', read'⟩, h₃, h₄⟩ := ok_bind h₂
          have := ok_pure h₄; simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl, rfl⟩ := this
          simp only [Mir.lend, if_neg hlent] at h₁
          obtain ⟨ty, hw, h₁⟩ := ok_bind h₁
          obtain ⟨_, _, h₁⟩ := ok_bind h₁
          obtain ⟨_, h₁⟩ := ok_if h₁
          have h₁ : (pure ((touch c s place .write).changed place) : Checked State) = .ok s₁ := by
            first | exact h₁ | (obtain ⟨_, _, h₁⟩ := ok_bind h₁; exact h₁)
          have := ok_pure h₁; subst this
          have hholder : ∀ id, place.root = some id → (c.var id).kind ≠ .borrowed := by
            intro id hroot
            unfold Mir.write at hw
            rw [hroot] at hw
            exact (ok_if hw).1
          simp only [Mem.args, bind, Except.bind]
          exact together (m₁ := m) (v := .num 0) (by simpa [given, occ] using h.weaken ((touch_spec s place .write).1.trans (weaker_changed _ place))) rfl
            (fun _ _ _ _ h => h) ((less_touch s place .write).trans (less_changed _ place)) rfl
            (.inr (.inr ⟨hk, fun a => by simp [given, occ], place, rfl, .after s place, hholder⟩)) (fun _ h => h) h₃
        · cases hc
      | own o =>
        simp only [Mir.arguments] at hc
        split at hc
        · rename_i o' heq hk
          cases heq
          obtain ⟨⟨s₁, found, loans⟩, h₁, h₂⟩ := ok_bind hc
          obtain ⟨_, _, h₃⟩ := ok_bind h₂
          obtain ⟨_, h₄⟩ := ok_if h₃
          obtain ⟨he, hok⟩ := operand_sound h hs (by simpa [Arg.isSimple] using hp.1) (n 0) h₁
          simp only [Mem.args, bind, Except.bind]
          cases ho : m.operand c (n 0) o with
          | error e => exact ⟨fun e' h' => (by cases h'; exact he e ho), fun _ _ h' => by cases h'⟩
          | ok r =>
            obtain ⟨m₁, v⟩ := r
            obtain ⟨hI, hpend, hwhole⟩ := hok m₁ v ho
            obtain ⟨k₁, k₂⟩ := operand_keeps h hs (by simpa [Arg.isSimple] using hp.1) h₁ ho
            exact together (by simpa [given] using hI) hpend k₁ k₂ hwhole (.inl ⟨hk, o, rfl⟩) (fun _ h => h) h₄
        all_goals first | (cases hc; done) | simp_all
      | borrow i =>
        simp only [Mir.arguments] at hc
        split at hc
        · simp_all
        · rename_i i' heq hk
          cases heq
          obtain ⟨⟨s₁, found⟩, h₁, h₂⟩ := ok_bind hc
          obtain ⟨_, _, h₃⟩ := ok_bind h₂
          cases i with
          | const k ty =>
            dsimp only at h₃
            obtain ⟨_, _, h₄⟩ := ok_bind h₁
            have := ok_pure h₄; simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, _⟩ := this
            exact together (m₁ := m) (v := .num (n 0)) (by simpa [given] using h) rfl (fun _ _ _ _ h => h) (.refl _) rfl
              (.inr (.inl ⟨hk, fun a => by simp [given], .inl fun a => rfl, _, rfl⟩)) (fun _ h => h) h₃
          | read place =>
            dsimp only at h₃
            obtain ⟨_, h₄⟩ := ok_if h₃
            obtain ⟨_, _, h₄⟩ := ok_bind h₄
            obtain ⟨⟨s₂, changed', read'⟩, h₅, h₆⟩ := ok_bind h₄
            have := ok_pure h₆; simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, rfl, rfl⟩ := this
            obtain ⟨t, h₇, h₈⟩ := ok_bind h₁
            have := ok_pure h₈; simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, _⟩ := this
            obtain ⟨id, hroot, hu, he, hv⟩ := read_sound h hs h₇
            have hw := (touch_spec (c := c) s place .read).1.trans (weaker_shared _ place)
            simp only [Mem.args, bind, Except.bind]
            cases hr : m.read c place with
            | error e => exact ⟨fun e' h' => (by cases h'; exact he e hr), fun _ _ h' => by cases h'⟩
            | ok v =>
              obtain ⟨⟨p, hfit, hholds⟩, _, hwhole⟩ := hv v hr
              exact together (m₁ := m) (v := v) (by simpa [given] using h.weaken hw) rfl (fun _ _ _ _ h => h) ((less_touch s place .read).trans (less_shared _ place)) hwhole
                (.inr (.inl ⟨hk, fun a => by simp [given], .inr ⟨place, by simp, id, p, hroot, hfit.any,
                  fun _ => hholds, fun q hq => shared_alone hq⟩, _, rfl⟩)) (fun _ h => by simp [h]) h₅
        all_goals first | (cases hc; done) | simp_all

/-- What the checker finds out about all arguments together. -/
theorem apart_ok {changed read : List Place} (h : Mir.apart c s changed read = .ok ()) : (∀ p ∈ read, ∃ x, p.root = some x ∧ Usable s x) ∧
    changed.Pairwise (fun a b => a.overlaps b = false) ∧ (∀ a ∈ changed, ∀ b ∈ read, a.overlaps b = false) ∧
    ∀ p ∈ changed, (∀ id, p.root = some id → (c.var id).kind ≠ .borrowed) → ∃ ty, Mir.write c s p = .ok ty := by
  simp only [Mir.apart] at h
  obtain ⟨hpairs, h⟩ := ok_if h
  obtain ⟨_, _, h⟩ := ok_bind h
  obtain ⟨hvalid, h⟩ := ok_if h
  obtain ⟨_, _, h⟩ := ok_bind h
  have hwrite : changed.all (fun place => (Mir.write c s place).isOk || place.root.any fun id => (c.var id).kind = .borrowed) = true := by
    by_cases hc : changed.all (fun place => (Mir.write c s place).isOk || place.root.any fun id => (c.var id).kind = .borrowed) = true
    · exact hc
    · simp only [hc, Bool.not_false, if_true] at h; cases h
  have pairs : ∀ {l : List Place}, Mir.apart.pairs read l = true → l.Pairwise (fun a b => a.overlaps b = false) ∧ ∀ a ∈ l, ∀ b ∈ read, a.overlaps b = false := by
    intro l
    induction l with
    | nil => intro _; exact ⟨.nil, fun _ h => by simp at h⟩
    | cons a l ih =>
      intro h
      simp only [Mir.apart.pairs, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.mem_append] at h
      obtain ⟨h₁, h₂⟩ := ih h.2
      refine ⟨.cons (fun b hb => h.1 b (.inl hb)) h₁, fun x hx b hb => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1 b (.inr hb)
      · exact h₂ x hx b hb
  obtain ⟨h₁, h₂⟩ := pairs (by simpa using hpairs)
  refine ⟨fun p hp => ?_, h₁, h₂, fun p hp hk => ?_⟩
  · simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hvalid
    have := hvalid p (by simp [hp])
    cases hr : p.root with
    | none => simp [hr] at this
    | some x => exact ⟨x, rfl, by simpa [hr, Usable] using this⟩
  · have := List.all_eq_true.mp hwrite p hp
    cases hw : Mir.write c s p with
    | ok ty => exact ⟨ty, rfl⟩
    | error e =>
      exfalso
      rw [hw] at this
      cases hr : p.root with
      | none => simp [hr, Except.isOk, Except.toBool] at this
      | some id => simp [hr, Except.isOk, Except.toBool] at this; exact hk id hr this

/-- The places that are changed are those of the `mut` arguments. -/
theorem arguments_changed {s s' : State} {args : List Arg} {params : List Param} {changed read : List Place} (h : Mir.arguments c s args params = .ok (s', changed, read)) :
    changed = args.filterMap (·.mut?) := by
  induction args generalizing s s' params changed read with
  | nil =>
    cases params with
    | cons => cases h
    | nil => have := ok_pure h; simp only [Prod.mk.injEq] at this; simp [← this.2.1]
  | cons arg args ih =>
    cases params with
    | nil => cases h
    | cons param params =>
      cases arg with
      | own o =>
        simp only [Mir.arguments] at h
        split at h
        · rename_i heq _; cases heq
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, h⟩ := ok_if h
          simpa [Arg.mut?] using ih h
        all_goals first | (cases h; done) | simp_all
      | borrow b =>
        simp only [Mir.arguments] at h
        split at h
        · simp_all
        · rename_i heq _; cases heq
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, _, h⟩ := ok_bind h
          cases b with
          | const => simpa [Arg.mut?] using ih h
          | read place =>
            obtain ⟨_, h⟩ := ok_if h
            obtain ⟨_, _, h⟩ := ok_bind h
            obtain ⟨⟨s₂, changed', read'⟩, h₁, h₂⟩ := ok_bind h
            have := ok_pure h₂; simp only [Prod.mk.injEq] at this
            obtain ⟨_, rfl, _⟩ := this
            simpa [Arg.mut?] using ih h₁
        all_goals first | (cases h; done) | simp_all
      | «mut» place =>
        simp only [Mir.arguments] at h
        split at h
        · simp_all
        · simp_all
        · rename_i heq _; cases heq
          obtain ⟨_, h⟩ := ok_if h
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨⟨s₂, changed', read'⟩, h₁, h₂⟩ := ok_bind h
          have := ok_pure h₂; simp only [Prod.mk.injEq] at this
          obtain ⟨_, rfl, _⟩ := this
          simp only [List.filterMap_cons, show Arg.mut? (.mut place) = some place from rfl]
          rw [ih h₁]
        · cases h

/-! ## The variables of others -/

/-- Two memories with the same heap, where the variables of the second start at `w` in the first. -/
structure Moved (w : Nat) (m m' : Mem) : Prop where
  loc : ∀ i, m'.loc (w + i) = m.loc i
  heap : m'.heap = m.heap

theorem Moved.at? {w : Nat} (h : Moved w m m') (l : Loc) : m'.at? (l.shift w) = m.at? l := by
  obtain ⟨base, path⟩ := l
  cases base <;> simp [Loc.shift, Mem.at?, Mem.content, h.loc, h.heap]

theorem Moved.follow {w : Nat} (h : Moved w m m') (alone : Bool) (p : List Step) (l : Loc) :
    m'.follow alone (l.shift w) p = (m.follow alone l p).map (·.shift w) := by
  induction p generalizing l with
  | nil => rfl
  | cons s p ih =>
    cases s with
    | field n =>
      simp only [Mem.follow]
      rw [← ih]
      obtain ⟨base, path⟩ := l
      cases base <;> rfl
    | inside =>
      simp only [Mem.follow, bind, Except.bind]
      rw [h.at?]
      cases m.at? l with
      | error e => rfl
      | ok v =>
        cases v with
        | ref a =>
          have : m'.count a = m.count a := by simp [Mem.count, h.heap]
          dsimp only
          rw [this]
          split
          · rfl
          · exact ih ⟨.obj a, []⟩
        | num | tag | code | lent | nil | cons => rfl
    | value | part | element => rfl

theorem Moved.holds {w : Nat} (h : Moved w m m') {i : Nat} {p : List Step} {v : V} : Holds m' (w + i) p v ↔ Holds m i p v := by
  have hf := h.follow false p ⟨.var i, []⟩
  simp only [Loc.shift] at hf
  constructor
  · rintro ⟨l, h₁, h₂⟩
    rw [hf] at h₁
    cases hl : m.follow false ⟨.var i, []⟩ p with
    | error e => rw [hl] at h₁; cases h₁
    | ok l' =>
      rw [hl] at h₁; cases h₁
      exact ⟨l', hl, by rw [← h.at?]; exact h₂⟩
  · rintro ⟨l, h₁, h₂⟩
    exact ⟨l.shift w, by rw [hf, h₁]; rfl, by rw [h.at?]; exact h₂⟩

theorem Moved.sole {w : Nat} (h : Moved w m m') {i : Nat} {p : List Step} : Sole m' (w + i) p ↔ Sole m i p := by
  have hc : ∀ a, m'.count a = m.count a := fun a => by simp [Mem.count, h.heap]
  constructor
  · rintro ⟨⟨a, h₁⟩, h₂⟩
    exact ⟨⟨a, h.holds.mp h₁⟩, fun q r b e hb => by rw [← hc]; exact h₂ q r b e (h.holds.mpr hb)⟩
  · rintro ⟨⟨a, h₁⟩, h₂⟩
    exact ⟨⟨a, h.holds.mpr h₁⟩, fun q r b e hb => by rw [hc]; exact h₂ q r b e (h.holds.mp hb)⟩

theorem sum_split (a b : Nat) (f : Nat → Nat) : sum (a + b) f = sum a f + sum b (fun i => f (a + i)) := by
  induction b with
  | zero => rfl
  | succ b ih => show sum (a + b) f + f (a + b) = _; rw [ih]; simp only [sum]; omega

theorem sum_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) : sum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih fun i hi => h i (by omega), h n (by omega)]

theorem sum_one {n i : Nat} {f : Nat → Nat} (hi : i < n) (h : ∀ j, j < n → j ≠ i → f j = 0) : sum n f = f i := by
  have h₁ := sum_update (f := f) (g := fun j => if j = i then 0 else f j) hi (fun j hj => by simp [hj])
  have h₂ : sum n (fun j => if j = i then 0 else f j) = 0 := sum_zero fun j hj => by
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, h j hj hji]
  rw [h₂] at h₁; simp at h₁; omega

theorem sum_list (l : List Nat) {n : Nat} (h : l.length ≤ n) : sum n (fun i => (l[i]?).getD 0) = l.sum := by
  induction l generalizing n with
  | nil => exact sum_zero fun i _ => by simp
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [show n + 1 = 1 + n by omega, sum_split]
      simp only [sum, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some, List.sum_cons]
      congr 1
      rw [← ih (n := n) (by simpa using h)]
      exact sum_congr fun i _ => by rw [Nat.add_comm 1 i]; simp

/-- What a function that is called can see of its callers: how everything is now, and what they know. -/
def Ctx.outside (c : Ctx) (s : State) (m : Mem) : Outer := ⟨c.width + c.outer.count, fun i => decide (c.isRoot i), m, Known c m s, c.hole⟩

/-- A function that was called. -/
abbrev Ctx.called (c : Ctx) (f : Context) (s : State) (m : Mem) : Ctx := ⟨f, c.outside s m, fun _ _ => False⟩

theorem isRoot_outside {f : Context} {w : Nat} (hw : w = f.width) (r : Nat) :
    (c.called f s m).isRoot (w + r) ↔ c.isRoot r := by
  subst hw
  constructor
  · intro h
    unfold Ctx.isRoot at h
    rw [if_neg (by show ¬ _; simp)] at h
    simpa [Ctx.outside] using h.2
  · intro h
    exact Ctx.isRoot_outer (c := c.called f s m) (Ctx.isRoot_lt h) (by simpa [Ctx.outside] using h)

theorem owners_moved {f : Context} (h : Moved f.width m m') (hs : m'.size = m.size) (hp : m'.pending = m.pending) (s : State) (m₁ : Mem) (a : Nat) :
    owners (c.called f s m₁) m' a = sum f.width (ownersIn (c.called f s m₁) m' a) + owners c m a := by
  unfold owners
  rw [show (c.called f s m₁).width + (c.called f s m₁).outer.count = f.width + (c.width + c.outer.count) from rfl, sum_split]
  have h₁ : (fun i => ownersIn (c.called f s m₁) m' a (f.width + i)) = ownersIn c m a := by
    funext i
    have := isRoot_outside (c := c) (s := s) (m := m₁) (f := f) rfl i
    unfold ownersIn
    rw [h.loc]
    by_cases hr : c.isRoot i
    · rw [if_pos hr, if_pos (this.mpr hr)]
    · rw [if_neg hr, if_neg fun h' => hr (this.mp h')]
  have h₂ : ownersAt m' a = ownersAt m a := by funext i; simp [ownersAt, h.heap]
  rw [h₁, h₂, hs, hp]; omega

/-! ## Calling a function -/

/-- What is known about every function that the proof is about. -/
structure Good (f : Context) : Prop where
  fits : f.function.fits = true
  /-- What is captured is only borrowed. -/
  pointers : ∀ id, id < f.width → (f.var id).kind = .pointer → id < f.function.signature.params.length
  captures : f.function.captures.Nodup ∧ ∀ id ∈ f.function.captures, f.function.signature.params.length ≤ id ∧ id < f.width ∧ (f.var id).kind = .borrowed
  empty : ∀ id, (f.type (f.var id).ty).size = 0 → f.counted (f.var id).ty = false

theorem given_iff {f : Context} (id : Nat) : f.isGiven id = true ↔ id < f.function.signature.params.length ∨ id ∈ f.function.captures := by
  simp [Context.isGiven]

theorem Good.params {f : Context} (h : Good f) : f.function.signature.params.length ≤ f.width ∧
    ∀ i, i < f.function.signature.params.length → f.function.signature.params[i]? = some (f.var i) := by
  have := h.fits
  simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq] at this
  have h₁ := this.1.1.1.1
  have h₂ : f.function.signature.params.length ≤ f.width := by
    have := congrArg List.length h₁
    simp only [List.length_take] at this
    show _ ≤ f.function.locals.length
    omega
  refine ⟨h₂, fun i hi => ?_⟩
  have hw : i < f.function.locals.length := Nat.lt_of_lt_of_le hi h₂
  rw [← h₁, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hw]
  simp [Context.var, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]

theorem enter_moved (f : Context) (m : Mem) (vs captured : List V) : Moved f.width m (m.enter f vs captured) :=
  ⟨fun i => by
    show (if f.width + i < f.width then _ else m.loc (f.width + i - f.width)) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left], rfl⟩

/-- All arguments are there, and everything for a `mut` parameter is lent. `out` has the places and where they are. -/
structure Passed (c : Ctx) (extra : Nat → Nat) (m : Mem) (s : State) (args : List Arg) (params : List Param) (read : List Place) (vs : List V)
    (homes : List (Option Home)) (out : List (Place × Home)) : Prop where
  inv : Inv (c.lending (out.map (·.2))) (fun a => extra a + (given a args vs).sum) m s
  there : ∀ d ∈ out, There c m s d.1 d.2
  same : out.map (·.2) = homes.filterMap id
  pairs : (out.map (·.1)).Pairwise fun a b => a.overlaps b = false
  /-- What is only read has nothing to do with what is lent. -/
  apart : ∀ place ∈ read, ∀ d ∈ out, d.1.overlaps place = false
  length : vs.length = args.length
  places : homes.length = args.length
  number : params.length = args.length
  kinds : ∀ (i : Nat) param, params[i]? = some param → ∃ v home, vs[i]? = some v ∧ homes[i]? = some home ∧
    (param.kind = .owned ∧ (∀ a, (given a args vs)[i]? = some (occ a v)) ∧ home = none ∧ (∃ o, args[i]? = some (.own o)) ∨
     param.kind = .borrowed ∧ (∀ a, (given a args vs)[i]? = some 0) ∧ LentAs m s read v ∧ home = none ∧ (∃ b, args[i]? = some (.borrow b)) ∨
     param.kind = .pointer ∧ (∀ a, (given a args vs)[i]? = some (occ a v)) ∧ (∃ h, home = some h) ∧ ∃ place, args[i]? = some (.mut place))
  lent : ∀ arg v, (arg, v) ∈ args.zip vs → (¬ ∃ b, arg = .borrow b) ∨ LentAs m s read v
  whole : ∀ v ∈ vs, v.whole = true

/-- What is lent belongs to somebody, and has nothing in it that others know to be alone, or that somebody can change. -/
theorem Inv.source {out : List (Place × Home)} (hI : Inv (c.lending (out.map (·.2))) extra m s) (hthere : ∀ d ∈ out, There c m s d.1 d.2)
    {place : Place} (hapart : ∀ d ∈ out, d.1.overlaps place = false) {x : Nat} (hroot : place.root = some x) (hux : Usable s x) {q₀ : List Step}
    (hfit : Fits anyIndex place.path q₀) {v : V} (hholds : Holds m x q₀ v) (hnot : ∀ q ∈ s.alone, place.contains q = false) :
    (∃ r p, c.isRoot r ∧ simple p ∧ Holds m r p v ∧ (∀ q, Known c m s r q → ¬ p <+: q) ∧
      ∀ q, (c.lending (out.map (·.2))).hole r q → ¬ p <+: q ∧ ¬ q <+: p) ∨ ∀ a, occ a v = 0 := by
  have hx : x < c.width := hI.bound x hux.1
  -- What is lent is something of this function, or was lent by others.
  have holes : ∀ {r q}, (c.lending (out.map (·.2))).hole r q → (∃ d ∈ out, d.2 = ⟨r, q⟩) ∨ c.width ≤ r ∧ c.outer.hole (r - c.width) q := by
    rintro r q (h | h)
    · obtain ⟨d, hd, he⟩ := List.mem_map.mp h; exact .inl ⟨d, hd, he⟩
    · exact .inr h
  have part : ∀ {p q q₁ : List Step}, ¬ p <+: q ∧ ¬ q <+: p → ¬ p ++ q₁ <+: q ∧ ¬ q <+: p ++ q₁ := by
    rintro p q q₁ ⟨n₁, n₂⟩
    refine ⟨fun h => n₁ ((List.prefix_append p q₁).trans h), fun h => ?_⟩
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append p q₁) with h' | h'
    · exact n₂ h'
    · exact n₁ h'
  rcases holder_or c x with hkx | hkx
  · refine .inl ⟨x, q₀, Ctx.isRoot_own hx hkx, hfit.simple, hholds, fun q hq hpre => ?_, fun q hh => ?_⟩
    · rcases hq with ⟨known, hin, hr, _, hfit', _⟩ | ⟨hq, _⟩
      · have := contains_of_prefix (p := place) (q := known) (by rw [hroot, hr]) hfit hfit' hpre
        rw [hnot _ hin] at this; cases this
      · omega
    · rcases holes hh with ⟨⟨other, home⟩, hin, he⟩ | ⟨hw, _⟩
      · dsimp only at he; subst he
        have ht := hthere _ hin
        exact (overlaps_free ht.root hroot (hapart _ hin) ht.fit hfit).symm
      · omega
  · obtain ⟨w, hw, hc⟩ := hI.borrowed x hux hkx
    cases hc with
    | bits h0 => exact .inr (holds_bits hw h0 hholds)
    | lent r p e₁ e₂ e₃ =>
      have hout : c.width ≤ r := e₂.outside
      refine .inl ⟨r, p ++ q₀, e₁, fun st hst => (List.mem_append.mp hst).elim (e₂.simple st) (hfit.simple st), e₃.trans hw hholds, fun q hq hpre => ?_, fun q hh => ?_⟩
      · rcases hq with ⟨_, _, _, hlt, _⟩ | ⟨_, hq⟩
        · omega
        · exact e₂.apart q hq ((List.prefix_append p q₀).trans hpre)
      · rcases holes hh with ⟨⟨other, home⟩, hin, he⟩ | ⟨_, hh⟩
        · dsimp only at he; subst he
          have : r < c.width := hI.bound _ (hthere _ hin).usable.1
          omega
        · exact part (e₂.clear q hh)
    | place r path p e₁ e₂ e₃ e₄ e₅ e₆ =>
      have hlt : r < c.width := e₂
      refine .inl ⟨r, p ++ q₀, Ctx.isRoot_own e₂ e₃, fun st hst => ?_, e₅.trans hw hholds, fun q hq hpre => ?_, fun q hh => ?_⟩
      · exact (List.mem_append.mp hst).elim (e₄.simple st) (hfit.simple st)
      · rcases hq with ⟨known, hin, hr, _, hfit', _⟩ | ⟨hq, _⟩
        · have := contains_of_prefix (p := ⟨some r, path⟩) (q := known) hr.symm e₄ hfit' ((List.prefix_append p q₀).trans hpre)
          rw [e₆ _ hin] at this; cases this
        · omega
      · rcases holes hh with ⟨⟨other, home⟩, hin, he⟩ | ⟨hw, _⟩
        · dsimp only at he; subst he
          have ht := hthere _ hin
          have hno := ht.shut.loans x _ e₁ hux
          simp only [Loan.conflicts, Bool.or_eq_false_iff] at hno
          exact part (overlaps_free rfl ht.root hno.1 e₄ ht.fit)
        · omega
    | left r p e₁ e₂ e₃ e₄ e₅ e₆ =>
      have hlt : r < c.width := e₁
      refine .inl ⟨r, p ++ q₀, Ctx.isRoot_own hlt (by have e₂ : (c.var r).kind = .pointer := e₂; rw [e₂]; nofun),
        fun st hst => (List.mem_append.mp hst).elim (e₅ st) (hfit.simple st), e₆.trans hw hholds, fun q hq hpre => ?_, fun q hh => ?_⟩
      · rcases hq with ⟨known, hin, hr, _⟩ | ⟨hq, _⟩
        · exact e₄ known hin hr
        · omega
      · rcases holes hh with ⟨⟨other, home⟩, hin, he⟩ | ⟨hw, _⟩
        · dsimp only at he; subst he
          exact absurd (hthere _ hin).usable.1 e₃
        · omega

/-- When a function starts, the checker is right about its variables. -/
theorem enter_sound {f : Context} (hf : Good f) {args : List Arg} {read : List Place} {vs captured : List V} {homes : List (Option Home)}
    {out : List (Place × Home)} (hp : Passed c extra m s args f.function.signature.params read vs homes out)
    (hread : ∀ p ∈ read, ∃ x, p.root = some x ∧ Usable s x) (hcaptured : captured.length = f.function.captures.length)
    (hlent : ∀ v ∈ captured, LentAs m s read v ∧ v.whole = true)
    (hbits : ∀ i v, i < f.width → (m.enter f vs captured).loc i = some v → f.counted (f.var i).ty = false → bitsOnly v = .ok ()) :
    Inv ((c.lending (out.map (·.2))).called f s m) extra (m.enter f vs captured) (start f) := by
  have hmoved := enter_moved f m vs captured
  have hlen : vs.length = f.function.signature.params.length := by rw [hp.length, hp.number]
  obtain ⟨hwidth, hparams⟩ := hf.params
  have live : ∀ id, id ∈ (start f).live ↔
      id < f.width ∧ ((id < vs.length ∨ id ∈ f.function.captures) ∨ ((f.type (f.var id).ty).size = 0 ∧ (f.var id).kind = .owned)) := by
    intro id
    have := given_iff (f := f) id
    rw [← hlen] at this
    simp [start, this]
  have loc : ∀ id, id < f.width → (m.enter f vs captured).loc id =
      if id < vs.length then vs[id]? else if id ∈ f.function.captures then captured[f.function.captures.idxOf id]?
      else if (f.type (f.var id).ty).size = 0 then some .nil else none := by
    intro id hid; exact if_pos hid
  -- The value of a variable, and what kind of argument it was.
  have arg : ∀ id, (id < vs.length ∨ id ∈ f.function.captures) → ∃ v, (m.enter f vs captured).loc id = some v ∧ v.whole = true ∧
      ((f.var id).kind ≠ .borrowed ∧ (∀ a, (given a args vs)[id]? = some (occ a v)) ∨
       (f.var id).kind = .borrowed ∧ (∀ a, ((given a args vs)[id]?).getD 0 = 0) ∧ LentAs m s read v) := by
    intro id hid
    by_cases hv : id < vs.length
    · obtain ⟨v, _, h₁, _, h₂⟩ := hp.kinds id _ (hparams id (by omega))
      refine ⟨v, by rw [loc id (by omega), if_pos hv, h₁], hp.whole v (List.mem_of_getElem? h₁), ?_⟩
      rcases h₂ with ⟨h₂, h₃, _⟩ | ⟨h₂, h₃, h₄, _⟩ | ⟨h₂, h₃, _⟩
      · exact .inl ⟨by rw [h₂]; nofun, h₃⟩
      · exact .inr ⟨h₂, fun a => by rw [h₃]; rfl, h₄⟩
      · exact .inl ⟨by rw [h₂]; nofun, h₃⟩
    · have hc := hid.resolve_left hv
      obtain ⟨h₁, h₂, h₃⟩ := hf.captures.2 id hc
      have hlt : f.function.captures.idxOf id < captured.length := by rw [hcaptured]; exact List.idxOf_lt_length_of_mem hc
      obtain ⟨h₄, h₅⟩ := hlent _ (List.getElem_mem hlt)
      refine ⟨captured[f.function.captures.idxOf id], by rw [loc id h₂, if_neg hv, if_pos hc, List.getElem?_eq_getElem hlt], h₅, .inr ⟨h₃, fun a => ?_, h₄⟩⟩
      rw [List.getElem?_eq_none (by simp [given]; omega)]; rfl
  have own : ∀ {id}, id < f.width → (((c.lending (out.map (·.2))).called f s m).isRoot id ↔ (f.var id).kind ≠ .borrowed) := by
    intro id hid; unfold Ctx.isRoot; rw [if_pos hid]
  have hI := hp.inv
  have value : ∀ id, id < f.width → ∀ v, (m.enter f vs captured).loc id = some v → v.whole = true := by
    intro id hid v hv
    by_cases hg : id < vs.length ∨ id ∈ f.function.captures
    · obtain ⟨w, h₁, h₂, _⟩ := arg id hg; rw [hv] at h₁; cases h₁; exact h₂
    · rw [loc id hid, if_neg fun h => hg (.inl h), if_neg fun h => hg (.inr h)] at hv
      split at hv <;> cases hv; rfl
  refine ⟨⟨⟨hI.counts.fresh, fun a => ?_⟩, fun id hl => ((live id).mp hl).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hf => by simp [start] at hf⟩, ?_⟩
  · show m.count a = _
    rw [hI.counts.count, owners_moved (c := c.lending (out.map (·.2))) hmoved rfl rfl]
    have : sum f.width (ownersIn ((c.lending (out.map (·.2))).called f s m) (m.enter f vs captured) a) = (given a args vs).sum := by
      rw [← sum_list (given a args vs) (n := f.width) (by simp [given]; omega)]
      refine sum_congr fun i hi => ?_
      unfold ownersIn
      by_cases hv : i < vs.length ∨ i ∈ f.function.captures
      · obtain ⟨v, hv', _, h⟩ := arg i hv
        rw [hv']
        rcases h with ⟨hk, h⟩ | ⟨hk, h, _⟩
        · rw [if_pos ((own hi).mpr hk), h]; rfl
        · have hr : ¬ ((c.lending (out.map (·.2))).called f s m).isRoot i := fun h' => (own hi).mp h' hk
          rw [if_neg hr, h]
      · have hv₁ : ¬ i < vs.length := fun h => hv (.inl h)
        rw [loc i hi, if_neg hv₁, if_neg fun h => hv (.inr h), List.getElem?_eq_none (by simp [given]; omega)]
        by_cases hr : ((c.lending (out.map (·.2))).called f s m).isRoot i
        · rw [if_pos hr]; split <;> rfl
        · rw [if_neg hr]; rfl
    omega
  · intro id hl _
    obtain ⟨h₁, h₂⟩ := (live id).mp hl
    by_cases hv : id < vs.length ∨ id ∈ f.function.captures
    · obtain ⟨v, hv', _⟩ := arg id hv; exact ⟨v, hv'⟩
    · exact ⟨.nil, by rw [loc id h₁, if_neg fun h => hv (.inl h), if_neg fun h => hv (.inr h), if_pos (h₂.resolve_left hv).1]⟩
  · intro id hid hk
    obtain ⟨v, hv, _⟩ := arg id (.inl (by rw [hlen]; exact hf.pointers id hid hk)); exact ⟨v, hv⟩
  · intro id hid ho hl
    have hid : id < f.width := hid
    have hc : f.counted (f.var id).ty = true := by simp only [Context.isOwner, Bool.and_eq_true] at ho; exact ho.2
    have hv : ¬ (id < vs.length ∨ id ∈ f.function.captures) := fun h => hl ((live id).mpr ⟨hid, .inl h⟩)
    rw [loc id hid, if_neg fun h => hv (.inl h), if_neg fun h => hv (.inr h), if_neg fun h => by rw [hf.empty id h] at hc; cases hc]
  · intro id v hid hc hv a
    exact bitsOnly_ok (hbits id v hid hv hc) a
  · intro id hu hk
    obtain ⟨h₁, h₂⟩ := (live id).mp hu.1
    have hl : id < vs.length ∨ id ∈ f.function.captures := h₂.resolve_right fun h => by have := h.2; rw [show (f.var id).kind = .borrowed from hk] at this; cases this
    obtain ⟨v, hv, _, h⟩ := arg id hl
    refine ⟨v, hv, ?_⟩
    rcases h with ⟨hk', _⟩ | ⟨_, _, h⟩
    · exact absurd hk hk'
    · rcases h with h0 | ⟨place, hpl, x, q₀, hroot, hfit, hholds, hnot⟩
      · exact .bits h0
      · -- It comes from a place of the caller, or from where that has it from.
        obtain ⟨x', hx', hux⟩ := hread place hpl
        rw [hroot] at hx'; cases hx'
        obtain ⟨r, p, e₁, e₂, e₃, e₄, e₅⟩ | h0 := hI.source hp.there (hp.apart place hpl) hroot hux hfit (hholds hux) hnot
        · refine .lent (f.width + r) p ((isRoot_outside rfl r).mpr e₁) ⟨by show f.width ≤ _; omega, e₂, fun q hq' => ?_, fun q hq' => ?_⟩ (hmoved.holds.mpr e₃)
          · have hq' : Known c m s (f.width + r - f.width) q := hq'
            rw [Nat.add_sub_cancel_left] at hq'
            exact e₄ q hq'
          · have hq' : (c.lending (out.map (·.2))).hole (f.width + r - f.width) q := hq'
            rw [Nat.add_sub_cancel_left] at hq'
            exact e₅ q hq'
        · exact .bits h0
  · refine ⟨fun i => hmoved.loc i, fun r p v _ hh => hmoved.holds.mpr hh, fun r p hq => ?_, fun r p hh => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hI.known hq
      exact ⟨(isRoot_outside rfl r).mpr h₁, h₂, hmoved.sole.mpr h₃⟩
    · rcases hh with hh | ⟨hw, hh⟩
      · obtain ⟨⟨place, home⟩, hin, he⟩ := List.mem_map.mp hh
        dsimp only at he; subst he
        have ht := hp.there _ hin
        obtain ⟨l, hl, _⟩ := ht.hole
        exact ⟨(isRoot_outside rfl r).mpr (Ctx.isRoot_own (hI.bound _ ht.usable.1) ht.holder), ht.fit.simple, ⟨l, hl⟩, ht.before⟩
      · obtain ⟨h₁, h₂, ⟨l, h₃⟩, h₄⟩ := hI.around.hole _ _ hh
        have h₅ := hI.around.hole_there hh h₃
        have hw : c.width ≤ r := hw
        rw [show (c.lending (out.map (·.2))).width = c.width from rfl, Nat.add_sub_cancel' hw] at h₁ h₅
        exact ⟨(isRoot_outside rfl r).mpr h₁, h₂, ⟨_, h₅⟩, fun q r' e => .inr ⟨hw, h₄ q r' e⟩⟩
  · intro p hp; simp [start] at hp
  · intro l hl
    -- Everything that this function got is whole.
    have hback : ∃ l₀, l = l₀.shift f.width ∧ m.at? l₀ = .ok .lent := by
      obtain ⟨base, k⟩ := l
      cases base with
      | obj b => exact ⟨⟨.obj b, k⟩, rfl, by rw [← hmoved.at?]; exact hl⟩
      | var j =>
        by_cases hj : j < f.width
        · obtain ⟨w, hw, hg⟩ := at_ok hl
          have := get_whole (value j hj w hw) hg
          simp [whole] at this
        · refine ⟨⟨.var (j - f.width), k⟩, by simp only [Loc.shift]; rw [Nat.add_sub_cancel' (by omega)], ?_⟩
          rw [← hmoved.at?]
          simp only [Loc.shift]; rw [Nat.add_sub_cancel' (by omega)]; exact hl
    obtain ⟨l₀, rfl, hl₀⟩ := hback
    obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := hI.holes l₀ hl₀
    refine ⟨f.width + r, p, .inr ⟨by show f.width ≤ _; omega, by show (c.lending _).hole (f.width + r - f.width) p; rw [Nat.add_sub_cancel_left]; exact hh⟩,
      (isRoot_outside rfl r).mpr h₁, h₂, ?_⟩
    have := hmoved.follow true p ⟨.var r, []⟩
    rw [h₃] at this; exact this

theorem leave_moved (f : Context) (m : Mem) : Moved f.width (m.leave f) m := ⟨fun _ => rfl, rfl⟩

/-- When a function returns, its other variables have nothing that is counted. -/
theorem Inv.rest (h : Inv c extra m s) {r : Nat} (hrest : ∀ id ∈ s.live, id = r ∨ c.isOwner id = false) {j : Nat} (hj : j < c.width) (hne : j ≠ r)
    (hnp : (c.var j).kind ≠ .pointer) (a : Nat) : ownersIn c m a j = 0 := by
  unfold ownersIn
  split
  · rename_i hr
    unfold Ctx.isRoot at hr
    rw [if_pos hj] at hr
    cases hl : m.loc j with
    | none => rfl
    | some w =>
      cases hc : c.counted (c.var j).ty with
      | false => simp [h.bits j w hj hc hl a]
      | true =>
        have hko : (c.var j).kind = .owned := by cases hk : (c.var j).kind <;> simp_all
        have ho : c.isOwner j = true := by simp [Context.isOwner, hko, hc]
        by_cases hlive : j ∈ s.live
        · rcases hrest j hlive with h' | h'
          · exact absurd h' hne
          · rw [ho] at h'; cases h'
        · have := h.dead j hj ho hlive
          rw [hl] at this; cases this
  · rfl

theorem sum_add {n : Nat} {f g h : Nat → Nat} (hf : ∀ i, i < n → f i = g i + h i) : sum n f = sum n g + sum n h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [ih fun i hi => hf i (by omega), hf n (by omega)]; omega

/-- Which arguments of a function are lent to be changed. -/
def Homes (f : Context) (homes : List (Option Home)) : Prop :=
  homes.length = f.function.signature.params.length ∧ ∀ i, i < homes.length → ((∃ h, homes[i]? = some (some h)) ↔ (f.var i).kind = .pointer)

theorem Passed.homes_ {f : Context} (hf : Good f) {args : List Arg} {read : List Place} {vs : List V} {homes : List (Option Home)}
    {out : List (Place × Home)} (hp : Passed c extra m s args f.function.signature.params read vs homes out) : Homes f homes := by
  refine ⟨by rw [hp.places, hp.number], fun i hi => ?_⟩
  have hi' : i < f.function.signature.params.length := by rw [hp.number, ← hp.places]; exact hi
  obtain ⟨v, home, _, h₁, h₂⟩ := hp.kinds i _ (hf.params.2 i hi')
  rw [h₁]
  rcases h₂ with ⟨h₂, _, rfl, _⟩ | ⟨h₂, _, _, rfl, _⟩ | ⟨h₂, _, ⟨h, rfl⟩, _⟩ <;> simp [h₂]

/-- When a function returns, everything that its caller knows is still true. The result has an owner, and what was lent is there, to be given back. -/
theorem leave_sound {f : Context} (hf : Good f) {given' : Nat → Nat} {m₁ : Mem} {s₁ : State} {homes : List (Option Home)}
    {out : List (Place × Home)} (hhomes : Homes f homes) (hI : Inv (c.lending (out.map (·.2))) given' m₁ s₁) (hthere : ∀ d ∈ out, There c m₁ s₁ d.1 d.2)
    (h : Inv ((c.lending (out.map (·.2))).called f s₁ m₁) extra m s) {v : V} (hv : m.loc f.function.result = some v)
    (hrest : ∀ id ∈ s.live, id = f.function.result ∨ f.isOwner id = false) (hmut : f.function.signature.givesMut = false) :
    Inv (c.lending (out.map (·.2))) (fun a => extra a + occ a v + (backOwners a homes ((List.range homes.length).map m.loc)).sum) (m.leave f) s₁ ∧
      (∀ d ∈ out, There c (m.leave f) s₁ d.1 d.2) ∧
      ∀ (i : Nat) home, homes[i]? = some (some home) → ∃ w, ((List.range homes.length).map m.loc)[i]? = some (some w) ∧ w.whole = true := by
  have hmoved := leave_moved f m
  have hfits := hf.fits
  simp only [Function.fits, hmut, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hfits
  have hresult : f.function.result < f.width := hfits.1.1.1.2
  have hk : (f.var f.function.result).kind = .owned := hfits.2
  have loc : ∀ i, (m.leave f).loc i = m₁.loc i := fun i => h.around.loc i
  have holds : ∀ {r p w}, c.isRoot r → Holds m₁ r p w → Holds (m.leave f) r p w :=
    fun hr hh => hmoved.holds.mp (h.around.holds _ _ _ ((isRoot_outside rfl _).mpr hr) hh)
  have known : ∀ {i p}, Known c m₁ s₁ i p → Sole (m.leave f) i p := fun hq => hmoved.sole.mp (h.around.alone _ _ hq).2.2
  -- What is lent is still missing at the same places.
  have missing : ∀ {r p l}, (c.lending (out.map (·.2))).hole r p → m₁.follow true ⟨.var r, []⟩ p = .ok l → (m.leave f).follow true ⟨.var r, []⟩ p = .ok l := by
    intro r p l hh hl
    have h₁ := h.around.hole_there (r := r) (p := p) hh hl
    have h₂ := hmoved.follow true p ⟨.var r, []⟩
    have h₁ : m.follow true ⟨.var (f.width + r), []⟩ p = .ok (l.shift f.width) := h₁
    rw [show (⟨.var r, []⟩ : Loc).shift f.width = ⟨.var (f.width + r), []⟩ from rfl, h₁] at h₂
    cases hx : (m.leave f).follow true ⟨.var r, []⟩ p with
    | error e => rw [hx] at h₂; cases h₂
    | ok l' =>
      rw [hx] at h₂
      have h₂ : l.shift f.width = l'.shift f.width := by simpa [Except.map] using h₂
      congr 1
      obtain ⟨b, k⟩ := l; obtain ⟨b', k'⟩ := l'
      cases b <;> cases b' <;> simp_all [Loc.shift]
  have back : ∀ i, i < homes.length → ((List.range homes.length).map m.loc)[i]? = some (m.loc i) := by intro i hi; simp [hi]
  have hwidth : homes.length ≤ f.width := by rw [hhomes.1]; exact hf.params.1
  have hsimple : Simple ((c.lending (out.map (·.2))).called f s₁ m₁) := ⟨fun _ _ h => h⟩
  have haround : Around (c.lending (out.map (·.2))) (m.leave f) := by
    refine ⟨fun i => by rw [loc]; exact hI.around.loc i, fun r p w hr hh => holds hr (hI.around.holds r p w hr hh), fun r p hq => ?_, hI.around.hole⟩
    obtain ⟨h₁, h₂, _⟩ := hI.around.alone r p hq
    have hq : c.outer.alone r p := hq
    exact ⟨h₁, h₂, known (.inr ⟨by show c.width ≤ c.width + r; omega, by show c.outer.alone (c.width + r - c.width) p; rwa [Nat.add_sub_cancel_left]⟩)⟩
  refine ⟨⟨⟨⟨h.counts.fresh, fun a => ?_⟩, hI.bound, fun id hl hk => by rw [loc]; exact hI.owned id hl hk,
    fun id hl hk => by rw [loc]; exact hI.pointers id hl hk,
    fun id hb ho hl => by rw [loc]; exact hI.dead id hb ho hl, fun id v hl hc hv => hI.bits id v hl hc (by rw [← loc]; exact hv), ?_, haround, ?_,
    hI.casesKeep (fun _ h => h) (fun _ h => h) (fun _ _ j _ => loc j) (fun i _ _ => loc i) fun _ _ _ _ _ _ hfrom => holds hfrom.root⟩, fun l hl => ?_⟩,
    fun d hin => ?_, fun i home hi => ?_⟩
  · have h₁ := h.counts.count a
    rw [owners_moved (c := c.lending (out.map (·.2))) hmoved rfl rfl] at h₁
    have h₂ : sum f.width (ownersIn ((c.lending (out.map (·.2))).called f s₁ m₁) m a) =
        occ a v + (backOwners a homes ((List.range homes.length).map m.loc)).sum := by
      rw [← sum_list (backOwners a homes ((List.range homes.length).map m.loc)) (n := f.width) (by simp [backOwners]; omega)]
      rw [show occ a v = sum f.width (fun i => if i = f.function.result then occ a v else 0) by rw [sum_one hresult fun j _ hne => by simp [hne]]; simp]
      refine sum_add fun i hi => ?_
      -- The result, something that comes back, or nothing.
      have hzero : (∀ h, homes[i]? ≠ some (some h)) → ((backOwners a homes ((List.range homes.length).map m.loc))[i]?).getD 0 = 0 := by
        intro hn
        by_cases hlt : i < homes.length
        · simp only [backOwners, List.getElem?_zipWith, back i hlt]
          cases hx : homes[i]? with
          | none => rfl
          | some x => cases x with
            | none => rfl
            | some h => exact absurd hx (hn h)
        · rw [List.getElem?_eq_none (by simp [backOwners]; omega)]; rfl
      by_cases hr : i = f.function.result
      · subst hr
        rw [hzero fun h' hx => ?_]
        · unfold ownersIn
          rw [if_pos (Ctx.isRoot_own (c := (c.lending (out.map (·.2))).called f s₁ m₁) hresult (by show (f.var _).kind ≠ _; rw [hk]; nofun)), hv]; simp
        · have hlt := (List.getElem?_eq_some_iff.mp hx).1
          have := (hhomes.2 _ hlt).mp ⟨h', hx⟩
          rw [hk] at this; cases this
      · simp only [if_neg hr, Nat.zero_add]
        by_cases hp : (f.var i).kind = .pointer
        · have hlt : i < homes.length := by rw [hhomes.1]; exact hf.pointers i hi hp
          obtain ⟨home, hx⟩ := (hhomes.2 i hlt).mpr hp
          obtain ⟨w, hw⟩ := h.pointers i hi hp
          unfold ownersIn
          rw [if_pos (Ctx.isRoot_own (c := (c.lending (out.map (·.2))).called f s₁ m₁) hi (by show (f.var i).kind ≠ _; rw [hp]; nofun)), hw]
          simp only [backOwners, List.getElem?_zipWith, back i hlt, hx, hw]; rfl
        · rw [hzero fun h' hx => hp ((hhomes.2 i (List.getElem?_eq_some_iff.mp hx).1).mp ⟨h', hx⟩)]
          exact h.rest hrest hi hr hp a
    have : (m.leave f).count a = m.count a := rfl
    omega
  · intro id hu hk
    obtain ⟨w, hw, hc⟩ := hI.borrowed id hu hk
    refine ⟨w, by rw [loc]; exact hw, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (holds h₁ h₃)
    | place r path p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r path p h₁ h₂ h₃ h₄ (holds (Ctx.isRoot_own h₂ h₃) h₅) h₆
    | left r p h₁ h₂ h₃ h₄ h₅ h₆ =>
      exact .left r p h₁ h₂ h₃ h₄ h₅ (holds (Ctx.isRoot_own h₁ (by have h₂ : (c.var r).kind = .pointer := h₂; rw [h₂]; nofun)) h₆)
  · intro q hq
    obtain ⟨i, p, hi, h₁, h₂, h₃, h₄⟩ := hI.alone q hq
    exact ⟨i, p, hi, h₁, h₂, h₃.still fun j _ _ => loc j, known (.inl ⟨q, hq, hi, h₁, h₃, h₄⟩)⟩
  · have hl' : m.at? (l.shift f.width) = .ok .lent := by rw [hmoved.at?]; exact hl
    obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := h.holes _ hl'
    rcases hh with hh | ⟨hw, hh⟩
    · exact hh.elim
    · have hh : (c.lending (out.map (·.2))).hole (r - f.width) p := hh
      have hw : f.width ≤ r := hw
      obtain ⟨r', rfl⟩ : ∃ r', r = f.width + r' := ⟨r - f.width, by omega⟩
      rw [Nat.add_sub_cancel_left] at hh
      refine ⟨r', p, hh, (isRoot_outside rfl r').mp h₁, h₂, ?_⟩
      have h₄ := hmoved.follow true p ⟨.var r', []⟩
      rw [show (⟨.var r', []⟩ : Loc).shift f.width = ⟨.var (f.width + r'), []⟩ from rfl, h₃] at h₄
      cases hx : (m.leave f).follow true ⟨.var r', []⟩ p with
      | error e => rw [hx] at h₄; cases h₄
      | ok l' =>
        rw [hx] at h₄
        have h₄ : l.shift f.width = l'.shift f.width := by simpa [Except.map] using h₄
        congr 1
        obtain ⟨b, k⟩ := l; obtain ⟨b', k'⟩ := l'
        cases b <;> cases b' <;> simp_all [Loc.shift]
  · have ht := hthere d hin
    have hroot := Ctx.isRoot_own (c := c) (hI.bound _ ht.usable.1) ht.holder
    obtain ⟨l, hl, hat⟩ := ht.hole
    have hl' := missing (.inl (List.mem_map.mpr ⟨d, hin, rfl⟩)) hl
    refine ⟨ht.root, ht.fit, ht.usable, ht.holder, ht.shut, ⟨l, hl', ?_⟩, fun q r e => ?_⟩
    · obtain ⟨l', h₁, h₂⟩ := holds hroot ⟨l, follow_weaken hl, hat⟩
      rw [follow_weaken hl'] at h₁; cases h₁; exact h₂
    · exact known_keep (ht.before q r e) (fun fact _ hf => hf.still fun j _ _ => loc j) fun _ => known (ht.before q r e)
  · have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have hp := (hhomes.2 i hlt).mp ⟨home, hi⟩
    obtain ⟨w, hw⟩ := h.pointers i (Nat.lt_of_lt_of_le hlt hwidth) hp
    exact ⟨w, by rw [back i hlt, hw], own_whole h hsimple (Nat.lt_of_lt_of_le hlt hwidth) (by show (f.var i).kind ≠ _; rw [hp]; nofun) hw⟩

/-! ## Functions as values -/

/-- It does not matter which signature says how the arguments are passed. -/
theorem Passed.other {args : List Arg} {params : List Param} {read read' : List Place} {vs : List V} {homes : List (Option Home)} {out : List (Place × Home)}
    (h : Passed c extra m s args params read vs homes out) {signature : Signature} (hfits : signature.fits args = true) (hr : ∀ p ∈ read, p ∈ read')
    (hapart : ∀ place ∈ read', ∀ d ∈ out, d.1.overlaps place = false) : Passed c extra m s args signature.params read' vs homes out := by
  simp only [Signature.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfits
  have lentIn : ∀ {w}, LentAs m s read w → LentAs m s read' w := fun h => h.more (fun _ _ _ _ h => h) (.refl _) hr
  refine ⟨h.inv, h.there, h.same, h.pairs, hapart, h.length, h.places, hfits.1.2, fun i param hi => ?_, fun arg v hv => (h.lent arg v hv).imp (fun h => h) lentIn, h.whole⟩
  have hlt : i < params.length := by
    have : i < signature.params.length := (List.getElem?_eq_some_iff.mp hi).1
    rw [h.number, ← hfits.1.2]; exact this
  obtain ⟨v, home, h₁, h₀, h₂⟩ := h.kinds i params[i] (by simp [hlt])
  have fits : ∀ arg, args[i]? = some arg → (param, arg) ∈ signature.params.zip args := by
    intro arg ha
    rw [List.mem_iff_getElem?]
    exact ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨hi, ha⟩⟩
  refine ⟨v, home, h₁, h₀, ?_⟩
  rcases h₂ with ⟨_, h₃, h₄, o, h₅⟩ | ⟨_, h₃, h₄, h₅, b, h₆⟩ | ⟨_, h₃, h₄, place, h₅⟩
  · exact .inl ⟨by simpa using hfits.2 _ (fits _ h₅), h₃, h₄, o, h₅⟩
  · exact .inr (.inl ⟨by simpa using hfits.2 _ (fits _ h₆), h₃, lentIn h₄, h₅, b, h₆⟩)
  · exact .inr (.inr ⟨by simpa using hfits.2 _ (fits _ h₅), h₃, h₄, place, h₅⟩)

theorem field_of_toList {v w : V} {k : Nat} (h : v.toList[k]? = some w) : v.field k = some w := by
  induction v generalizing k with
  | num | tag | code | lent | ref | nil => simp [toList] at h
  | cons x t _ ih =>
    cases k with
    | zero => simpa [toList, field] using h
    | succ k => simp only [toList, List.getElem?_cons_succ] at h; exact ih h

/-- What a function value has captured is lent whenever the value is. -/
theorem code_sound {out : List (Place × Home)} (hI : Inv (c.lending (out.map (·.2))) extra m s) (hthere : ∀ d ∈ out, There c m s d.1 d.2)
    {place : Place} (hapart : ∀ d ∈ out, d.1.overlaps place = false) {x : Nat} (hroot : place.root = some x) {p : List Step} (hfit : Fits anyIndex place.path p)
    (hu : Usable s x) {v : V} (hv : Holds m x p v) (hthere' : ∀ a, 0 < occ a v → ∃ o, m.heap a = some o) (hwhole : v.whole = true)
    (hnot : ∀ q ∈ s.alone, place.contains q = false) :
    (∀ e, m.code v = .error e → e ≠ .memory) ∧ ∀ symbol captured, m.code v = .ok (symbol, captured) →
      ∃ read : List Place, (∀ q ∈ read, q.root = some x ∧ ∀ d ∈ out, d.1.overlaps q = false) ∧ ∀ w ∈ captured, LentAs m s read w ∧ w.whole = true := by
  cases v with
  | num | tag | nil | cons => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
  | lent => simp [whole] at hwhole
  | code symbol => exact ⟨fun e h => (by cases h), fun _ _ h => by cases h; exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h⟩⟩
  | ref a =>
    obtain ⟨o, ho⟩ := hthere' a (by simp [occ])
    obtain ⟨count, val⟩ := o
    simp only [Mem.code, ho]
    cases val with
    | num | tag | code | lent | ref | nil => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
    | cons first captured₀ =>
      cases first with
      | num | tag | lent | ref | nil | cons => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
      | code symbol =>
        refine ⟨fun e h => (by cases h), fun _ captured h => ?_⟩
        cases h
        refine ⟨(List.range captured₀.toList.length).map fun k => ⟨some x, place.path ++ [.inside, .field (k + 1)]⟩, fun q hq => ?_, fun w hw => ?_⟩
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
          refine ⟨rfl, fun d hd => ?_⟩
          have := hapart d hd
          simp only [Place.overlaps, hroot, Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq, Classical.not_not, bare_append] at this ⊢
          rcases this with h | h
          · exact .inl h
          · exact .inr (relation_symm (relation_more _ (relation_symm h)))
        · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
          have hlt : k < captured₀.toList.length := (List.getElem?_eq_some_iff.mp hk).1
          have hfield : m.at? ⟨.obj a, [k + 1]⟩ = .ok w :=
            at_of (w := .cons (.code symbol) captured₀) (by simp [Mem.content, ho]) (by simp [V.get, field, field_of_toList hk])
          refine ⟨.inr ⟨⟨some x, place.path ++ [.inside, .field (k + 1)]⟩, List.mem_map.mpr ⟨k, by simpa using hlt, rfl⟩, x, p ++ [.inside, .field (k + 1)], rfl,
            hfit.append (.inside (.field .nil)), fun _ => ?_, fun q hq => ?_⟩, ?_⟩
          · obtain ⟨l, h₁, h₂⟩ := hv
            refine ⟨⟨.obj a, [k + 1]⟩, ?_, hfield⟩
            rw [follow_append, h₁]
            simp [Except.bind, Mem.follow, bind, h₂, pure, Except.pure]
          · cases hcon : Place.contains ⟨some x, place.path ++ [.inside, .field (k + 1)]⟩ q with
            | false => rfl
            | true =>
              have := contains_start hcon
              rw [show (⟨some x, place.path⟩ : Place) = place by rw [← hroot], hnot q hq] at this; cases this
          · -- Nothing in there is lent, or somebody else could change it.
            cases hw : w.whole with
            | true => rfl
            | false =>
              exfalso
              obtain ⟨ks, hg⟩ := whole_spec hw
              obtain ⟨y, hy, hgy⟩ := at_ok hfield
              have hlent : m.at? ⟨.obj a, [k + 1] ++ ks⟩ = .ok .lent := at_of hy (by rw [get_append, show y.get [k + 1] = some w from hgy]; exact hg)
              rcases hI.source hthere hapart hroot hu hfit hv hnot with ⟨r, p₁, e₁, _, ⟨l, h₁, h₂⟩, _, e₅⟩ | h0
              · have hinto : m.follow false ⟨.var r, []⟩ (p₁ ++ [.inside]) = .ok ⟨.obj a, []⟩ := by
                  rw [follow_append, h₁]; simp [Except.bind, Mem.follow, bind, h₂, pure, Except.pure]
                obtain ⟨p₂, hhole, _, h₃⟩ := holes_apart hI e₁ hinto hlent rfl
                exact (e₅ p₂ hhole).1 ((List.prefix_append p₁ _).trans (h₃ List.nil_prefix))
              · have := h0 a; simp [occ] at this

/-- Everything before a call: the arguments, and then what is lent. -/
theorem pass_sound (h : Inv c extra m s) (hs : Simple c) {args : List Arg} (hp : args.all (·.isSimple) = true) (n : Nat → Int)
    {params : List Param} {changed read more : List Place} (hc : Mir.arguments c s args params = .ok (s', changed, read))
    (hapart : Mir.apart c s' changed (more ++ read) = .ok ()) :
    (∀ e, m.pass c n args = .error e → e ≠ .memory) ∧ ∀ m' vs homes, m.pass c n args = .ok (m', vs, homes) →
      ∃ out, Passed c extra m' s' args params read vs homes out ∧ m'.pending = m.pending ∧ Less s s' ∧ (∀ place ∈ more, ∀ d ∈ out, d.1.overlaps place = false) ∧
        ∀ other x q w, other ∈ more → other.root = some x → Fits anyIndex other.path q → Usable s' x → Holds m x q w → Holds m' x q w := by
  obtain ⟨hread, hpairs, hboth, hwrite⟩ := apart_ok hapart
  have hchanged := arguments_changed hc
  obtain ⟨he, hok⟩ := args_sound h hs hp n hc
  simp only [Mem.pass, bind, Except.bind]
  cases ha : m.args c n args with
  | error e => exact ⟨fun e' h' => (by cases h'; exact he e ha), fun _ _ _ h' => by cases h'⟩
  | ok r =>
    obtain ⟨m₁, vs₁⟩ := r
    have hargs := hok m₁ vs₁ ha
    dsimp only
    have hin : ∀ place, Arg.mut place ∈ args → place ∈ changed := fun place hp => by rw [hchanged]; exact List.mem_filterMap.mpr ⟨_, hp, rfl⟩
    obtain ⟨he', hok'⟩ := lend_sound (c := c) (done := []) hargs.length
      (by have := hargs.inv; exact ⟨this.toInv₀.owning _, fun l hl => by
            obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := this.holes l hl
            exact ⟨r, p, hh.imp (fun h => absurd h (hs.none r p)) fun h => h, h₁, h₂, h₃⟩⟩)
      (fun _ h => by simp at h)
      (fun place hp => ⟨hwrite place (hin place hp) (hargs.shut place hp).2, (hargs.shut place hp).1, (hargs.shut place hp).2, fun _ h => by simp at h⟩)
      (by rw [← hchanged]; exact hpairs)
    refine ⟨he', fun m' vs' homes hl => ?_⟩
    obtain ⟨out, o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈, o₉⟩ := hok' m' vs' homes hl
    simp only [List.append_nil] at o₃ o₄
    have places : ∀ d ∈ out, d.1 ∈ changed := fun d hd => by rw [hchanged, ← o₁]; exact List.mem_map.mpr ⟨d, hd, rfl⟩
    have lentMore : ∀ {v}, LentAs m₁ s' read v → LentAs m' s' read v := by
      rintro v (h0 | ⟨place, hpl, x, p, hroot, hfit, hh, hnot⟩)
      · exact .inl h0
      · exact .inr ⟨place, hpl, x, p, hroot, hfit, fun hu => o₉ place x p v hroot hfit hu (fun a ha => hboth a (hin a ha) place (by simp [hpl])) (hh hu), hnot⟩
    -- What is lent has an owner now.
    have owners_ : ∀ a (i : Nat) arg v v', args[i]? = some arg → vs₁[i]? = some v → vs'[i]? = some v' →
        (given a args vs')[i]? = some (match arg with | .borrow _ => 0 | _ => occ a v') := by
      intro a i arg v v' h₁ _ h₃
      simp only [given, List.getElem?_zipWith, h₁, h₃]
      cases arg <;> rfl
    have hsum : ∀ a, (given a args vs').sum = (given a args vs₁).sum + (lentOwners a args vs').sum := by
      intro a
      have l₁ : (given a args vs').length = args.length := by simp [given, o₆]
      have l₂ : (given a args vs₁).length = args.length := by simp [given, hargs.length]
      have l₃ : (lentOwners a args vs').length = args.length := by simp [lentOwners, o₆]
      rw [← sum_list _ (n := args.length) (Nat.le_of_eq l₁), ← sum_list _ (n := args.length) (Nat.le_of_eq l₂), ← sum_list _ (n := args.length) (Nat.le_of_eq l₃)]
      refine sum_add fun i hi => ?_
      have harg : args[i]? = some args[i] := by simp [hi]
      obtain ⟨v, v', home, h₁, h₂, _, h₃⟩ := o₈ i _ harg
      simp only [given, lentOwners, List.getElem?_zipWith, harg, h₁, h₂]
      rcases h₃ with ⟨⟨place, hm⟩, _⟩ | ⟨hm, rfl, _⟩
      · -- Its value was only a placeholder before.
        have hzero : occ a v = 0 := by
          have hlt : i < params.length := by rw [hargs.params]; exact hi
          obtain ⟨w, h₄, h₅⟩ := hargs.kinds i params[i] (by simp [hlt])
          rw [h₁] at h₄; cases h₄
          rcases h₅ with ⟨_, _, o, h₆⟩ | ⟨_, _, _, b, h₆⟩ | ⟨_, h₆, _⟩
          · rw [harg, hm] at h₆; cases h₆
          · rw [harg, hm] at h₆; cases h₆
          · have := h₆ a
            simp only [given, List.getElem?_zipWith, harg, h₁, hm] at this
            simpa using this
        rw [hm]; simp [hzero]
      · cases hx : args[i] with
        | own o => simp
        | borrow b => simp
        | «mut» place => exact absurd hx (hm place)
    refine ⟨out, ⟨?_, o₄, o₂, by rw [o₁, ← hchanged]; exact hpairs, fun place hpl d hd => hboth d.1 (places d hd) place (by simp [hpl]), o₆, o₇, hargs.params, ?_, ?_, ?_⟩,
      by rw [o₅, hargs.pending], hargs.less, fun place hpl d hd => hboth d.1 (places d hd) place (by simp [hpl]), ?_⟩
    · have e : (fun a => extra a + (given a args vs').sum) = fun a => extra a + (given a args vs₁).sum + (lentOwners a args vs').sum := by
        funext a; rw [hsum]; omega
      rw [e]; exact o₃
    · intro i param hi
      obtain ⟨v, h₁, h₂⟩ := hargs.kinds i param hi
      have hlt : i < args.length := by rw [← hargs.params]; exact (List.getElem?_eq_some_iff.mp hi).1
      have harg : args[i]? = some args[i] := by simp [hlt]
      obtain ⟨v₀, v', home, h₃, h₄, h₅, h₆⟩ := o₈ i _ harg
      rw [h₁] at h₃; cases h₃
      refine ⟨v', home, h₄, h₅, ?_⟩
      rcases h₂ with ⟨k₁, k₂, o, k₃⟩ | ⟨k₁, k₂, k₃, b, k₄⟩ | ⟨k₁, k₂, place, k₃⟩
      · have ho : args[i] = .own o := by rw [harg] at k₃; exact Option.some.inj k₃
        rcases h₆ with ⟨⟨place, hm⟩, _⟩ | ⟨_, rfl, rfl⟩
        · rw [ho] at hm; cases hm
        · exact .inl ⟨k₁, fun a => by rw [owners_ a i _ _ _ k₃ h₁ h₄], rfl, o, k₃⟩
      · have ho : args[i] = .borrow b := by rw [harg] at k₄; exact Option.some.inj k₄
        rcases h₆ with ⟨⟨place, hm⟩, _⟩ | ⟨_, rfl, rfl⟩
        · rw [ho] at hm; cases hm
        · exact .inr (.inl ⟨k₁, fun a => by rw [owners_ a i _ _ _ k₄ h₁ h₄], lentMore k₃, rfl, b, k₄⟩)
      · have ho : args[i] = .mut place := by rw [harg] at k₃; exact Option.some.inj k₃
        rcases h₆ with ⟨_, _, hsome⟩ | ⟨hm, _⟩
        · exact .inr (.inr ⟨k₁, fun a => by rw [owners_ a i _ _ _ k₃ h₁ h₄], Option.isSome_iff_exists.mp hsome, place, k₃⟩)
        · exact absurd ho (hm place)
    · intro arg v hv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.mp hi
      obtain ⟨v₀, v', home, h₃, h₄, _, h₆⟩ := o₈ i arg h₁
      rw [h₂] at h₄; cases h₄
      rcases h₆ with ⟨⟨place, rfl⟩, _⟩ | ⟨_, rfl, _⟩
      · exact .inl nofun
      · exact (hargs.lent arg v (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨h₁, h₃⟩⟩)).imp (fun h => h) lentMore
    · intro v hv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      have hlt : i < args.length := by rw [← o₆]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨v₀, v', home, h₃, h₄, _, h₆⟩ := o₈ i args[i] (by simp [hlt])
      rw [hi] at h₄; cases h₄
      rcases h₆ with ⟨_, h, _⟩ | ⟨_, rfl, _⟩
      · exact h
      · exact hargs.whole v (List.mem_of_getElem? h₃)
    · intro other x q w hmore hroot hfit hu hh
      exact o₉ other x q w hroot hfit hu (fun a ha => hboth a (hin a ha) other (by simp [hmore])) (hargs.keeps x q w hu hh)

/-! ## Functions that the proof is not about -/

/-- Whoever keeps its promise changes nothing that others know. -/
theorem promise_sound {owns : Nat → Bool} {args : List Arg} {params : List Param} {vs : List V} {read : List Place} {v : V} {m₁ : Mem} {s₁ : State}
    {homes : List (Option Home)} {out : List (Place × Home)} {back : List (Option V)}
    (howns : ∀ i, owns i = true ↔ c.isRoot i) (hpassed : Passed c extra m₁ s₁ args params read vs homes out)
    (hread : ∀ p ∈ read, ∃ x, p.root = some x ∧ Usable s₁ x) (hpend : m₁.pending = [])
    (hp : Promise owns args vs m₁ m' v back) :
    Inv (c.lending (out.map (·.2))) (fun a => extra a + occ a v + (backOwners a homes back).sum) m' s₁ ∧ (∀ d ∈ out, There c m' s₁ d.1 d.2) ∧
      ∀ (i : Nat) home, homes[i]? = some (some home) → ∃ w, back[i]? = some (some w) ∧ w.whole = true := by
  have hI := hpassed.inv
  have holds : ∀ {r p w}, c.isRoot r → Holds m₁ r p w → Holds m' r p w := fun hr hh => hp.holds _ _ _ ((howns _).mpr hr) hh
  have one : ∀ {i p q r b}, Known c m₁ s₁ i p → p ++ [.inside] = q ++ .inside :: r → Holds m₁ i q (.ref b) → m₁.count b = 1 → m'.count b = 1 := by
    intro i p q r b hq e hb hone
    obtain ⟨hr, _, hsole⟩ := hI.known (c := c.lending _) hq
    refine hp.alone i q b ((howns i).mpr hr) hb hone fun arg w q' hw hin => ?_
    rcases hpassed.lent arg w hw with h | h
    · exact h
    · -- What was lent has no pointer to what others know to be alone.
      exfalso
      rcases h with h0 | ⟨place, hpl, x, q₀, hroot, hfit, hholds, hnot⟩
      · have := holds_bits (m := { m₁ with loc := fun _ => some w }) (id := 0) rfl h0 hin b
        simp [occ] at this
      · obtain ⟨x', hx', hux⟩ := hread place hpl
        rw [hroot] at hx'; cases hx'
        obtain ⟨r₁, p₁, e₁, _, e₃, e₄, _⟩ | h0 := hI.source hpassed.there (hpassed.apart place hpl) hroot hux hfit (hholds hux) hnot
        · obtain ⟨hij, hpre⟩ := sole_apart hI.counts hr e₁ hsole e hb (e₃.within hin) (by simp [occ])
          subst hij
          exact e₄ p hq (((List.prefix_append p₁ _).trans hpre).trans (prefix_of_split e))
        · have := holds_bits (m := { m₁ with loc := fun _ => some w }) (id := 0) rfl h0 hin b
          simp [occ] at this
  have known : ∀ {i p}, Known c m₁ s₁ i p → Sole m' i p := by
    intro i p hq
    obtain ⟨hr, _, hsole⟩ := hI.known (c := c.lending _) hq
    exact hsole.keep fun q r b e hb hone => ⟨holds hr hb, one hq e hb hone⟩
  have loc : ∀ i, m'.loc i = m₁.loc i := fun i => by rw [hp.loc]
  have haround : Around (c.lending (out.map (·.2))) m' := by
    refine ⟨fun i => by rw [loc]; exact hI.around.loc i, fun r p w hr hh => holds hr (hI.around.holds r p w hr hh), fun r p hq => ?_, hI.around.hole⟩
    obtain ⟨h₁, h₂, _⟩ := hI.around.alone r p hq
    have hq : c.outer.alone r p := hq
    exact ⟨h₁, h₂, known (.inr ⟨by show c.width ≤ c.width + r; omega, by show c.outer.alone (c.width + r - c.width) p; rwa [Nat.add_sub_cancel_left]⟩)⟩
  -- The way to what is lent.
  have way : ∀ {r p l}, c.isRoot r → (∀ q r', p = q ++ .inside :: r' → Known c m₁ s₁ r q) → m₁.follow true ⟨.var r, []⟩ p = .ok l →
      m'.follow true ⟨.var r, []⟩ p = .ok l :=
    fun hr hbefore hl => follow_true_keep hl fun q r' b e hb hone => ⟨holds hr hb, one (hbefore q r' e) rfl hb hone⟩
  refine ⟨⟨⟨⟨hp.fresh, fun a => ?_⟩, hI.bound, fun id hl hk => by rw [loc]; exact hI.owned id hl hk, fun id hl hk => by rw [loc]; exact hI.pointers id hl hk,
    fun id hb ho hl => by rw [loc]; exact hI.dead id hb ho hl, fun id v hl hc hv => hI.bits id v hl hc (by rw [← loc]; exact hv), ?_, haround, ?_,
    hI.casesKeep (fun _ h => h) (fun _ h => h) (fun _ _ j _ => loc j) (fun i _ _ => loc i) fun _ _ _ _ _ _ hfrom => holds hfrom.root⟩, fun l hl => ?_⟩,
    fun d hin => ?_, fun i home hi => ?_⟩
  · have h₁ := hI.counts.count a
    have h₂ := hp.counts a
    unfold owners at h₁ ⊢
    have h₃ : ownersIn (c.lending (out.map (·.2))) m' a = ownersIn (c.lending (out.map (·.2))) m₁ a := by funext i; simp [ownersIn, loc]
    have h₄ : (backs a args back).sum = (backOwners a homes back).sum := by
      have : backs a args back = backOwners a homes back := by
        refine List.ext_getElem? fun i => ?_
        simp only [backs, backOwners, List.getElem?_zipWith]
        by_cases hi : i < args.length
        · have hi' : i < params.length := by rw [hpassed.number]; exact hi
          obtain ⟨_, home, _, h₅, h₆⟩ := hpassed.kinds i params[i] (by simp [hi'])
          rw [h₅]
          rcases h₆ with ⟨_, _, rfl, o, h₇⟩ | ⟨_, _, _, rfl, b, h₇⟩ | ⟨_, _, ⟨h, rfl⟩, place, h₇⟩ <;> rw [h₇] <;> cases back[i]? with
            | none => rfl
            | some w => cases w <;> rfl
        · rw [List.getElem?_eq_none (l := args) (by omega), List.getElem?_eq_none (l := homes) (by rw [hpassed.places]; omega)]
      rw [this]
    rw [hpend] at h₁
    rw [h₃, hp.pending]
    simp only [List.count_nil] at h₁ ⊢
    omega
  · intro id hu hk
    obtain ⟨w, hw, hc⟩ := hI.borrowed id hu hk
    refine ⟨w, by rw [loc]; exact hw, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (holds h₁ h₃)
    | place r path p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r path p h₁ h₂ h₃ h₄ (holds (Ctx.isRoot_own h₂ h₃) h₅) h₆
    | left r p h₁ h₂ h₃ h₄ h₅ h₆ =>
      exact .left r p h₁ h₂ h₃ h₄ h₅ (holds (Ctx.isRoot_own h₁ (by have h₂ : (c.var r).kind = .pointer := h₂; rw [h₂]; nofun)) h₆)
  · intro q hq
    obtain ⟨i, p, hi, h₁, h₂, h₃, h₄⟩ := hI.alone q hq
    exact ⟨i, p, hi, h₁, h₂, h₃.still fun j _ _ => loc j, known (.inl ⟨q, hq, hi, h₁, h₃, h₄⟩)⟩
  · obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := hI.holes l (hp.holes l hl)
    refine ⟨r, p, hh, h₁, h₂, way h₁ (fun q r' e => ?_) h₃⟩
    rcases hh with hh | ⟨hw, hh⟩
    · obtain ⟨⟨place, home⟩, hin, he⟩ := List.mem_map.mp hh
      dsimp only at he; subst he
      exact (hpassed.there _ hin).before q r' e
    · exact .inr ⟨hw, (hI.around.hole _ _ hh).2.2.2 q r' e⟩
  · have ht := hpassed.there d hin
    have hroot := Ctx.isRoot_own (c := c) (hI.bound _ ht.usable.1) ht.holder
    obtain ⟨l, hl, hat⟩ := ht.hole
    have hl' := way hroot ht.before hl
    refine ⟨ht.root, ht.fit, ht.usable, ht.holder, ht.shut, ⟨l, hl', ?_⟩, fun q r e => ?_⟩
    · obtain ⟨l', h₁, h₂⟩ := holds hroot ⟨l, follow_weaken hl, hat⟩
      rw [follow_weaken hl'] at h₁; cases h₁; exact h₂
    · exact known_keep (ht.before q r e) (fun fact _ hf => hf.still fun j _ _ => loc j) fun _ => known (ht.before q r e)
  · have hlt : i < params.length := by rw [hpassed.number, ← hpassed.places]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨_, home', _, h₅, h₆⟩ := hpassed.kinds i params[i] (by simp [hlt])
    rw [hi] at h₅; cases h₅
    rcases h₆ with ⟨_, _, h₇, _⟩ | ⟨_, _, _, h₇, _⟩ | ⟨_, _, _, place, h₇⟩
    · cases h₇
    · cases h₇
    · exact hp.returned i place h₇

end Mir
