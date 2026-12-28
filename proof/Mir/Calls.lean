import Mir.Along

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
  ⟨fun q hq => h.alone q (hl.alone q hq), fun f hf => h.cases f (hl.cases f hf), fun x loan hx hk hu => h.loans x loan (hl.loans _ hx) hk (hl.usable x hu)⟩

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

/-- What the arguments of a call are. There is nothing yet for those that are lent. -/
structure ArgsSound (c : Ctx) (extra : Nat → Nat) (m m' : Mem) (s s' : State) (args : List Arg) (read : List Place) (vs : List V) : Prop where
  inv : Inv c (fun a => extra a + (given a args vs).sum) m' s'
  pending : m'.pending = m.pending
  length : vs.length = args.length
  keeps : ∀ x p w, Usable s' x → Holds m x p w → Holds m' x p w
  less : Less s s'
  lent : ∀ arg v, (arg, v) ∈ args.zip vs → (¬ ∃ b, arg = .borrow b) ∨ LentAs m' s' read v
  nothing : ∀ place v, (Arg.mut place, v) ∈ args.zip vs → ∀ a, occ a v = 0
  whole : ∀ v ∈ vs, v.whole = true

theorem LentAs.more {read read' : List Place} {v : V} (h : LentAs m s read v) (hk : ∀ x p w, Usable s' x → Holds m x p w → Holds m' x p w)
    (hl : Less s s') (hr : ∀ p ∈ read, p ∈ read') : LentAs m' s' read' v := by
  rcases h with h | ⟨place, h₁, x, p, h₂, h₃, h₄, h₅⟩
  · exact .inl h
  · exact .inr ⟨place, hr _ h₁, x, p, h₂, h₃, fun h => hk _ _ _ h (h₄ (hl.usable x h)), fun q hq => h₅ q (hl.alone q hq)⟩

/-- Copying what is in a place adds an owner, whatever the type is. -/
theorem copy_sound (h : Inv c extra m s) (hs : Simple c) {place : Place} {ty : Nat} (hc : Mir.read c s place = .ok ty) (n : Int) :
    OperandSound c extra m (s.shared place) (m.operand c n (.copy place)) ∧
      ∀ m' v, m.operand c n (.copy place) = .ok (m', v) → ∀ x p w, Holds m x p w → Holds m' x p w := by
  have hty := type_of_read hc
  obtain ⟨id, hroot, hu, he, hv⟩ := read_sound h hs hc
  simp only [Mem.operand, bind, Except.bind]
  cases hr : m.read c place with
  | error e => exact ⟨⟨fun e' h' => (by cases h'; exact he e hr), fun _ _ h' => by cases h'⟩, fun _ _ h' => by cases h'⟩
  | ok w =>
    obtain ⟨hholds, hthere, hwhole⟩ := hv w hr
    dsimp only
    simp only [hty, Option.map_some, Option.getD_some]
    split
    · obtain ⟨m₁, hm, hcontent, hcount, hsize, hpend, hloc, hfresh⟩ := retain_effect (Counts.there_refs hthere) h.counts.fresh
      rw [hm]
      refine ⟨⟨fun e' h' => (by cases h'), fun m' v h' => ?_⟩, fun m' v h' x p w hh => ?_⟩
      · cases h'
        obtain ⟨p, hp, hholds⟩ := hholds
        refine ⟨(h.weaken (weaker_shared _ place)).more hs ⟨by rw [hsize]; exact hfresh, fun a => ?_⟩ hcontent ?_, hpend, hwhole⟩
        · rw [hcount, h.counts.count, owners_content hcontent hsize hpend, occ_refs]; omega
        · intro i q hq q₁ r b e hb
          rw [hcount, occ_refs, read_apart h hroot hu hp hholds (hq.shared_weaken (.refl _)) e hb]
          rfl
      · cases h'; exact hh.more fun base v hb => by rw [hcontent]; exact hb
    · cases hb : bitsOnly w with
      | error e' => exact ⟨⟨fun e h' => (by cases h'; exact bitsOnly_error hb), fun _ _ h' => by cases h'⟩, fun _ _ h' => by cases h'⟩
      | ok u =>
        refine ⟨⟨fun e' h' => (by cases h'), fun m' v h' => ?_⟩, fun m' v h' x p w hh => ?_⟩
        · cases h'
          have h0 := bitsOnly_ok hb
          exact ⟨by simpa [h0] using h.weaken (weaker_shared _ place), rfl, hwhole⟩
        · cases h'; exact hh

/-- The kinds of parameters that an argument is for. -/
def Arg.kind : Arg → Kind
  | .own _ => .owned
  | .borrow _ => .borrowed
  | .mut _ | .lend _ => .pointer

/-- What is known if nobody has a copy of this place, and nobody can change it. -/
theorem weaker_known {place : Place} (hw : Weaker c s s') (hnot : ∀ q ∈ s'.alone, place.contains q = false) : Weaker c (s.shared place) s' :=
  ⟨hw.live, hw.owners, hw.usable, hw.loans, fun q hq => List.mem_filter.mpr ⟨hw.alone q hq, by simp [hnot q hq]⟩, hw.cases⟩

theorem args_sound (h : Inv c extra m s) (hs : Simple c) (made : Made) {args : List Arg} (hp : args.all (·.isSimple) = true) (n : Nat → Int)
    {params : List Param} {changed read : List Place} (hc : Mir.arguments c s args params = .ok (s', changed, read)) :
    (∀ e, m.args c n (args.map (·.plain c made)) = .error e → e ≠ .memory) ∧ ∀ m' vs, m.args c n (args.map (·.plain c made)) = .ok (m', vs) →
      ArgsSound c extra m m' s s' (args.map (·.plain c made)) read vs := by
  induction args generalizing m s extra params changed read n with
  | nil =>
    cases params with
    | cons => cases hc
    | nil =>
      have := ok_pure hc; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      refine ⟨fun e he => (by cases he), fun m' vs hv => ?_⟩
      cases hv
      exact ⟨by simpa [given] using h, rfl, rfl, fun _ _ _ _ h => h, .refl _, fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h⟩
  | cons arg args ih =>
    cases params with
    | nil => cases hc
    | cons param params =>
      simp only [List.all_cons, Bool.and_eq_true] at hp
      -- How the first one goes together with the others.
      have together : ∀ {arg' m₁ s₁ v changed' read'} (_ : Inv c (fun a => extra a + (given a [arg'] [v]).sum) m₁ s₁) (_ : m₁.pending = m.pending)
          (_ : ∀ x p w, Usable s₁ x → Holds m x p w → Holds m₁ x p w) (_ : Less s s₁) (_ : v.whole = true)
          (_ : (¬ ∃ b, arg' = .borrow b) ∨ LentAs m₁ s₁ read v) (_ : ∀ place, arg' = .mut place → ∀ a, occ a v = 0)
          (_ : ∀ p ∈ read', p ∈ read) (_ : Mir.arguments c s₁ args params = .ok (s', changed', read')),
          (∀ e, (m₁.args c (fun i => n (i + 1)) (args.map (·.plain c made)) >>= fun r => pure (r.1, v :: r.2)) = .error e → e ≠ .memory) ∧
          ∀ m' vs, (m₁.args c (fun i => n (i + 1)) (args.map (·.plain c made)) >>= fun r => pure (r.1, v :: r.2)) = .ok (m', vs) →
            ArgsSound c extra m m' s s' (arg' :: args.map (·.plain c made)) read vs := by
        intro arg' m₁ s₁ v changed' read' hI hpend hkeeps hless hwhole hlent hzero hread hrest
        obtain ⟨he, hok⟩ := ih hI (by simpa using hp.2) (fun i => n (i + 1)) hrest
        cases ha : m₁.args c (fun i => n (i + 1)) (args.map (·.plain c made)) with
        | error e => exact ⟨fun e' h' => (by cases h'; exact he e ha), fun _ _ h' => by cases h'⟩
        | ok r =>
          obtain ⟨m₂, vs⟩ := r
          have hr := hok m₂ vs ha
          refine ⟨fun e' h' => (by cases h'), fun m' vs' h' => ?_⟩
          cases h'
          have lentAs : LentAs m₁ s₁ read v → LentAs m₂ s' read v := fun h => h.more hr.keeps hr.less fun _ h => h
          have lentIn : ∀ {w}, LentAs m₂ s' read' w → LentAs m₂ s' read w := fun h => h.more (fun _ _ _ _ h => h) (.refl _) hread
          refine ⟨?_, by rw [hr.pending, hpend], by simp [hr.length], fun x p w hu hh => hr.keeps x p w hu (hkeeps x p w (hr.less.usable x hu) hh),
            hless.trans hr.less, ?_, ?_, ?_⟩
          · have e : (fun a => extra a + (given a (arg' :: args.map (·.plain c made)) (v :: vs)).sum) =
                fun a => extra a + (given a [arg'] [v]).sum + (given a (args.map (·.plain c made)) vs).sum := by
              funext a; simp [given]; omega
            rw [e]; exact hr.inv
          · intro arg₁ w hw
            simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hw
            rcases hw with ⟨rfl, rfl⟩ | hw
            · exact hlent.imp (fun h => h) lentAs
            · exact (hr.lent arg₁ w hw).imp (fun h => h) lentIn
          · intro place w hw
            simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hw
            rcases hw with ⟨h', rfl⟩ | hw
            · exact hzero place h'.symm
            · exact hr.nothing place w hw
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hwhole
            · exact hr.whole w hw
      have later : ∀ {place s₁ changed' read'}, Weaker c s s₁ → Less s s₁ → (∀ p ∈ read', p ∈ read) → Mir.arguments c s₁ args params = .ok (s', changed', read') →
          (∀ e, (m.args c (fun i => n (i + 1)) (args.map (·.plain c made)) >>= fun r => pure (r.1, .num 0 :: r.2)) = .error e → e ≠ .memory) ∧
          ∀ m' vs, (m.args c (fun i => n (i + 1)) (args.map (·.plain c made)) >>= fun r => pure (r.1, .num 0 :: r.2)) = .ok (m', vs) →
            ArgsSound c extra m m' s s' (.mut place :: args.map (·.plain c made)) read vs := by
        intro place s₁ changed' read' hw hl hr hc
        exact together (by simpa [given, occ] using h.weaken hw) rfl (fun _ _ _ _ h => h) hl rfl (.inl nofun) (fun _ _ _ => rfl) hr hc
      cases arg with
      | lend place =>
        -- Either it changes something, or it is copied.
        have both : ∀ {s₁ changed' read' ty}, Mir.read c s place = .ok ty → Weaker c s s₁ → Less s s₁ → (∀ q ∈ s₁.alone, place.contains q = false) →
            (∀ p ∈ read', p ∈ read) → Mir.arguments c s₁ args params = .ok (s', changed', read') →
            (∀ e, m.args c n ((Arg.lend place :: args).map (·.plain c made)) = .error e → e ≠ .memory) ∧
            ∀ m' vs, m.args c n ((Arg.lend place :: args).map (·.plain c made)) = .ok (m', vs) →
              ArgsSound c extra m m' s s' ((Arg.lend place :: args).map (·.plain c made)) read vs := by
          intro s₁ changed' read' ty hread hw hl hnot hr hrest
          simp only [List.map_cons, Arg.plain]
          split
          · simp only [Mem.args]; exact later hw hl hr hrest
          · obtain ⟨⟨he, hok⟩, hkeep⟩ := copy_sound h hs hread (n 0)
            simp only [Mem.args, bind, Except.bind]
            cases ho : m.operand c (n 0) (.copy place) with
            | error e => exact ⟨fun e' h' => (by cases h'; exact he e ho), fun _ _ h' => by cases h'⟩
            | ok r =>
              obtain ⟨m₁, v⟩ := r
              obtain ⟨hI, hpend, hwhole⟩ := hok m₁ v ho
              exact together (by simpa [given] using hI.weaken (weaker_known hw hnot)) hpend (fun x p w _ hh => hkeep m₁ v ho x p w hh) hl hwhole (.inl nofun) nofun hr hrest
        simp only [Mir.arguments] at hc
        split at hc
        · simp_all
        · simp_all
        · simp_all
        · rename_i place' heq hk
          cases heq
          obtain ⟨hlent, hc⟩ := ok_if hc
          have hlent : param.isLent = true := by simpa using hlent
          obtain ⟨_, _, hc⟩ := ok_bind hc
          split at hc
          · obtain ⟨s₁, h₁, h₂⟩ := ok_bind hc
            obtain ⟨⟨s₂, changed', read'⟩, h₃, h₄⟩ := ok_bind h₂
            have := ok_pure h₄; simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, _, rfl⟩ := this
            obtain ⟨ty, hread⟩ := (lend_ok h₁).2.2 hlent
            have hw := weaker_lend h₁
            rw [(lend_ok h₁).1] at h₃ hw
            exact both hread hw ((less_touch s place .write).trans (less_changed _ place)) (fun q hq => (changed_still hq).1) (fun _ h => h) h₃
          · obtain ⟨ty, hread, hc⟩ := ok_bind hc
            obtain ⟨_, _, hc⟩ := ok_bind hc
            obtain ⟨⟨s₂, changed', read'⟩, h₃, h₄⟩ := ok_bind hc
            have := ok_pure h₄; simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, _, rfl⟩ := this
            exact both hread ((touch_spec (c := c) s place .read).1.trans (weaker_shared _ place)) ((less_touch s place .read).trans (less_shared _ place))
              (fun q hq => shared_alone hq) (fun _ h => by simp [h]) h₃
        · cases hc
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
          obtain ⟨rfl, _, rfl⟩ := this
          have hw := weaker_lend h₁
          rw [(lend_ok h₁).1] at h₃ hw
          simp only [List.map_cons, Arg.plain, Mem.args]
          exact later hw ((less_touch s place .write).trans (less_changed _ place)) (fun _ h => h) h₃
        · simp_all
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
          simp only [List.map_cons, Arg.plain, Mem.args, bind, Except.bind]
          cases ho : m.operand c (n 0) o with
          | error e => exact ⟨fun e' h' => (by cases h'; exact he e ho), fun _ _ h' => by cases h'⟩
          | ok r =>
            obtain ⟨m₁, v⟩ := r
            obtain ⟨hI, hpend, hwhole⟩ := hok m₁ v ho
            obtain ⟨k₁, k₂⟩ := operand_keeps h hs (by simpa [Arg.isSimple] using hp.1) h₁ ho
            exact together (by simpa [given] using hI) hpend k₁ k₂ hwhole (.inl nofun) nofun (fun _ h => h) h₄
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
              (.inr (.inl fun a => rfl)) nofun (fun _ h => h) h₃
          | read place =>
            dsimp only at h₃
            obtain ⟨_, h₄⟩ := ok_if h₃
            obtain ⟨_, _, h₄⟩ := ok_bind h₄
            obtain ⟨⟨s₂, changed', read'⟩, h₅, h₆⟩ := ok_bind h₄
            have := ok_pure h₆; simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, _, rfl⟩ := this
            obtain ⟨t, h₇, h₈⟩ := ok_bind h₁
            have := ok_pure h₈; simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, _⟩ := this
            obtain ⟨id, hroot, hu, he, hv⟩ := read_sound h hs h₇
            have hw := (touch_spec (c := c) s place .read).1.trans (weaker_shared _ place)
            simp only [List.map_cons, Arg.plain, Mem.args, bind, Except.bind]
            cases hr : m.read c place with
            | error e => exact ⟨fun e' h' => (by cases h'; exact he e hr), fun _ _ h' => by cases h'⟩
            | ok v =>
              obtain ⟨⟨p, hfit, hholds⟩, _, hwhole⟩ := hv v hr
              exact together (m₁ := m) (v := v) (by simpa [given] using h.weaken hw) rfl (fun _ _ _ _ h => h) ((less_touch s place .read).trans (less_shared _ place)) hwhole
                (.inr (.inr ⟨place, by simp, id, p, hroot, hfit.any,
                  fun _ => hholds, fun q hq => shared_alone hq⟩)) nofun (fun _ h => by simp [h]) h₅
        all_goals first | (cases hc; done) | simp_all

/-- Every argument is for a parameter of its kind. -/
theorem arguments_fit {s : State} {args : List Arg} {params : List Param} {r : State × List Place × List Place} (h : Mir.arguments c s args params = .ok r) :
    args.map (·.kind) = params.map (·.kind) := by
  induction args generalizing s params r with
  | nil => cases params with
    | nil => rfl
    | cons => cases h
  | cons arg args ih => cases params with
    | nil => cases h
    | cons param params =>
      simp only [Mir.arguments] at h
      simp only [List.map_cons]
      split at h
      · rename_i hk
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, h⟩ := ok_if h
        rw [hk, ih h]; rfl
      · rename_i b hk
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, _, h⟩ := ok_bind h
        cases b with
        | const => rw [hk, ih h]; rfl
        | read place =>
          obtain ⟨_, h⟩ := ok_if h
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, h₁, _⟩ := ok_bind h
          rw [hk, ih h₁]; rfl
      · rename_i hk
        obtain ⟨_, h⟩ := ok_if h
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, h₁, _⟩ := ok_bind h
        rw [hk, ih h₁]; rfl
      · rename_i hk
        obtain ⟨_, h⟩ := ok_if h
        obtain ⟨_, _, h⟩ := ok_bind h
        split at h
        · obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, h₁, _⟩ := ok_bind h
          rw [hk, ih h₁]; rfl
        · obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, h₁, _⟩ := ok_bind h
          rw [hk, ih h₁]; rfl
      · cases h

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
  /-- Only parameters and captured variables are pointers. -/
  pointers : ∀ id, id < f.width → (f.var id).kind = .pointer → id < f.function.signature.params.length ∨ id ∈ f.function.captures
  captures : f.function.captures.Nodup ∧ ∀ id ∈ f.function.captures, f.function.signature.params.length ≤ id ∧ id < f.width ∧ (f.var id).kind ≠ .owned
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

/-- All arguments are there, and everything that somebody else can change is lent. `out` has the places and where they are. -/
structure Passed (c : Ctx) (extra : Nat → Nat) (m : Mem) (s : State) (args : List Arg) (read : List Place) (vs : List V) (out : List (Place × Home)) : Prop where
  inv : Inv (c.lending (out.map (·.2))) (fun a => extra a + (given a args vs).sum) m s
  there : ∀ d ∈ out, There c m s d.1 d.2
  pairs : (out.map (·.1)).Pairwise fun a b => a.overlaps b = false
  /-- What is only read has nothing to do with what is lent. -/
  apart : ∀ place ∈ read, ∀ d ∈ out, d.1.overlaps place = false
  length : vs.length = args.length
  lent : ∀ arg v, (arg, v) ∈ args.zip vs → (¬ ∃ b, arg = .borrow b) ∨ LentAs m s read v
  whole : ∀ v ∈ vs, v.whole = true

theorem Passed.more {args : List Arg} {read read' : List Place} {vs : List V} {out : List (Place × Home)} (h : Passed c extra m s args read vs out)
    (hr : ∀ p ∈ read, p ∈ read') (hapart : ∀ place ∈ read', ∀ d ∈ out, d.1.overlaps place = false) : Passed c extra m s args read' vs out :=
  ⟨h.inv, h.there, h.pairs, hapart, h.length, fun arg v hv => (h.lent arg v hv).imp (fun h => h) fun h => h.more (fun _ _ _ _ h => h) (.refl _) hr, h.whole⟩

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
          have hno := ht.shut.loans x _ e₁ rfl hux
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

theorem sum_add {n : Nat} {f g h : Nat → Nat} (hf : ∀ i, i < n → f i = g i + h i) : sum n f = sum n g + sum n h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [ih fun i hi => hf i (by omega), hf n (by omega)]; omega

theorem at_idxOf {l : List Nat} {a : Nat} (h : a ∈ l) : l[l.idxOf a]? = some a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb; simp
    · have := ih ((List.mem_cons.mp h).resolve_left fun h => hb h.symm)
      have hne : (b == a) = false := by simpa using hb
      rw [List.idxOf_cons, hne]; simpa using this

/-- The sum over the variables that a function has captured. -/
theorem sum_captures {l xs : List Nat} {n : Nat} (hl : l.Nodup) (hx : xs.length = l.length) (hn : ∀ i ∈ l, i < n) :
    sum n (fun i => if i ∈ l then (xs[l.idxOf i]?).getD 0 else 0) = xs.sum := by
  induction l generalizing xs with
  | nil => cases xs with
    | nil => exact sum_zero fun i _ => by simp
    | cons => simp at hx
  | cons k l ih => cases xs with
    | nil => simp at hx
    | cons x xs =>
      have hk := (List.nodup_cons.mp hl)
      rw [List.sum_cons, ← ih hk.2 (by simpa using hx) fun i hi => hn i (by simp [hi])]
      rw [sum_add (f := fun i => if i ∈ k :: l then ((x :: xs)[(k :: l).idxOf i]?).getD 0 else 0) (g := fun i => if i = k then x else 0)
        (h := fun i => if i ∈ l then (xs[l.idxOf i]?).getD 0 else 0) (n := n) fun i _ => ?_]
      · rw [sum_one (i := k) (hn k (by simp)) fun j _ h => if_neg h]; simp
      · by_cases h : i = k
        · subst h; simp [hk.1]
        · by_cases hi : i ∈ l
          · have : (k :: l).idxOf i = l.idxOf i + 1 := by 
              have hne : (k == i) = false := by simpa using Ne.symm h
              rw [List.idxOf_cons, hne]; rfl
            simp [h, hi, this]
          · simp [h, hi]

/-- The owners among what a function has captured, which belong to it for as long as it runs. -/
def capturedOwners (f : Context) (a : Nat) (captured : List V) : List Nat :=
  List.zipWith (fun id v => if (f.var id).kind = .pointer then occ a v else 0) f.function.captures captured

/-- When a function starts, the checker is right about its variables. -/
theorem enter_sound {f : Context} (hf : Good f) {args : List Arg} {read : List Place} {vs captured : List V} {out : List (Place × Home)}
    (hp : Passed c (fun a => extra a + (capturedOwners f a captured).sum) m s args read vs out) (hkinds : args.map (·.kind) = f.function.signature.params.map (·.kind))
    (hread : ∀ p ∈ read, ∃ x, p.root = some x ∧ Usable s x) (hcaptured : captured.length = f.function.captures.length)
    (hlent : ∀ (k : Nat) id v, f.function.captures[k]? = some id → captured[k]? = some v → v.whole = true ∧ ((f.var id).kind = .borrowed → LentAs m s read v))
    (hbits : ∀ i v, i < f.width → (m.enter f vs captured).loc i = some v → f.counted (f.var i).ty = false → bitsOnly v = .ok ()) :
    Inv ((c.lending (out.map (·.2))).called f s m) extra (m.enter f vs captured) (start f) := by
  have hmoved := enter_moved f m vs captured
  have hnumber : args.length = f.function.signature.params.length := by simpa using congrArg List.length hkinds
  have hlen : vs.length = f.function.signature.params.length := by rw [hp.length, hnumber]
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
  -- How many owners a variable has got.
  let got := fun (a id : Nat) => ((given a args vs)[id]?).getD 0 + if id ∈ f.function.captures then ((capturedOwners f a captured)[f.function.captures.idxOf id]?).getD 0 else 0
  -- The value of a variable, and what kind of argument it was.
  have arg : ∀ id, (id < vs.length ∨ id ∈ f.function.captures) → ∃ v, (m.enter f vs captured).loc id = some v ∧ v.whole = true ∧
      ((f.var id).kind ≠ .borrowed ∧ (∀ a, got a id = occ a v) ∨ (f.var id).kind = .borrowed ∧ (∀ a, got a id = 0) ∧ LentAs m s read v) := by
    intro id hid
    by_cases hv : id < vs.length
    · have hnc : id ∉ f.function.captures := fun h => by have := (hf.captures.2 id h).1; omega
      have h₁ : vs[id]? = some vs[id] := by simp [hv]
      have harg : args[id]? = some (args[id]'(by rw [← hp.length]; exact hv)) := by simp
      have hkind : (args[id]'(by rw [← hp.length]; exact hv)).kind = (f.var id).kind := by
        have h₂ := congrArg (·[id]?) hkinds
        simp only [List.getElem?_map, harg, hparams id (by omega), Option.map_some, Option.some.injEq] at h₂
        exact h₂
      refine ⟨vs[id], by rw [loc id (by omega), if_pos hv, h₁], hp.whole _ (List.getElem_mem hv), ?_⟩
      have hgot : ∀ a, got a id = match (args[id]'(by rw [← hp.length]; exact hv)) with | .borrow _ => 0 | _ => occ a vs[id] := by
        intro a
        simp only [got, if_neg hnc, Nat.add_zero, given, List.getElem?_zipWith, harg, h₁]
        cases (args[id]'(by rw [← hp.length]; exact hv)) <;> rfl
      have hmem := hp.lent (args[id]'(by rw [← hp.length]; exact hv)) vs[id] (List.mem_iff_getElem?.mpr ⟨id, List.getElem?_zip_eq_some.mpr ⟨harg, h₁⟩⟩)
      cases hx : (args[id]'(by rw [← hp.length]; exact hv)) with
      | borrow b =>
        rw [hx] at hkind hgot hmem
        exact .inr ⟨hkind.symm, hgot, hmem.resolve_left fun h => h ⟨b, rfl⟩⟩
      | own | «mut» | lend =>
        rw [hx] at hkind hgot
        exact .inl ⟨by rw [← hkind]; simp [Arg.kind], hgot⟩
    · have hc := hid.resolve_left hv
      obtain ⟨h₁, h₂, h₃⟩ := hf.captures.2 id hc
      have hidx := List.idxOf_lt_length_of_mem hc
      have hlt : f.function.captures.idxOf id < captured.length := by rw [hcaptured]; exact hidx
      have hat : f.function.captures[f.function.captures.idxOf id]? = some id := at_idxOf hc
      have hval : captured[f.function.captures.idxOf id]? = some captured[f.function.captures.idxOf id] := List.getElem?_eq_getElem hlt
      obtain ⟨h₄, h₅⟩ := hlent _ id _ hat hval
      have hgot : ∀ a, got a id = if (f.var id).kind = .pointer then occ a captured[f.function.captures.idxOf id] else 0 := by
        intro a
        simp only [got, if_pos hc]
        rw [List.getElem?_eq_none (by simp [given]; omega)]
        simp only [capturedOwners, List.getElem?_zipWith, hat, hval, Option.getD_none, Nat.zero_add, Option.getD_some]
      refine ⟨captured[f.function.captures.idxOf id], by rw [loc id h₂, if_neg hv, if_pos hc, hval], h₄, ?_⟩
      cases hk : (f.var id).kind with
      | owned => exact absurd hk h₃
      | borrowed => exact .inr ⟨rfl, fun a => by rw [hgot, hk]; rfl, h₅ hk⟩
      | pointer => exact .inl ⟨nofun, fun a => by rw [hgot, hk]; rfl⟩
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
    have : sum f.width (ownersIn ((c.lending (out.map (·.2))).called f s m) (m.enter f vs captured) a) = (given a args vs).sum + (capturedOwners f a captured).sum := by
      rw [← sum_list (given a args vs) (n := f.width) (by simp [given]; omega),
        ← sum_captures (xs := capturedOwners f a captured) (n := f.width) hf.captures.1 (by simp [capturedOwners, hcaptured]) fun i hi => (hf.captures.2 i hi).2.1]
      refine sum_add fun i hi => ?_
      show _ = got a i
      unfold ownersIn
      by_cases hv : i < vs.length ∨ i ∈ f.function.captures
      · obtain ⟨v, hv', _, h⟩ := arg i hv
        rw [hv']
        rcases h with ⟨hk, h⟩ | ⟨hk, h, _⟩
        · rw [if_pos ((own hi).mpr hk), h]; rfl
        · have hr : ¬ ((c.lending (out.map (·.2))).called f s m).isRoot i := fun h' => (own hi).mp h' hk
          rw [if_neg hr, h]
      · have hv₁ : ¬ i < vs.length := fun h => hv (.inl h)
        have hg : got a i = 0 := by
          simp only [got]
          rw [if_neg fun h => hv (.inr h), List.getElem?_eq_none (by simp [given]; omega)]; rfl
        rw [loc i hi, if_neg hv₁, if_neg (fun h => hv (.inr h)), hg]
        by_cases hr : ((c.lending (out.map (·.2))).called f s m).isRoot i
        · rw [if_pos hr]; split <;> rfl
        · rw [if_neg hr]
    omega
  · intro id hl _
    obtain ⟨h₁, h₂⟩ := (live id).mp hl
    by_cases hv : id < vs.length ∨ id ∈ f.function.captures
    · obtain ⟨v, hv', _⟩ := arg id hv; exact ⟨v, hv'⟩
    · exact ⟨.nil, by rw [loc id h₁, if_neg fun h => hv (.inl h), if_neg fun h => hv (.inr h), if_pos (h₂.resolve_left hv).1]⟩
  · intro id hid hk
    obtain ⟨v, hv, _⟩ := arg id (by rw [hlen]; exact hf.pointers id hid hk); exact ⟨v, hv⟩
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

theorem sum_filter (n : Nat) (p : Nat → Bool) (g : Nat → Nat) : (((List.range n).filter p).map g).sum = sum n fun k => if p k then g k else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append_nat, ih]
    simp only [sum]
    cases h : p n <;> simp [h]

/-- What comes back from what a function has captured, by variable. -/
def capturedBack (f : Context) (m : Mem) (a : Nat) : List Nat :=
  f.function.captures.map fun id => if (f.var id).kind = .pointer then ((m.loc id).map (occ a)).getD 0 else 0

theorem othersBack_sum (f : Context) (m : Mem) (a : Nat) : ownersAll a (f.othersBack m) = (capturedBack f m a).sum := by
  rw [← sum_list (capturedBack f m a) (Nat.le_refl _)]
  simp only [ownersAll, Context.othersBack, Function.changing, List.map_map]
  rw [sum_filter, show (capturedBack f m a).length = f.function.captures.length by simp [capturedBack]]
  refine sum_congr fun k hk => ?_
  have hget : f.function.captures[k]? = some f.function.captures[k] := by simp [hk]
  simp only [capturedBack, List.getElem?_map, hget, Option.map_some, Option.getD_some, Function.comp, List.getD_eq_getElem?_getD, decide_eq_true_eq, Context.var]

/-- When a function returns, everything that its caller knows is still true. The result has an owner, and what was lent is there, to be given back. -/
theorem leave_sound {f : Context} (hf : Good f) {given' : Nat → Nat} {m₁ : Mem} {s₁ : State}
    {out : List (Place × Home)} (hI : Inv (c.lending (out.map (·.2))) given' m₁ s₁) (hthere : ∀ d ∈ out, There c m₁ s₁ d.1 d.2)
    (h : Inv ((c.lending (out.map (·.2))).called f s₁ m₁) extra m s) {v : V} (hv : m.loc f.function.result = some v)
    (hrest : ∀ id ∈ s.live, id = f.function.result ∨ f.isOwner id = false) (hmut : f.function.signature.givesMut = false) :
    Inv (c.lending (out.map (·.2))) (fun a => extra a + occ a v + (ownersAll a (f.back m) + ownersAll a (f.othersBack m))) (m.leave f) s₁ ∧
      (∀ d ∈ out, There c (m.leave f) s₁ d.1 d.2) ∧ (∀ w, some w ∈ f.back m → w.whole = true) ∧
      (∀ i : Nat, i < f.function.signature.params.length → (f.var i).kind = .pointer → ∃ w, (f.back m)[i]? = some (some w)) ∧
      ∀ w ∈ f.othersBack m, ∃ u, w = some u ∧ u.whole = true := by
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
    fun d hin => ?_, ?_, ?_, ?_⟩
  · have h₁ := h.counts.count a
    rw [owners_moved (c := c.lending (out.map (·.2))) hmoved rfl rfl] at h₁
    have hparams := hf.params.1
    have h₂ : sum f.width (ownersIn ((c.lending (out.map (·.2))).called f s₁ m₁) m a) =
        occ a v + (ownersAll a (f.back m) + ownersAll a (f.othersBack m)) := by
      rw [othersBack_sum, ← sum_captures (xs := capturedBack f m a) (n := f.width) hf.captures.1 (by simp [capturedBack]) fun i hi => (hf.captures.2 i hi).2.1]
      rw [show ownersAll a (f.back m) = ((f.back m).map fun v => (v.map (occ a)).getD 0).sum from rfl]
      rw [← sum_list ((f.back m).map fun v => (v.map (occ a)).getD 0) (n := f.width) (by simp [Context.back]; omega)]
      rw [show occ a v = sum f.width (fun i => if i = f.function.result then occ a v else 0) by rw [sum_one hresult fun j _ hne => by simp [hne]]; simp]
      rw [← sum_add (h := fun i => if i ∈ f.function.captures then ((capturedBack f m a)[f.function.captures.idxOf i]?).getD 0 else 0) (n := f.width) (fun i _ => rfl)]
      refine sum_add fun i hi => ?_
      -- The result, something that comes back, or nothing.
      have hfirst : (((f.back m).map fun v => (v.map (occ a)).getD 0)[i]?).getD 0 =
          if i < f.function.signature.params.length ∧ (f.var i).kind = .pointer then ((m.loc i).map (occ a)).getD 0 else 0 := by
        by_cases hlt : i < f.function.signature.params.length
        · simp only [Context.back, List.map_map, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some, Function.comp, hlt, true_and]
          split <;> rfl
        · rw [List.getElem?_eq_none (by simp [Context.back]; omega), if_neg fun h => hlt h.1]; rfl
      have hsecond : (if i ∈ f.function.captures then ((capturedBack f m a)[f.function.captures.idxOf i]?).getD 0 else 0) =
          if i ∈ f.function.captures ∧ (f.var i).kind = .pointer then ((m.loc i).map (occ a)).getD 0 else 0 := by
        by_cases hc : i ∈ f.function.captures
        · have hidx := List.idxOf_lt_length_of_mem hc
          have hat : f.function.captures[f.function.captures.idxOf i]? = some i := at_idxOf hc
          simp only [hc, if_true, true_and, capturedBack, List.getElem?_map, hat, Option.map_some, Option.getD_some]
        · simp [hc]
      dsimp only
      rw [hfirst, hsecond]
      by_cases hr : i = f.function.result
      · subst hr
        have hno : ¬ (f.var f.function.result).kind = .pointer := by rw [hk]; nofun
        simp only [hno, and_false, if_false, if_true, Nat.add_zero]
        unfold ownersIn
        rw [if_pos (Ctx.isRoot_own (c := (c.lending (out.map (·.2))).called f s₁ m₁) hresult (by show (f.var _).kind ≠ _; rw [hk]; nofun)), hv]; rfl
      · simp only [if_neg hr, Nat.zero_add]
        by_cases hp : (f.var i).kind = .pointer
        · obtain ⟨w, hw⟩ := h.pointers i hi hp
          unfold ownersIn
          rw [if_pos (Ctx.isRoot_own (c := (c.lending (out.map (·.2))).called f s₁ m₁) hi (by show (f.var i).kind ≠ _; rw [hp]; nofun)), hw]
          simp only [hp, and_true]
          by_cases hc : i ∈ f.function.captures
          · have := (hf.captures.2 i hc).1
            rw [if_neg (by omega), if_pos hc]; simp
          · rw [if_pos ((hf.pointers i hi hp).resolve_right hc), if_neg hc]; simp
        · simp only [hp, and_false, if_false]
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
  · intro w hw
    obtain ⟨i, hi, hw⟩ := List.mem_map.mp hw
    split at hw
    · rename_i hp
      have hp : (f.var i).kind = .pointer := hp
      exact own_whole h hsimple (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hf.params.1) (by show (f.var i).kind ≠ _; rw [hp]; nofun) hw
    · cases hw
  · intro i hi hp
    obtain ⟨w, hw⟩ := h.pointers i (Nat.lt_of_lt_of_le hi hf.params.1) hp
    exact ⟨w, by simp [Context.back, hi, hp, hw]⟩
  · intro w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hk, hp⟩ := List.mem_filter.mp hk
    have hk := List.mem_range.mp hk
    have hp : (f.var (f.function.captures.getD k 0)).kind = .pointer := by simpa [Context.var] using hp
    have hin : f.function.captures.getD k 0 ∈ f.function.captures := by simp [List.getD_eq_getElem?_getD, hk]
    have hlt := (hf.captures.2 _ hin).2.1
    obtain ⟨u, hu⟩ := h.pointers _ hlt hp
    exact ⟨u, hu, own_whole h hsimple hlt (by show (f.var _).kind ≠ _; rw [hp]; nofun) hu⟩

/-! ## Functions as values -/

theorem field_of_toList {v w : V} {k : Nat} (h : v.toList[k]? = some w) : v.field k = some w := by
  induction v generalizing k with
  | num | tag | code | lent | ref | nil => simp [toList] at h
  | cons x t _ ih =>
    cases k with
    | zero => simpa [toList, field] using h
    | succ k => simp only [toList, List.getElem?_cons_succ] at h; exact ih h

/-- Where a function has what it has captured. -/
def capturedAt (place : Place) (isInline : Bool) (k : Nat) : Place :=
  ⟨place.root, place.path ++ if isInline then [.value 0 k] else [.inside, .field (k + 1)]⟩

/-- What a function value has captured is lent whenever the value is. -/
theorem code_sound (hI : Inv c extra m s₀) (hs : Simple c) {place : Place} {x : Nat} {p : List Step} (hfit : Fits anyIndex place.path p)
    (hu : Usable s₀ x) {v : V} (hv : Holds m x p v) (hthere : ∀ a, 0 < occ a v → ∃ o, m.heap a = some o) (hwhole : v.whole = true)
    (hnot : ∀ q ∈ s.alone, place.contains q = false) :
    (∀ e, m.code v = .error e → e ≠ .memory) ∧ ∀ symbol captured, m.code v = .ok (symbol, captured) →
      ∀ (k : Nat) w, captured[k]? = some w → w.whole = true ∧ ∃ q, Fits anyIndex (capturedAt place v.isInline k).path q ∧ Holds m x q w ∧
        ∀ known ∈ s.alone, (capturedAt place v.isInline k).contains known = false := by
  have hknown : ∀ {t : List Step} (known : Place), known ∈ s.alone → Place.contains ⟨place.root, place.path ++ t⟩ known = false := by
    intro t known hin
    cases hcon : Place.contains ⟨place.root, place.path ++ t⟩ known with
    | false => rfl
    | true => have := contains_start hcon; rw [show (⟨place.root, place.path⟩ : Place) = place from rfl, hnot _ hin] at this; cases this
  cases v with
  | num | tag | nil => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
  | lent => simp [whole] at hwhole
  | code symbol => exact ⟨fun e h => (by cases h), fun _ _ h => by cases h; exact fun k w h => by simp at h⟩
  | cons first captured₀ =>
    cases first with
    | num | tag | lent | ref | nil | cons => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
    | code symbol =>
      refine ⟨fun e h => (by cases h), fun _ captured h k w hk => ?_⟩
      cases h
      have hf : (V.cons (.code symbol) captured₀).field (k + 1) = some w := by simp [V.field, field_of_toList hk]
      obtain ⟨l, h₁, h₂⟩ := hv
      refine ⟨get_whole (path := [k + 1]) hwhole (by simp [V.get, hf]), p ++ [.field (k + 1)], hfit.append (.value .nil), ⟨⟨l.base, l.path ++ [k + 1]⟩, ?_, ?_⟩, hknown⟩
      · rw [follow_append, h₁]; rfl
      · obtain ⟨y, hy, hg⟩ := at_ok h₂
        exact at_of hy (by rw [get_append, hg]; simp [V.get, hf])
  | ref a =>
    obtain ⟨o, ho⟩ := hthere a (by simp [occ])
    obtain ⟨count, val⟩ := o
    simp only [Mem.code, ho]
    cases val with
    | num | tag | code | lent | ref | nil => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
    | cons first captured₀ =>
      cases first with
      | num | tag | lent | ref | nil | cons => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
      | code symbol =>
        refine ⟨fun e h => (by cases h), fun _ captured h k w hk => ?_⟩
        cases h
        have hfield : m.at? ⟨.obj a, [k + 1]⟩ = .ok w :=
          at_of (w := .cons (.code symbol) captured₀) (by simp [Mem.content, ho]) (by simp [V.get, field, field_of_toList hk])
        obtain ⟨l, h₁, h₂⟩ := hv
        have hfollow : m.follow false ⟨.var x, []⟩ (p ++ [.inside, .field (k + 1)]) = .ok ⟨.obj a, [k + 1]⟩ := by
          rw [follow_append, h₁]
          simp [Except.bind, Mem.follow, bind, h₂, pure, Except.pure]
        have hfit' : Fits anyIndex (place.path ++ [.inside, .field (k + 1)]) (p ++ [.inside, .field (k + 1)]) := hfit.append (.inside (.field .nil))
        refine ⟨?_, p ++ [.inside, .field (k + 1)], by simpa [capturedAt, V.isInline] using hfit', ⟨_, hfollow, hfield⟩, by simpa [capturedAt, V.isInline] using fun known h => hknown known h⟩
        have hfine : Fine m (.obj a) := by
          obtain ⟨y, hy, hoy⟩ := hI.fine hu
          exact follow_fine hI.counts (loc := ⟨.var x, []⟩) ⟨y, hy, hoy⟩ _ _ hfollow
        obtain ⟨_, huse⟩ := use_sound hI hu (hs.free x _) hfit' hfollow hfine
        cases hw : w.whole with
        | true => rfl
        | false =>
          exfalso
          have := (use_sound hI hu (hs.free x _) hfit' hfollow hfine).1 .memory (by simp only [Mem.use, hfield, bind, Except.bind, hw]; rfl)
          exact this rfl

/-- The places that are lent have nothing yet, so it does not matter that they come later. -/
theorem args_append (args : List Arg) (n : Nat → Int) (places : List Place) :
    m.args c n (args ++ places.map .mut) = (m.args c n args >>= fun r => pure (r.1, r.2 ++ places.map fun _ => .num 0)) := by
  induction args generalizing m n with
  | nil =>
    simp only [List.nil_append, Mem.args, bind, Except.bind, pure, Except.pure]
    induction places generalizing n with
    | nil => rfl
    | cons place places ih => simp only [List.map_cons, Mem.args, bind, Except.bind, pure, Except.pure, ih]
  | cons arg args ih =>
    have step : ∀ r : Run (Mem × V), (r >>= fun x => x.1.args c (fun i => n (i + 1)) (args ++ places.map .mut) >>= fun y => pure (y.1, x.2 :: y.2)) =
        ((r >>= fun x => x.1.args c (fun i => n (i + 1)) args >>= fun y => pure (y.1, x.2 :: y.2)) >>= fun r => pure (r.1, r.2 ++ places.map fun _ => .num 0)) := by
      intro r
      cases r with
      | error => rfl
      | ok x =>
        simp only [bind, Except.bind, ih]
        cases x.1.args c (fun i => n (i + 1)) args <;> rfl
    cases arg with
    | own o => exact step (m.operand c (n 0) o)
    | borrow b => cases b with
      | const k ty => exact step (pure (m, .num (n 0)))
      | read place =>
        have := step (do pure (m, ← m.read c place))
        simp only [List.cons_append, Mem.args, bind, Except.bind] at this ⊢
        cases hr : m.read c place with
        | error e => rfl
        | ok v => simpa only [hr, pure, Except.pure] using this
    | «mut» | lend => exact step (pure (m, .num 0))

theorem given_mut (a : Nat) (places : List Place) : (given a (places.map .mut) (places.map fun _ => .num 0)).sum = 0 := by
  induction places with
  | nil => rfl
  | cons place places ih => simpa [given, occ] using ih

theorem given_append (a : Nat) {args more : List Arg} {vs ws : List V} (h : vs.length = args.length) :
    given a (args ++ more) (vs ++ ws) = given a args vs ++ given a more ws := by
  simp only [given]; exact List.zipWith_append h.symm

/-- Everything before a call: the arguments, and then what is lent. -/
theorem pass_sound (hs : Simple c) {args all : List Arg} (n : Nat → Int) {read others : List Place} (he : ∀ e, m.args c n args = .error e → e ≠ .memory)
    (hok : ∀ m' vs, m.args c n args = .ok (m', vs) → ArgsSound c extra m m' s s' args read vs) (hall : all = args ++ others.map .mut)
    (hplaces : ∀ place, Arg.mut place ∈ all → CanLend c s' place ∧ Shut c s' place ∧ ∀ id, place.root = some id → (c.var id).kind ≠ .borrowed)
    (hpairs : (all.filterMap (·.mut?)).Pairwise fun a b => a.overlaps b = false)
    (hapart : ∀ place ∈ read, ∀ d, Arg.mut d ∈ all → d.overlaps place = false) :
    (∀ e, m.pass c n all = .error e → e ≠ .memory) ∧ ∀ m' vs homes, m.pass c n all = .ok (m', vs, homes) →
      ∃ out, Passed c extra m' s' all read vs out ∧ out.map (·.2) = homes.filterMap id ∧ homes.length = all.length ∧
        (∀ (i : Nat) home, homes[i]? = some (some home) → ∃ place, all[i]? = some (.mut place)) ∧ m'.pending = m.pending ∧ Less s s' ∧
        (∀ d ∈ out, Arg.mut d.1 ∈ all) ∧
        ∀ other x q w, other.root = some x → (∀ d, Arg.mut d ∈ all → d.overlaps other = false) → Fits anyIndex other.path q → Usable s' x → Holds m x q w → Holds m' x q w := by
  have hrun : m.args c n all = (m.args c n args >>= fun r => pure (r.1, r.2 ++ others.map fun _ => .num 0)) := by rw [hall]; exact args_append _ _ _
  simp only [Mem.pass, bind, Except.bind, hrun]
  cases ha : m.args c n args with
  | error e => exact ⟨fun e' h' => (by cases h'; exact he e ha), fun _ _ _ h' => by cases h'⟩
  | ok r =>
    obtain ⟨m₁, vs₀⟩ := r
    have hargs := hok m₁ vs₀ ha
    simp only [pure, Except.pure]
    -- The others are only placeholders.
    generalize hvs : (vs₀ ++ others.map fun _ => V.num 0) = vs₁
    have hlength : vs₁.length = all.length := by rw [← hvs, hall]; simp [hargs.length]
    have hinv : Inv c (fun a => extra a + (given a all vs₁).sum) m₁ s' := by
      have e : (fun a => extra a + (given a all vs₁).sum) = fun a => extra a + (given a args vs₀).sum := by
        funext a; rw [hall, ← hvs, given_append a hargs.length, List.sum_append_nat, given_mut]; rfl
      rw [e]; exact hargs.inv
    have hzip : ∀ {arg v}, (arg, v) ∈ all.zip vs₁ → (arg, v) ∈ args.zip vs₀ ∨ (∃ place, arg = .mut place) ∧ v = .num 0 := by
      intro arg v hin
      rw [hall, ← hvs, List.zip_append hargs.length.symm] at hin
      refine (List.mem_append.mp hin).imp (fun h => h) fun h => ?_
      obtain ⟨h₁, h₂⟩ := List.of_mem_zip h
      obtain ⟨place, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₂
      exact ⟨⟨place, rfl⟩, rfl⟩
    have hwhole₁ : ∀ v ∈ vs₁, v.whole = true := by
      intro v hv
      rw [← hvs] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hargs.whole v hv
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl
    obtain ⟨he', hok'⟩ := lend_sound (c := c) (done := []) hlength
      (by exact ⟨hinv.toInv₀.owning _, fun l hl => by
            obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := hinv.holes l hl
            exact ⟨r, p, hh.imp (fun h => absurd h (hs.none r p)) fun h => h, h₁, h₂, h₃⟩⟩)
      (fun _ h => by simp at h)
      (fun place hp => ⟨(hplaces place hp).1, (hplaces place hp).2.1, (hplaces place hp).2.2, fun _ h => by simp at h⟩) hpairs
    refine ⟨he', fun m' vs' homes hl => ?_⟩
    obtain ⟨out, o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈, o₉⟩ := hok' m' vs' homes hl
    simp only [List.append_nil] at o₃ o₄
    have places : ∀ d ∈ out, Arg.mut d.1 ∈ all := by
      intro d hd
      have : d.1 ∈ all.filterMap (·.mut?) := by rw [← o₁]; exact List.mem_map.mpr ⟨d, hd, rfl⟩
      obtain ⟨arg, h₁, h₂⟩ := List.mem_filterMap.mp this
      cases arg <;> cases h₂; exact h₁
    have lentMore : ∀ {v}, LentAs m₁ s' read v → LentAs m' s' read v := by
      rintro v (h0 | ⟨place, hpl, x, p, hroot, hfit, hh, hnot⟩)
      · exact .inl h0
      · exact .inr ⟨place, hpl, x, p, hroot, hfit, fun hu => o₉ place x p v hroot hfit hu (fun a ha => hapart place hpl a ha) (hh hu), hnot⟩
    have hsum : ∀ a, (given a all vs').sum = (given a all vs₁).sum + (lentOwners a all vs').sum := by
      intro a
      have l₁ : (given a all vs').length = all.length := by simp [given, o₆]
      have l₂ : (given a all vs₁).length = all.length := by simp [given, hlength]
      have l₃ : (lentOwners a all vs').length = all.length := by simp [lentOwners, o₆]
      rw [← sum_list _ (n := all.length) (Nat.le_of_eq l₁), ← sum_list _ (n := all.length) (Nat.le_of_eq l₂), ← sum_list _ (n := all.length) (Nat.le_of_eq l₃)]
      refine sum_add fun i hi => ?_
      have harg : all[i]? = some all[i] := by simp [hi]
      obtain ⟨v, v', home, h₁, h₂, _, h₃⟩ := o₈ i _ harg
      simp only [given, lentOwners, List.getElem?_zipWith, harg, h₁, h₂]
      rcases h₃ with ⟨⟨place, hm⟩, _⟩ | ⟨hm, rfl, _⟩
      · -- Its value was only a placeholder before.
        have hzero : occ a v = 0 := by
          have hin : (all[i], v) ∈ all.zip vs₁ := List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨harg, h₁⟩⟩
          rw [hm] at hin
          rcases hzip hin with h | ⟨_, rfl⟩
          · exact hargs.nothing place v h a
          · rfl
        rw [hm]; simp [hzero]
      · cases hx : all[i] with
        | own | borrow | lend => simp
        | «mut» place => exact absurd hx (hm place)
    refine ⟨out, ⟨?_, o₄, by rw [o₁]; exact hpairs, fun place hpl d hd => hapart place hpl d.1 (places d hd), o₆, ?_, ?_⟩,
      o₂, o₇, fun i home hi => ?_, by rw [o₅, hargs.pending], hargs.less, places, ?_⟩
    · have e : (fun a => extra a + (given a all vs').sum) = fun a => extra a + (given a all vs₁).sum + (lentOwners a all vs').sum := by
        funext a; rw [hsum]; omega
      rw [e]; exact o₃
    · intro arg v hv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.mp hi
      obtain ⟨v₀, v', home, h₃, h₄, _, h₆⟩ := o₈ i arg h₁
      rw [h₂] at h₄; cases h₄
      rcases h₆ with ⟨⟨place, rfl⟩, _⟩ | ⟨hm, rfl, _⟩
      · exact .inl nofun
      · rcases hzip (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨h₁, h₃⟩⟩) with h | ⟨⟨place, rfl⟩, _⟩
        · exact (hargs.lent arg v h).imp (fun h => h) lentMore
        · exact .inl nofun
    · intro v hv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      have hlt : i < all.length := by rw [← o₆]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨v₀, v', home, h₃, h₄, _, h₆⟩ := o₈ i all[i] (by simp [hlt])
      rw [hi] at h₄; cases h₄
      rcases h₆ with ⟨_, h, _⟩ | ⟨_, rfl, _⟩
      · exact h
      · exact hwhole₁ v (List.mem_of_getElem? h₃)
    · have hlt : i < all.length := by rw [← o₇]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨_, _, home', _, _, h₅, h₆⟩ := o₈ i all[i] (by simp [hlt])
      rw [hi] at h₅; cases h₅
      rcases h₆ with ⟨⟨place, hm⟩, _⟩ | ⟨_, _, h⟩
      · exact ⟨place, by simp [hlt, hm]⟩
      · cases h
    · intro other x q w hroot hd hfit hu hh
      exact o₉ other x q w hroot hfit hu (fun a ha => hd a ha) (hargs.keeps x q w hu hh)

/-! ## Functions that the proof is not about -/

/-- Whoever keeps its promise changes nothing that others know. -/
theorem promise_sound {owns : Nat → Bool} {args : List Arg} {vs : List V} {read : List Place} {v : V} {m₁ : Mem} {s₁ : State}
    {out : List (Place × Home)} {back : List (Option V)}
    (howns : ∀ i, owns i = true ↔ c.isRoot i) (hpassed : Passed c extra m₁ s₁ args read vs out)
    (hread : ∀ p ∈ read, ∃ x, p.root = some x ∧ Usable s₁ x) (hpend : m₁.pending = [])
    (hp : Promise owns args vs m₁ m' v back) :
    Inv (c.lending (out.map (·.2))) (fun a => extra a + occ a v + ownersAll a back) m' s₁ ∧ (∀ d ∈ out, There c m' s₁ d.1 d.2) := by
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
    fun d hin => ?_⟩
  · have h₁ := hI.counts.count a
    have h₂ := hp.counts a
    unfold owners at h₁ ⊢
    have h₃ : ownersIn (c.lending (out.map (·.2))) m' a = ownersIn (c.lending (out.map (·.2))) m₁ a := by funext i; simp [ownersIn, loc]
    have h₄ : (backs a args back).sum = ownersAll a back := by
      unfold ownersAll
      congr 1
      refine List.ext_getElem? fun i => ?_
      simp only [backs, List.getElem?_zipWith, List.getElem?_map]
      by_cases hi : i < args.length
      · have hr := hp.returned i args[i] (by simp [hi])
        rw [show args[i]? = some args[i] by simp [hi]]
        cases hx : args[i] with
        | own | borrow => rw [hx] at hr; dsimp only at hr; rw [hr]; rfl
        | «mut» | lend => rw [hx] at hr; obtain ⟨w, hw, _⟩ := hr; rw [hw]; rfl
      · rw [List.getElem?_eq_none (l := args) (by omega), List.getElem?_eq_none (l := back) (by rw [hp.length]; omega)]; rfl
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

end Mir
