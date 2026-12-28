import Mir.Unique
import Mir.Program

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
          | num | tag | code | nil | cons => cases hf'
      | value | part | element => cases hf'
  obtain ⟨l'', h₄, h₅⟩ := key q [] l' hf' hw
  exact ⟨l'', by rw [follow_append, hf]; simpa using h₄, h₅⟩

theorem gone_spec {id x : Nat} (h : Usable (gone c s id) x) : x ≠ id := by
  have := (List.mem_filter.mp h.1).2
  simpa using this

/-- What a variable has stays where it is, if it can still be used after an operand was given away. -/
theorem operand_keeps (h : Inv c extra m s) (hs : Simple c) {o : Operand} (hp : o.isSimple = true) {n : Int} {ty : Nat} {loans : Loans}
    (hc : Mir.operand c s o = .ok (s', ty, loans)) {v : V} (hm : m.operand c n o = .ok (m', v)) :
    (∀ x p w, Usable s' x → Holds m x p w → Holds m' x p w) ∧ (∀ q ∈ s'.alone, q ∈ s.alone) ∧ ∀ x, Usable s' x → Usable s x := by
  cases o with
  | const k kty =>
    obtain ⟨t, _, h₂⟩ := ok_bind hc
    have := ok_pure h₂; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    cases hm
    exact ⟨fun _ _ _ _ h => h, fun _ h => h, fun _ h => h⟩
  | move id =>
    simp only [Mir.operand] at hc
    obtain ⟨t, h₁, h₂⟩ := ok_bind hc
    obtain ⟨_, h₃⟩ := ok_if h₂
    have := ok_pure h₃; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    refine ⟨fun x p w hu hh => ?_, fun q hq => (touch_spec (c := c) s ⟨some id, []⟩ .write).1.alone q (of_filter hq), fun x hu => ?_⟩
    have hx := gone_spec hu
    simp only [Mem.operand] at hm
    split at hm
    · cases hm
      refine hh.keep (· ≠ .var id) ?_ (fun _ _ _ _ => by simp) (by simpa using hx)
      intro base w hb hw
      cases base with
      | var j => have : j ≠ id := by simpa using hb
                 simpa [Mem.content, Mem.setLoc, this] using hw
      | obj b => exact hw
    · cases hm
    · have hx := gone_spec hu
      exact (touch_spec (c := c) s ⟨some id, []⟩ .write).1.usable x
        ⟨of_filter hu.1, fun h' => hu.2 (List.mem_filter.mpr ⟨h', by simpa using hx⟩)⟩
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
        · obtain ⟨m₁, hm₁, hcontent, _⟩ := retain_effect (Counts.there_refs (hv u hr).2) h.counts.fresh
          rw [hm₁] at hm
          cases hm
          exact hh.more fun base v hb => by rw [hcontent]; exact hb
        · cases hb : bitsOnly u with
          | error e' => rw [hb] at hm; cases hm
          | ok _ => rw [hb] at hm; cases hm; exact hh
    · split at h₂
      · have := ok_pure h₂; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, _⟩ := this
        exact ⟨hw.alone, hw.usable⟩
      · obtain ⟨_, h₃⟩ := ok_if h₂
        have := ok_pure h₃; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, _⟩ := this
        exact ⟨fun q hq => hw.alone q (of_filter hq), hw.usable⟩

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
  alone : ∀ q ∈ s'.alone, q ∈ s.alone
  usable : ∀ x, Usable s' x → Usable s x
  kinds : ∀ (i : Nat) param, params[i]? = some param → ∃ v, vs[i]? = some v ∧
    (param.kind = .owned ∧ (∀ a, (given a args vs)[i]? = some (occ a v)) ∧ (∃ o, args[i]? = some (.own o)) ∨
     param.kind = .borrowed ∧ (∀ a, (given a args vs)[i]? = some 0) ∧ LentAs m' s' read v ∧ ∃ b, args[i]? = some (.borrow b))
  /-- The same, for those who do not know the parameters. -/
  lent : ∀ arg v, (arg, v) ∈ args.zip vs → (∃ o, arg = .own o) ∨ LentAs m' s' read v
  params : params.length = args.length

theorem LentAs.more {read read' : List Place} {v : V} (h : LentAs m s read v) (hk : ∀ x p w, Usable s' x → Holds m x p w → Holds m' x p w)
    (hu : ∀ x, Usable s' x → Usable s x) (ha : ∀ q ∈ s'.alone, q ∈ s.alone) (hr : ∀ p ∈ read, p ∈ read') : LentAs m' s' read' v := by
  rcases h with h | ⟨place, h₁, x, p, h₂, h₃, h₄, h₅⟩
  · exact .inl h
  · exact .inr ⟨place, hr _ h₁, x, p, h₂, h₃, fun h => hk _ _ _ h (h₄ (hu x h)), fun q hq => h₅ q (ha q hq)⟩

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
      exact ⟨by simpa [given] using h, rfl, rfl, fun _ _ _ _ h => h, fun _ h => h, fun _ h => h, fun i param hi => by simp at hi, fun _ _ h => by simp at h, rfl⟩
  | cons arg args ih =>
    cases params with
    | nil => cases hc
    | cons param params =>
      simp only [List.all_cons, Bool.and_eq_true] at hp
      -- How the first one goes together with the others.
      have together : ∀ {m₁ s₁ v changed' read'} (_ : Inv c (fun a => extra a + (given a [arg] [v]).sum) m₁ s₁) (_ : m₁.pending = m.pending)
          (_ : ∀ x p w, Usable s₁ x → Holds m x p w → Holds m₁ x p w) (_ : ∀ q ∈ s₁.alone, q ∈ s.alone) (_ : ∀ x, Usable s₁ x → Usable s x)
          (_ : param.kind = .owned ∧ (∃ o, arg = .own o) ∨ param.kind = .borrowed ∧ (∀ a, given a [arg] [v] = [0]) ∧ LentAs m₁ s₁ read v ∧ ∃ b, arg = .borrow b)
          (_ : ∀ p ∈ read', p ∈ read) (_ : Mir.arguments c s₁ args params = .ok (s', changed', read')),
          (∀ e, (m₁.args c (fun i => n (i + 1)) args >>= fun r => pure (r.1, v :: r.2)) = .error e → e ≠ .memory) ∧
          ∀ m' vs, (m₁.args c (fun i => n (i + 1)) args >>= fun r => pure (r.1, v :: r.2)) = .ok (m', vs) →
            ArgsSound c extra m m' s s' (arg :: args) (param :: params) read vs := by
        intro m₁ s₁ v changed' read' hI hpend hkeeps halone husable hkind hread hrest
        obtain ⟨he, hok⟩ := ih hI (by simpa using hp.2) (fun i => n (i + 1)) hrest
        cases ha : m₁.args c (fun i => n (i + 1)) args with
        | error e => exact ⟨fun e' h' => (by cases h'; exact he e ha), fun _ _ h' => by cases h'⟩
        | ok r =>
          obtain ⟨m₂, vs⟩ := r
          have hr := hok m₂ vs ha
          refine ⟨fun e' h' => (by cases h'), fun m' vs' h' => ?_⟩
          cases h'
          have hgiven : ∀ a, given a (arg :: args) (v :: vs) = given a [arg] [v] ++ given a args vs := fun a => by simp [given]
          have lentAs : LentAs m₁ s₁ read v → LentAs m₂ s' read v := fun h => h.more hr.keeps hr.usable hr.alone fun _ h => h
          have lentIn : ∀ {w}, LentAs m₂ s' read' w → LentAs m₂ s' read w :=
            fun h => h.more (fun _ _ _ _ h => h) (fun _ h => h) (fun _ h => h) hread
          refine ⟨?_, by rw [hr.pending, hpend], by simp [hr.length], fun x p w hu hh => hr.keeps x p w hu (hkeeps x p w (hr.usable x hu) hh),
            fun q hq => halone q (hr.alone q hq), fun x hu => husable x (hr.usable x hu), ?_, ?_, by simp [hr.params]⟩
          · have e : (fun a => extra a + (given a (arg :: args) (v :: vs)).sum) = fun a => extra a + (given a [arg] [v]).sum + (given a args vs).sum := by
              funext a; rw [hgiven]; simp; omega
            rw [e]; exact hr.inv
          · intro i param' hi
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
              refine ⟨v, by simp, ?_⟩
              rcases hkind with ⟨h₁, o, rfl⟩ | ⟨h₁, h₂, h₃, b, rfl⟩
              · exact .inl ⟨h₁, fun a => by simp [given], o, rfl⟩
              · exact .inr ⟨h₁, fun a => by rw [hgiven, h₂]; simp, lentAs h₃, b, rfl⟩
            | succ i =>
              simp only [List.getElem?_cons_succ] at hi
              obtain ⟨w, hw, hkinds⟩ := hr.kinds i param' hi
              have shift : ∀ a, (given a (arg :: args) (v :: vs))[i + 1]? = (given a args vs)[i]? := fun a => by simp [given]
              refine ⟨w, by simpa using hw, ?_⟩
              rcases hkinds with ⟨h₁, h₂, o, h₃⟩ | ⟨h₁, h₂, h₃, b, h₄⟩
              · exact .inl ⟨h₁, fun a => by rw [shift]; exact h₂ a, o, by simpa using h₃⟩
              · exact .inr ⟨h₁, fun a => by rw [shift]; exact h₂ a, lentIn h₃, b, by simpa using h₄⟩
          · intro arg' w hw
            simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hw
            rcases hw with ⟨rfl, rfl⟩ | hw
            · rcases hkind with ⟨_, h⟩ | ⟨_, _, h, _⟩
              · exact .inl h
              · exact .inr (lentAs h)
            · exact (hr.lent arg' w hw).imp id lentIn
      cases arg with
      | «mut» place => simp [Arg.isSimple] at hp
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
            obtain ⟨hI, hpend⟩ := hok m₁ v ho
            obtain ⟨k₁, k₂, k₃⟩ := operand_keeps h hs (by simpa [Arg.isSimple] using hp.1) h₁ ho
            exact together (by simpa [given] using hI) hpend k₁ k₂ k₃ (.inl ⟨hk, o, rfl⟩) (fun _ h => h) h₄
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
            exact together (m₁ := m) (v := .num (n 0)) (by simpa [given] using h) rfl (fun _ _ _ _ h => h) (fun _ h => h) (fun _ h => h)
              (.inr ⟨hk, fun a => by simp [given], .inl fun a => rfl, _, rfl⟩) (fun _ h => h) h₃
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
              obtain ⟨⟨p, hfit, hholds⟩, _⟩ := hv v hr
              exact together (m₁ := m) (v := v) (by simpa [given] using h.weaken hw) rfl (fun _ _ _ _ h => h) hw.alone hw.usable
                (.inr ⟨hk, fun a => by simp [given], .inr ⟨place, by simp, id, p, hroot, hfit.any,
                  fun _ => hholds, fun q hq => shared_alone hq⟩, _, rfl⟩) (fun _ h => by simp [h]) h₅
        all_goals first | (cases hc; done) | simp_all

/-- After all arguments, those that were only read can still be read. -/
theorem apart_ok {changed read : List Place} (h : Mir.apart c s changed read = .ok ()) : ∀ p ∈ read, ∃ x, p.root = some x ∧ Usable s x := by
  simp only [Mir.apart] at h
  obtain ⟨_, h⟩ := ok_if h
  obtain ⟨h, _⟩ := ok_if h
  intro p hp
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at h
  have := h p (by simp [hp])
  cases hr : p.root with
  | none => simp [hr] at this
  | some x => exact ⟨x, rfl, by simpa [hr, Usable] using this⟩

/-! ## The variables of others -/

/-- Two memories with the same heap, where the variables of the second start at `w` in the first. -/
structure Moved (w : Nat) (m m' : Mem) : Prop where
  loc : ∀ i, m'.loc (w + i) = m.loc i
  heap : m'.heap = m.heap

def Loc.shift (w : Nat) (l : Loc) : Loc := match l.base with
  | .var i => ⟨.var (w + i), l.path⟩
  | .obj _ => l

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
        | num | tag | code | nil | cons => rfl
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
def Ctx.outside (c : Ctx) (s : State) (m : Mem) : Outer := ⟨c.width + c.outer.count, fun i => decide (c.isRoot i), m, Known c m s⟩

theorem isRoot_outside {f : Context} {w : Nat} (hw : w = f.width) (r : Nat) :
    (Ctx.mk f (c.outside s m)).isRoot (w + r) ↔ c.isRoot r := by
  subst hw
  constructor
  · intro h
    unfold Ctx.isRoot at h
    rw [if_neg (by show ¬ _; simp)] at h
    simpa [Ctx.outside] using h.2
  · intro h
    exact Ctx.isRoot_outer (c := Ctx.mk f (c.outside s m)) (Ctx.isRoot_lt h) (by simpa [Ctx.outside] using h)

theorem owners_moved {f : Context} (h : Moved f.width m m') (hs : m'.size = m.size) (hp : m'.pending = m.pending) (s : State) (m₁ : Mem) (a : Nat) :
    owners (Ctx.mk f (c.outside s m₁)) m' a = sum f.width (ownersIn (Ctx.mk f (c.outside s m₁)) m' a) + owners c m a := by
  unfold owners
  rw [show (Ctx.mk f (c.outside s m₁)).width + (Ctx.mk f (c.outside s m₁)).outer.count = f.width + (c.width + c.outer.count) from rfl, sum_split]
  have h₁ : (fun i => ownersIn (Ctx.mk f (c.outside s m₁)) m' a (f.width + i)) = ownersIn c m a := by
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
  captures : f.function.captures.Nodup ∧ ∀ id ∈ f.function.captures, f.function.signature.params.length ≤ id ∧ id < f.width ∧ (f.var id).kind = .borrowed
  kinds : ∀ id, (f.var id).kind = .owned ∨ (f.var id).kind = .borrowed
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

/-- What is lent belongs to somebody, and has nothing in it that others know to be alone. -/
theorem Inv.source (hI : Inv c extra m s) (hs : Simple c) {place : Place} {x : Nat} (hroot : place.root = some x) (hux : Usable s x) {q₀ : List Step}
    (hfit : Fits anyIndex place.path q₀) {v : V} (hholds : Holds m x q₀ v) (hnot : ∀ q ∈ s.alone, place.contains q = false) :
    (∃ r p, c.isRoot r ∧ simple p ∧ Holds m r p v ∧ ∀ q, Known c m s r q → ¬ p <+: q) ∨ ∀ a, occ a v = 0 := by
  have hx := hI.bound x hux.1
  rcases hs.kinds x with hkx | hkx
  · refine .inl ⟨x, q₀, Ctx.isRoot_own hx hkx, hfit.simple, hholds, fun q hq hpre => ?_⟩
    rcases hq with ⟨known, hin, hr, _, hfit', _⟩ | ⟨hq, _⟩
    · have := contains_of_prefix (p := place) (q := known) (by rw [hroot, hr]) hfit hfit' hpre
      rw [hnot _ hin] at this; cases this
    · omega
  · obtain ⟨w, hw, hc⟩ := hI.borrowed x hux hkx
    cases hc with
    | bits h0 => exact .inr (holds_bits hw h0 hholds)
    | lent r p e₁ e₂ e₃ =>
      refine .inl ⟨r, p ++ q₀, e₁, (e₂.part hfit.simple).simple, e₃.trans hw hholds, fun q hq hpre => ?_⟩
      rcases hq with ⟨_, _, _, hlt, _⟩ | ⟨_, hq⟩
      · have := e₂.outside; omega
      · exact (e₂.part hfit.simple).apart q hq hpre
    | place r path p e₁ e₂ e₃ e₄ e₅ e₆ =>
      refine .inl ⟨r, p ++ q₀, Ctx.isRoot_own e₂ e₃, fun st hst => ?_, e₅.trans hw hholds, fun q hq hpre => ?_⟩
      · exact (List.mem_append.mp hst).elim (e₄.simple st) (hfit.simple st)
      · rcases hq with ⟨known, hin, hr, _, hfit', _⟩ | ⟨hq, _⟩
        · have := contains_of_prefix (p := ⟨some r, path⟩) (q := known) hr.symm e₄ hfit' ((List.prefix_append p q₀).trans hpre)
          rw [e₆ _ hin] at this; cases this
        · omega

/-- When a function starts, the checker is right about its variables. -/
theorem enter_sound {f : Context} (hs : Simple c) (hf : Good f) {args : List Arg} {read : List Place} {vs captured : List V}
    (hargs : ArgsSound c extra m m' s s' args f.function.signature.params read vs)
    (hread : ∀ p ∈ read, ∃ x, p.root = some x ∧ Usable s' x) (hcaptured : captured.length = f.function.captures.length)
    (hlent : ∀ v ∈ captured, LentAs m' s' read v)
    (hbits : ∀ i v, i < f.width → (m'.enter f vs captured).loc i = some v → f.counted (f.var i).ty = false → bitsOnly v = .ok ()) :
    Inv (Ctx.mk f (c.outside s' m')) extra (m'.enter f vs captured) (start f) := by
  have hmoved := enter_moved f m' vs captured
  have hlen : vs.length = f.function.signature.params.length := by rw [hargs.length, hargs.params]
  obtain ⟨hwidth, hparams⟩ := hf.params
  have live : ∀ id, id ∈ (start f).live ↔
      id < f.width ∧ ((id < vs.length ∨ id ∈ f.function.captures) ∨ ((f.type (f.var id).ty).size = 0 ∧ (f.var id).kind = .owned)) := by
    intro id
    have := given_iff (f := f) id
    rw [← hlen] at this
    simp [start, this]
  have loc : ∀ id, id < f.width → (m'.enter f vs captured).loc id =
      if id < vs.length then vs[id]? else if id ∈ f.function.captures then captured[f.function.captures.idxOf id]?
      else if (f.type (f.var id).ty).size = 0 then some .nil else none := by
    intro id hid; exact if_pos hid
  -- The value of a variable, and what kind of argument it was.
  have arg : ∀ id, (id < vs.length ∨ id ∈ f.function.captures) → ∃ v, (m'.enter f vs captured).loc id = some v ∧
      ((f.var id).kind = .owned ∧ (∀ a, (given a args vs)[id]? = some (occ a v)) ∨
       (f.var id).kind = .borrowed ∧ (∀ a, ((given a args vs)[id]?).getD 0 = 0) ∧ LentAs m' s' read v) := by
    intro id hid
    by_cases hv : id < vs.length
    · obtain ⟨v, h₁, h₂⟩ := hargs.kinds id _ (hparams id (by omega))
      refine ⟨v, by rw [loc id (by omega), if_pos hv, h₁], ?_⟩
      rcases h₂ with ⟨h₂, h₃, _⟩ | ⟨h₂, h₃, h₄, _⟩
      · exact .inl ⟨h₂, h₃⟩
      · exact .inr ⟨h₂, fun a => by rw [h₃]; rfl, h₄⟩
    · have hc := hid.resolve_left hv
      obtain ⟨h₁, h₂, h₃⟩ := hf.captures.2 id hc
      have hlt : f.function.captures.idxOf id < captured.length := by rw [hcaptured]; exact List.idxOf_lt_length_of_mem hc
      refine ⟨captured[f.function.captures.idxOf id], by rw [loc id h₂, if_neg hv, if_pos hc, List.getElem?_eq_getElem hlt], .inr ⟨h₃, fun a => ?_, hlent _ (List.getElem_mem hlt)⟩⟩
      rw [List.getElem?_eq_none (by simp [given]; omega)]; rfl
  have own : ∀ {id}, id < f.width → ((Ctx.mk f (c.outside s' m')).isRoot id ↔ (f.var id).kind = .owned) := by
    intro id hid; unfold Ctx.isRoot; rw [if_pos hid]
  have hI := hargs.inv
  refine ⟨⟨hI.counts.fresh, fun a => ?_⟩, fun id hl => ((live id).mp hl).1, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hf => by simp [start] at hf⟩
  · show m'.count a = _
    rw [hI.counts.count, owners_moved hmoved rfl rfl]
    have : sum f.width (ownersIn (Ctx.mk f (c.outside s' m')) (m'.enter f vs captured) a) = (given a args vs).sum := by
      rw [← sum_list (given a args vs) (n := f.width) (by simp [given]; omega)]
      refine sum_congr fun i hi => ?_
      unfold ownersIn
      by_cases hv : i < vs.length ∨ i ∈ f.function.captures
      · obtain ⟨v, hv', h⟩ := arg i hv
        rw [hv']
        rcases h with ⟨hk, h⟩ | ⟨hk, h, _⟩
        · rw [if_pos ((own hi).mpr hk), h]; rfl
        · have hr : ¬ (Ctx.mk f (c.outside s' m')).isRoot i := fun h' => by have := (own hi).mp h'; rw [hk] at this; cases this
          rw [if_neg hr, h]
      · have hv₁ : ¬ i < vs.length := fun h => hv (.inl h)
        rw [loc i hi, if_neg hv₁, if_neg fun h => hv (.inr h), List.getElem?_eq_none (by simp [given]; omega)]
        by_cases hr : (Ctx.mk f (c.outside s' m')).isRoot i
        · rw [if_pos hr]; split <;> rfl
        · rw [if_neg hr]; rfl
    omega
  · intro id hl _
    obtain ⟨h₁, h₂⟩ := (live id).mp hl
    by_cases hv : id < vs.length ∨ id ∈ f.function.captures
    · obtain ⟨v, hv', _⟩ := arg id hv; exact ⟨v, hv'⟩
    · exact ⟨.nil, by rw [loc id h₁, if_neg fun h => hv (.inl h), if_neg fun h => hv (.inr h), if_pos (h₂.resolve_left hv).1]⟩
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
    obtain ⟨v, hv, h⟩ := arg id hl
    refine ⟨v, hv, ?_⟩
    rcases h with ⟨hk', _⟩ | ⟨_, _, h⟩
    · rw [show (f.var id).kind = .borrowed from hk] at hk'; cases hk'
    · rcases h with h0 | ⟨place, hp, x, q₀, hroot, hfit, hholds, hnot⟩
      · exact .bits h0
      · -- It comes from a place of the caller, or from where that has it from.
        obtain ⟨x', hx', hux⟩ := hread place hp
        rw [hroot] at hx'; cases hx'
        obtain ⟨r, p, e₁, e₂, e₃, e₄⟩ | h0 := hI.source hs hroot hux hfit (hholds hux) hnot
        · refine .lent (f.width + r) p ((isRoot_outside rfl r).mpr e₁) ⟨by show f.width ≤ _; omega, e₂, fun q hq' => ?_⟩ (hmoved.holds.mpr e₃)
          have hq' : Known c m' s' (f.width + r - f.width) q := hq'
          rw [Nat.add_sub_cancel_left] at hq'
          exact e₄ q hq'
        · exact .bits h0
  · refine ⟨fun i => hmoved.loc i, fun r p v _ hh => hmoved.holds.mpr hh, fun r p hq => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hI.known hq
    exact ⟨(isRoot_outside rfl r).mpr h₁, h₂, hmoved.sole.mpr h₃⟩
  · intro p hp; simp [start] at hp

theorem leave_moved (f : Context) (m : Mem) : Moved f.width (m.leave f) m := ⟨fun _ => rfl, rfl⟩

/-- When a function returns, its other variables have nothing that is counted. -/
theorem Inv.rest (h : Inv c extra m s) {r : Nat} (hrest : ∀ id ∈ s.live, id = r ∨ c.isOwner id = false) {j : Nat} (hj : j < c.width) (hne : j ≠ r)
    (a : Nat) : ownersIn c m a j = 0 := by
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
        have ho : c.isOwner j = true := by simp [Context.isOwner, hr, hc]
        by_cases hlive : j ∈ s.live
        · rcases hrest j hlive with h' | h'
          · exact absurd h' hne
          · rw [ho] at h'; cases h'
        · have := h.dead j hj ho hlive
          rw [hl] at this; cases this
  · rfl

/-- When a function returns, everything that its caller knows is still true, and the result has an owner. -/
theorem leave_sound {f : Context} (hs : Simple c) (hf : Good f) {given' : Nat → Nat} {m₁ : Mem} {s₁ : State} (hI : Inv c given' m₁ s₁)
    (h : Inv (Ctx.mk f (c.outside s₁ m₁)) extra m s) {v : V} (hv : m.loc f.function.result = some v)
    (hrest : ∀ id ∈ s.live, id = f.function.result ∨ f.isOwner id = false) (hmut : f.function.signature.givesMut = false) :
    Inv c (fun a => extra a + occ a v) (m.leave f) s₁ := by
  have hmoved := leave_moved f m
  have hfits := hf.fits
  simp only [Function.fits, hmut, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hfits
  have hresult : f.function.result < f.width := hfits.1.1.1.2
  have hk : (f.var f.function.result).kind = .owned := hfits.2
  have loc : ∀ i, (m.leave f).loc i = m₁.loc i := fun i => h.around.loc i
  have holds : ∀ {r p w}, c.isRoot r → Holds m₁ r p w → Holds (m.leave f) r p w :=
    fun hr hh => hmoved.holds.mp (h.around.holds _ _ _ ((isRoot_outside rfl _).mpr hr) hh)
  have known : ∀ {i p}, Known c m₁ s₁ i p → Sole (m.leave f) i p := fun hq => hmoved.sole.mp (h.around.alone _ _ hq).2.2
  refine ⟨⟨h.counts.fresh, fun a => ?_⟩, hI.bound, fun id hl hk => by rw [loc]; exact hI.owned id hl hk,
    fun id hb ho hl => by rw [loc]; exact hI.dead id hb ho hl, fun id v hl hc hv => hI.bits id v hl hc (by rw [← loc]; exact hv), ?_, ?_, ?_,
    hI.casesKeep hs (fun _ h => h) (fun _ h => h) (fun _ _ j _ => loc j) (fun i _ _ => loc i) fun _ _ _ _ _ _ hfrom => holds hfrom.root⟩
  · have h₁ := h.counts.count a
    rw [owners_moved hmoved rfl rfl] at h₁
    have h₂ : sum f.width (ownersIn (Ctx.mk f (c.outside s₁ m₁)) m a) = occ a v := by
      rw [sum_one hresult fun j hj hne => h.rest hrest hj hne a]
      unfold ownersIn
      rw [if_pos (Ctx.isRoot_own (c := Ctx.mk f (c.outside s₁ m₁)) hresult hk), hv]; rfl
    have : (m.leave f).count a = m.count a := rfl
    omega
  · intro id hu hk
    obtain ⟨w, hw, hc⟩ := hI.borrowed id hu hk
    refine ⟨w, by rw [loc]; exact hw, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (holds h₁ h₃)
    | place r path p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r path p h₁ h₂ h₃ h₄ (holds (Ctx.isRoot_own h₂ h₃) h₅) h₆
  · refine ⟨fun i => by rw [loc]; exact hI.around.loc i, fun r p w hr hh => holds hr (hI.around.holds r p w hr hh), fun r p hq => ?_⟩
    obtain ⟨h₁, h₂, _⟩ := hI.around.alone r p hq
    exact ⟨h₁, h₂, known (.inr ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩)⟩
  · intro q hq
    obtain ⟨i, p, hi, h₁, h₂, h₃, h₄⟩ := hI.alone q hq
    exact ⟨i, p, hi, h₁, h₂, h₃.still fun j _ _ => loc j, known (.inl ⟨q, hq, hi, h₁, h₃, h₄⟩)⟩

/-! ## Functions as values -/

/-- It does not matter which signature says how the arguments are passed. -/
theorem ArgsSound.other {args : List Arg} {params : List Param} {read read' : List Place} {vs : List V} (h : ArgsSound c extra m m' s s' args params read vs)
    {signature : Signature} (hfits : signature.fits args = true) (hr : ∀ p ∈ read, p ∈ read') : ArgsSound c extra m m' s s' args signature.params read' vs := by
  simp only [Signature.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfits
  have lentIn : ∀ {w}, LentAs m' s' read w → LentAs m' s' read' w := fun h => h.more (fun _ _ _ _ h => h) (fun _ h => h) (fun _ h => h) hr
  refine ⟨h.inv, h.pending, h.length, h.keeps, h.alone, h.usable, fun i param hi => ?_, fun arg v hv => (h.lent arg v hv).imp id lentIn, hfits.1.2⟩
  have hlt : i < params.length := by
    have : i < signature.params.length := (List.getElem?_eq_some_iff.mp hi).1
    rw [h.params, ← hfits.1.2]; exact this
  obtain ⟨v, h₁, h₂⟩ := h.kinds i params[i] (by simp [hlt])
  have fits : ∀ arg, args[i]? = some arg → (param, arg) ∈ signature.params.zip args := by
    intro arg ha
    rw [List.mem_iff_getElem?]
    exact ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨hi, ha⟩⟩
  refine ⟨v, h₁, ?_⟩
  rcases h₂ with ⟨_, h₃, o, h₄⟩ | ⟨_, h₃, h₄, b, h₅⟩
  · exact .inl ⟨by simpa using hfits.2 _ (fits _ h₄), h₃, o, h₄⟩
  · exact .inr ⟨by simpa using hfits.2 _ (fits _ h₅), h₃, lentIn h₄, b, h₅⟩

theorem field_of_toList {v w : V} {k : Nat} (h : v.toList[k]? = some w) : v.field k = some w := by
  induction v generalizing k with
  | num | tag | code | ref | nil => simp [toList] at h
  | cons x t _ ih =>
    cases k with
    | zero => simpa [toList, field] using h
    | succ k => simp only [toList, List.getElem?_cons_succ] at h; exact ih h

/-- What a function value has captured is lent whenever the value is. -/
theorem code_sound {place : Place} {x : Nat} (hroot : place.root = some x) {p : List Step} (hfit : Fits anyIndex place.path p) (hu : Usable s x)
    {v : V} (hv : Holds m x p v) (hthere : ∀ a, 0 < occ a v → ∃ o, m.heap a = some o) (hnot : ∀ q ∈ s.alone, place.contains q = false) :
    (∀ e, m.code v = .error e → e ≠ .memory) ∧ ∀ symbol captured, m.code v = .ok (symbol, captured) →
      ∃ read : List Place, (∀ q ∈ read, q.root = some x) ∧ ∀ w ∈ captured, LentAs m s read w := by
  cases v with
  | num | tag | nil | cons => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
  | code symbol => exact ⟨fun e h => (by cases h), fun _ _ h => by cases h; exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h⟩⟩
  | ref a =>
    obtain ⟨o, ho⟩ := hthere a (by simp [occ])
    obtain ⟨count, val⟩ := o
    simp only [Mem.code, ho]
    cases val with
    | num | tag | code | ref | nil => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
    | cons first captured₀ =>
      cases first with
      | num | tag | ref | nil | cons => exact ⟨fun e h => (by cases h; nofun), fun _ _ h => by cases h⟩
      | code symbol =>
        refine ⟨fun e h => (by cases h), fun _ captured h => ?_⟩
        cases h
        refine ⟨(List.range captured₀.toList.length).map fun k => ⟨some x, place.path ++ [.inside, .field (k + 1)]⟩, fun q hq => ?_, fun w hw => ?_⟩
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq; rfl
        · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
          have hlt : k < captured₀.toList.length := (List.getElem?_eq_some_iff.mp hk).1
          refine .inr ⟨⟨some x, place.path ++ [.inside, .field (k + 1)]⟩, List.mem_map.mpr ⟨k, by simpa using hlt, rfl⟩, x, p ++ [.inside, .field (k + 1)], rfl,
            hfit.append (.inside (.field .nil)), fun _ => ?_, fun q hq => ?_⟩
          · obtain ⟨l, h₁, h₂⟩ := hv
            refine ⟨⟨.obj a, [k + 1]⟩, ?_, ?_⟩
            · rw [follow_append, h₁]
              simp [Except.bind, Mem.follow, bind, h₂, pure, Except.pure]
            · refine at_of (w := .cons (.code symbol) captured₀) (by simp [Mem.content, ho]) ?_
              simp [V.get, field, field_of_toList hk]
          · cases hcon : Place.contains ⟨some x, place.path ++ [.inside, .field (k + 1)]⟩ q with
            | false => rfl
            | true =>
              have := contains_start hcon
              rw [show (⟨some x, place.path⟩ : Place) = place by rw [← hroot], hnot q hq] at this; cases this

/-! ## Functions that the proof is not about -/

/-- Whoever keeps its promise changes nothing that others know. -/
theorem promise_sound {owns : Nat → Bool} (hs : Simple c) {args : List Arg} {vs : List V} {read : List Place} {v : V} {m₁ : Mem}
    (howns : ∀ i, owns i = true ↔ c.isRoot i) (hI : Inv c (fun a => extra a + (given a args vs).sum) m₁ s₁)
    (hlent : ∀ arg v, (arg, v) ∈ args.zip vs → (∃ o, arg = .own o) ∨ LentAs m₁ s₁ read v)
    (hread : ∀ p ∈ read, ∃ x, p.root = some x ∧ Usable s₁ x) (hpend : m₁.pending = [])
    (hp : Promise owns args vs m₁ m' v) :
    Inv c (fun a => extra a + occ a v) m' s₁ := by
  have holds : ∀ {r p w}, c.isRoot r → Holds m₁ r p w → Holds m' r p w := fun hr hh => hp.holds _ _ _ ((howns _).mpr hr) hh
  have known : ∀ {i p}, Known c m₁ s₁ i p → Sole m' i p := by
    intro i p hq
    obtain ⟨hr, _, hsole⟩ := hI.known hq
    refine hsole.keep fun q r b e hb hone => ⟨holds hr hb, hp.alone i q b ((howns i).mpr hr) hb hone fun arg w q' hw hin => ?_⟩
    rcases hlent arg w hw with h | h
    · exact h
    · -- What was lent has no pointer to what others know to be alone.
      exfalso
      rcases h with h0 | ⟨place, hpl, x, q₀, hroot, hfit, hholds, hnot⟩
      · have := holds_bits (m := { m₁ with loc := fun _ => some w }) (id := 0) rfl h0 hin b
        simp [occ] at this
      · obtain ⟨x', hx', hux⟩ := hread place hpl
        rw [hroot] at hx'; cases hx'
        obtain ⟨r₁, p₁, e₁, _, e₃, e₄⟩ | h0 := hI.source hs hroot hux hfit (hholds hux) hnot
        · obtain ⟨hij, hpre⟩ := sole_apart hI.counts hr e₁ hsole e hb (e₃.within hin) (by simp [occ])
          subst hij
          exact e₄ p hq (((List.prefix_append p₁ _).trans hpre).trans (prefix_of_split e))
        · have := holds_bits (m := { m₁ with loc := fun _ => some w }) (id := 0) rfl h0 hin b
          simp [occ] at this
  have loc : ∀ i, m'.loc i = m₁.loc i := fun i => by rw [hp.loc]
  refine ⟨⟨hp.fresh, fun a => ?_⟩, hI.bound, fun id hl hk => by rw [loc]; exact hI.owned id hl hk,
    fun id hb ho hl => by rw [loc]; exact hI.dead id hb ho hl, fun id v hl hc hv => hI.bits id v hl hc (by rw [← loc]; exact hv), ?_, ?_, ?_,
    hI.casesKeep hs (fun _ h => h) (fun _ h => h) (fun _ _ j _ => loc j) (fun i _ _ => loc i) fun _ _ _ _ _ _ hfrom => holds hfrom.root⟩
  · have h₁ := hI.counts.count a
    have h₂ := hp.counts a
    unfold owners at h₁ ⊢
    have h₃ : ownersIn c m' a = ownersIn c m₁ a := by funext i; simp [ownersIn, loc]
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
  · refine ⟨fun i => by rw [loc]; exact hI.around.loc i, fun r p w hr hh => holds hr (hI.around.holds r p w hr hh), fun r p hq => ?_⟩
    obtain ⟨h₁, h₂, _⟩ := hI.around.alone r p hq
    exact ⟨h₁, h₂, known (.inr ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩)⟩
  · intro q hq
    obtain ⟨i, p, hi, h₁, h₂, h₃, h₄⟩ := hI.alone q hq
    exact ⟨i, p, hi, h₁, h₂, h₃.still fun j _ _ => loc j, known (.inl ⟨q, hq, hi, h₁, h₃, h₄⟩)⟩

end Mir
