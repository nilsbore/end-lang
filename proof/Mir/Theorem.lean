import Mir.Others

/-!
The theorems about whole programs.
-/

namespace Mir
open V

section
variable {p : Program} {c d : Ctx} {m m' m₂ : Mem} {s s' s₁ : State} {extra given : Nat → Nat}

/-- The checker accepts what is left of a block. -/
def Runs (f : Context) (s : State) (ops : List Op) (last : End) : Prop :=
  ∃ s' lastOp next, Mir.ops f s ops = .ok s' ∧ ending f s' lastOp last = .ok next ∧
    -- Nothing comes after a `panic`.
    (∀ target args, lastOp = some (.assign target (.call .panic args)) → ops ≠ []) ∧ (∀ o, ops.getLast? = some o → lastOp = some o) ∧
    ∀ t ∈ next, ∃ b, f.function.blocks[t.1]? = some b ∧ enough f t.2 b.entry = .ok ()

theorem check_spec {f : Context} (h : Mir.check f = .ok ()) : ∃ first rest, f.function.blocks = first :: rest ∧ f.function.fits = true ∧
    enough f (start f) first.entry = .ok () ∧ ∀ b ∈ f.function.blocks, Mir.block f b = .ok () := by
  unfold Mir.check at h
  split at h
  · cases h
  · rename_i first rest hb
    obtain ⟨_, h₀, h⟩ := ok_bind h
    obtain ⟨_, h₁, h₂⟩ := ok_bind h
    refine ⟨first, rest, hb, ok_unless h₀, ok_mapError h₁, fun b hin => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hin
    exact ok_mapError (ok_forAll h₂ (f.function.blocks[n], n) (by simp [List.mem_zipIdx_iff_getElem?, hn]))

theorem runs {f : Context} (h : Mir.check f = .ok ()) {b : Block} (hb : b ∈ f.function.blocks) : Runs f b.entry b.ops b.end := by
  obtain ⟨_, _, _, _, _, hall⟩ := check_spec h
  have hblock := hall b hb
  unfold Mir.block at hblock
  obtain ⟨s', h₁, h₂⟩ := ok_bind hblock
  obtain ⟨next, h₃, h₄⟩ := ok_bind h₂
  refine ⟨s', b.ops.getLast?, next, h₁, h₃, fun _ _ h h' => (by rw [h'] at h; cases h), fun _ h => h, fun t ht => ?_⟩
  have := ok_forAll h₄ t ht
  cases hbt : f.function.blocks[t.1]? with
  | none => simp only [hbt] at this; cases this
  | some b' => simp only [hbt] at this; exact ⟨b', rfl, ok_mapError this⟩

theorem Runs.head {f : Context} {first : Op} {rest : List Op} {last : End} (h : Runs f s (first :: rest) last) :
    ∃ s₁, Mir.op f s first = .ok s₁ ∧ ((∀ args, first.request ≠ .panic args) → Runs f s₁ rest last) := by
  obtain ⟨s', lastOp, next, h₁, h₂, _, hlast, h₃⟩ := h
  simp only [Mir.ops] at h₁
  obtain ⟨s₁, e₁, e₂⟩ := ok_bind h₁
  refine ⟨s₁, e₁, fun hn => ⟨s', lastOp, next, e₂, h₂, ?_, fun o ho => ?_, h₃⟩⟩
  · rintro target args rfl rfl
    have := hlast first (by simp)
    cases this
    exact hn args rfl
  · refine hlast o ?_
    cases rest with
    | nil => cases ho
    | cons x rest => simpa [List.getLast?_cons_cons] using ho

theorem Runs.last {f : Context} {last : End} (h : Runs f s [] last) : ∃ lastOp next, ending f s lastOp last = .ok next ∧
    (∀ target args, lastOp ≠ some (.assign target (.call .panic args))) ∧ ∀ t ∈ next, ∃ b, f.function.blocks[t.1]? = some b ∧ enough f t.2 b.entry = .ok () := by
  obtain ⟨s', lastOp, next, h₁, h₂, hp, _, h₃⟩ := h
  cases ok_pure h₁
  exact ⟨lastOp, next, h₂, fun t a h => hp t a h rfl, h₃⟩

/-- What is known about the functions that wait. Each knew something before it called another one, and that stays true. -/
inductive Waiting (p : Program) : Ctx → List Frame → Prop where
  | nil {c : Ctx} : 0 < c.off → (∀ i, c.outer.root i = false) → (∀ i, ¬ c.outer.isVar i) → Waiting p c []
  | cons {c d : Ctx} {s m given loans} {f : Frame} {fs} : Waiting p c fs → c.toSite = p.site f.function f.off → (∃ symbol, p.functions symbol = some f.function) →
      Inv c given m s → d.outer = c.interest m s → d.mem = m → d.off = c.top → Expects c m s f.target loans d.function.signature.givesMut d.lent →
      Runs (p.context f.function) (assigned (p.context f.function) s f.target loans) f.ops f.last → Waiting p d (f :: fs)

/-- What is true about a program while it runs. -/
structure Holding (p : Program) (k : Config) (c : Ctx) (s : State) : Prop where
  known : ∃ symbol, p.functions symbol = some k.function
  site : c.toSite = k.site p
  inv : Inv c (outside k.mem) k.mem s
  /-- What everybody else owns -/
  others : ∃ others kept, k.mem.loc 0 = some (crowd others kept)
  waiting : Waiting p c k.callers
  state : k.isDone = false ∧ Runs (p.context k.function) s k.ops k.last ∨
    k.isDone = true ∧ k.callers = [] ∧ k.ops = [] ∧ k.last = .return ∧ ∃ fuel, AtEnd c s fuel

theorem Waiting.owns {fs : List Frame} (h : Waiting p c fs) (i : Nat) :
    (((c.function, c.off) :: fs.map fun f => (f.function, f.off)).any fun (f, off) => off ≤ i && i < off + f.locals.length && (f.locals.getD (i - off) default).kind = .owned) = true ↔
      c.isRoot i := by
  have mine : ∀ (c : Ctx), (decide (c.off ≤ i) && decide (i < c.off + c.function.locals.length) && decide ((c.function.locals.getD (i - c.off) default).kind = .owned)) = true ↔
      (c.off ≤ i ∧ i < c.off + c.width ∧ (c.var (i - c.off)).kind = .owned) := fun c => by simp [and_assoc, Context.var]
  induction h with
  | nil _ h₁ _ =>
    simp only [List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [mine]
    exact ⟨.inl, fun h => h.elim (fun h => h) fun h => by have := h.2; rw [h₁] at this; cases this⟩
  | @cons c d s m given loans f fs hw hsite _ _ houter _ hoff _ _ ih =>
    rw [List.any_cons, Bool.or_eq_true, List.map_cons]
    have e : (f.function, f.off) = (c.function, c.off) := by rw [show c.function = f.function from congrArg (·.function) hsite, show c.off = f.off from congrArg (·.off) hsite]
    rw [e]
    refine or_congr (mine d) (ih.trans ⟨fun h => ⟨by rw [hoff]; exact Ctx.isRoot_lt h, by rw [houter]; simpa [Ctx.interest] using h⟩, fun h => ?_⟩)
    have := h.2; rw [houter] at this; simpa [Ctx.interest] using this

theorem Waiting.reserved {fs : List Frame} (h : Waiting p c fs) : c.Reserved := by
  induction h with
  | nil h₀ h₁ h₂ => exact ⟨h₀, h₂ 0, h₁ 0⟩
  | cons _ _ _ _ houter _ hoff _ _ ih =>
    refine ⟨by rw [hoff]; exact Nat.lt_of_lt_of_le ih.off (Nat.le_add_right _ _), ?_, ?_⟩
    · rw [houter]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact ih.isVar h
      · have := ih.off; omega
    · rw [houter]; simpa [Ctx.interest] using ih.not_root

/-- What a function relies on has nothing to do with variable 0. -/
theorem Ctx.Reserved.interest (h : c.Reserved) : ¬ (c.interest m s).isVar 0 := by
  rintro (⟨_, h'⟩ | ⟨h', _⟩)
  · exact h.isVar h'
  · have := h.off; omega

theorem Holding.owns {k : Config} (h : Holding p k c s) (i : Nat) : k.owns i = true ↔ c.isRoot i := by
  have := h.waiting.owns i
  rw [show c.function = k.function from congrArg (·.function) h.site, show c.off = k.off from congrArg (·.off) h.site] at this
  exact this

/-! ## Requests -/

/-- Who is called by a statement, and what for. -/
theorem request_asks {o : Op} (h : o.request = .none) {t : Nat} {v : Value} (e : o = .assign t v) : v.asks = false := by
  subst e
  cases v with
  | call callee args => cases callee <;> simp [Op.request] at h
  | constant => simp [Op.request] at h
  | _ => rfl

theorem request_call {o : Op} {target : Nat} {symbol : String} {args : List Arg} (h : o.request = .call target symbol args) :
    o = .assign target (.call (.func symbol) args) := by
  unfold Op.request at h; split at h <;> simp_all

theorem request_apply {o : Op} {target : Nat} {place : Place} {args : List Arg} (h : o.request = .apply target place args) :
    o = .assign target (.call (.value place) args) := by
  unfold Op.request at h; split at h <;> simp_all

theorem request_panic {o : Op} {args : List Arg} (h : o.request = .panic args) : ∃ target, o = .assign target (.call .panic args) := by
  unfold Op.request at h; split at h <;> simp_all

theorem request_constant {o : Op} {target : Nat} (h : o.request = .constant target) : ∃ symbol, o = .assign target (.constant symbol) := by
  unfold Op.request at h; split at h <;> simp_all

/-- Every request with a target is a call. -/
theorem calls_op {vs vs' captured : List V} {o : Op} {target : Nat} {symbol : String} (h : Calls m vs o.request target symbol vs' captured) :
    ∃ callee args, o = .assign target (.call callee args) ∧ o.request.args = callee.passed args ∧
      ((callee = .func symbol ∧ vs = vs' ∧ captured = []) ∨ ∃ place v, callee = .value place ∧ o.request = .apply target place args ∧ vs = v :: vs' ∧ m.code v = .ok (symbol, captured)) := by
  generalize hr : o.request = r at h
  cases h with
  | func => exact ⟨_, _, request_call hr, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | value hv hc => exact ⟨_, _, request_apply hr, rfl, .inr ⟨_, _, rfl, rfl, hv, hc⟩⟩

/-- Everything that is asked for is passed without a mistake. -/
theorem args_sound (h : Inv c extra m s) {o : Op} (hc : Mir.op c s o = .ok s') (n : Nat → Int) {e : Fault} (he : m.pass c n false o.request.args = .error e) : e ≠ .memory := by
  have nothing : ∀ {e}, m.pass c n false [] = .error e → False := fun h => by simp [Mem.pass, Mem.owns, Mem.looks] at h; cases h
  have go : ∀ {t callee args}, o = .assign t (.call callee args) → o.request.args = callee.passed args → e ≠ .memory := by
    rintro t callee args rfl ha
    obtain ⟨hcalled⟩ := call_checked hc
    rw [ha] at he
    exact (give_sound h n hcalled.give).1 e he
  cases hr : o.request with
  | none => rw [hr] at he; exact (nothing he).elim
  | constant => rw [hr] at he; exact (nothing he).elim
  | call => exact go (request_call hr) (by rw [hr]; rfl)
  | apply => exact go (request_apply hr) (by rw [hr]; rfl)
  | panic => obtain ⟨_, h'⟩ := request_panic hr; exact go h' (by rw [hr]; rfl)

/-- After somebody who has kept a promise. -/
theorem Promise.sound {isRoot : Nat → Bool} (hroot : ∀ i, isRoot i = true ↔ c.isRoot i) {args : List Arg} {params : List Param} {vs : List V} (h : PassOk c (outside m) m s args params vs)
    (h0 : ¬ (c.interest m s).isVar 0) {isPointer : Bool} {v : V} (hp : Promise isRoot c.top args vs m m' isPointer v) :
    Respects (c.interest m s) m m' ∧ Inv c (fun a => outside m' a + if isPointer then 0 else occ a v) m' s ∧
      Returns c m' s m isPointer (fun o => ∃ (i : Nat) (place : Place) (u : V) (a : Address), args[i]? = some (.mut place) ∧ vs[i]? = some u ∧ a ∈ u.addrs ∧ Points c m o a) v := by
  obtain ⟨⟨given, hI, hgiven⟩, _, ⟨ls, ch, rd, g⟩, _⟩ := h
  have hon : (c.interest m s).On (isRoot · = true) := by
    have := hI.toInv₀.on
    rw [show (isRoot · = true) = c.isRoot from funext fun i => propext (hroot i)]; exact this
  have open_ : ∀ w (a : Address), a ∈ vs.flatMap (·.addrs) → Points c m w a → (c.interest m s).Free w ∧ ((c.interest m s).bits w.root → a.2.2 = true) := by
    intro w a ha hw
    obtain ⟨w', ho, hfree, _⟩ := g.opens a ha
    cases ho.points.unique hI.counts hw
    exact ⟨core_free hfree, fun hb => ho.bits (hb.imp (fun h => h) fun ⟨h₁, _, h₂⟩ => ⟨h₁, h₂⟩)⟩
  have hres := hp.respects _ hon h0 (fun w a ha hr hw => open_ w a ha ⟨(hroot _).mp hr, hw⟩)
    (fun u hu => (g.sources u hu).imp (fun h => h) fun ⟨w, hs, _⟩ => ⟨w, (hroot _).mpr hs.root, hs.holds, hs.seen.1, hs.seen.2⟩)
  refine ⟨hres, hI.respected hres ⟨hp.fresh, fun a => ?_, hp.data⟩, ?_⟩
  · have owners_ : ∀ m, owners c m a = ownersOf isRoot c.top m a := by
      intro m; unfold owners ownersOf
      congr 2
      exact sum_congr fun i _ => by unfold ownersIn; simp only [hroot i]
    have h₁ := hp.counts a
    have h₂ := hI.counts.count a
    rw [hgiven a, owners_ m] at h₂
    rw [owners_ m']; omega
  · have := hp.result
    unfold Returns
    cases isPointer with
    | false => simpa using this
    | true =>
      simp only [if_true] at this ⊢
      obtain ⟨base, path, isBits, rfl, w, o, a, ha, hr, ho, hle, hw, rfl, hu⟩ := this
      obtain ⟨u, hin, hau⟩ := List.mem_flatMap.mp ha
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hin
      rw [List.getElem?_zipWith] at hi
      cases hx : args[i]? with
      | none => simp [hx] at hi
      | some arg =>
        cases hy : vs[i]? with
        | none => simp [hx, hy] at hi
        | some x =>
          simp only [hx, hy, Option.some.injEq] at hi
          cases arg with
          | «mut» place =>
            simp only at hi; subst hi
            refine ⟨(base, path, a.2.2), rfl, w, o, ⟨i, place, x, a, hx, hy, hau, (hroot _).mp hr, ho⟩, hle, ⟨by rw [← hle.1]; exact (hroot _).mp hr, hw⟩, hu, fun hb => ?_⟩
            exact (open_ o a (List.mem_flatMap.mpr ⟨x, List.mem_iff_getElem?.mpr ⟨i, hy⟩, hau⟩) ⟨(hroot _).mp hr, ho⟩).2 (by rw [hle.1]; exact hb)
          | _ => simp only at hi; subst hi; cases hau

/-- A constant is data, which its variable owns, or bits. -/
theorem constant_sound {t : Nat} {symbol : String} (h : Inv c (outside m) m s) (h0 : c.Reserved) (hc : Mir.op c s (.assign t (.constant symbol)) = .ok s') {isRoot : Nat → Bool} (hroot : ∀ i, isRoot i = true ↔ c.isRoot i)
    {v : V} (hp : Promise isRoot c.top [] [] m m' false v) :
    (∀ e, m'.store c t v = .error e → e ≠ .memory) ∧ ∀ m₂, m'.store c t v = .ok m₂ → Inv c (outside m') m₂ s' := by
  obtain ⟨s₁, loans, hv, ht, hfree, _, hroots, rfl⟩ := assign_ok hc
  have mine : ((c.var t).kind = .owned ∨ (c.var t).kind = .borrowed ∧ c.counted (c.var t).ty = false) ∧ s₁ = s ∧ loans = [] := by
    simp only [Mir.value] at hv
    obtain ⟨_, h₁, hv⟩ := ok_bind hv
    refine ⟨by simpa using ok_unless h₁, ?_⟩
    split at hv
    · obtain ⟨_, _, hv⟩ := ok_bind hv
      obtain ⟨_, _, hv⟩ := ok_bind hv
      cases ok_pure hv; exact ⟨rfl, rfl⟩
    · cases hv
  obtain ⟨hk, rfl, rfl⟩ := mine
  have hpass : PassOk c (outside m) m s₁ [] [] [] :=
    ⟨⟨_, h, fun a => by simp [ofList, occ]⟩, by simp, ⟨[], [], [], ⟨by simp, by simp, by simp, by simp [allSeen]⟩⟩, by simp⟩
  obtain ⟨_, hI, hr⟩ := hp.sound hroot hpass h0.interest
  have := (data_sound (m := m') (extra := outside m') hk hI rfl (by simpa [Returns] using hr)).store ht hfree hroots
  exact ⟨this.1, fun m₂ h₂ => (this.2 m₂ h₂).1⟩

/-- Somebody who has kept a promise gives the result to a caller. -/
theorem promise_sound {o : Op} {t : Nat} {symbol : String} {n : Nat → Int} {vs vs' captured : List V} {v : V} (h : Inv c (outside m) m s) (h0 : c.Reserved) (hzero : m'.loc 0 = m.loc 0) (hc : Mir.op c s o = .ok s') (hpass : m.pass c n false o.request.args = .ok (m', vs))
    (hcalls : Calls m' vs o.request t symbol vs' captured) {isRoot : Nat → Bool} (hroot : ∀ i, isRoot i = true ↔ c.isRoot i)
    (hp : Promise isRoot c.top o.request.args vs m' m₂ (c.isPointer t) v) :
    (∀ e, m₂.store c t v = .error e → e ≠ .memory) ∧ ∀ m₃, m₂.store c t v = .ok m₃ → Inv c (outside m₂) m₃ s' := by
  obtain ⟨callee, args, rfl, hargs, _⟩ := calls_op hcalls
  obtain ⟨hcalled⟩ := call_checked hc
  rw [hargs] at hpass hp
  obtain ⟨hpend', hok⟩ := (give_sound h n hcalled.give).2 _ _ hpass
  rw [show outside m = outside m' by funext a; simp only [outside, hzero]] at hok
  obtain ⟨hres, hI, hr⟩ := hp.sound hroot hok h0.interest
  obtain ⟨given, hI₀, _⟩ := hok.inv
  rw [hcalled.kind.1] at hI hr
  have := (hcalled.expects (m := m') (lent := _) fun hg o ⟨i, place, u, a, h₁, h₂, h₃, h₄⟩ =>
    hok.lends hcalled.loans (fun q hq => by
      rw [hcalled.loansOf, hg]
      refine mut_mem ?_
      cases callee <;> simpa [Callee.passed, Callee.lent] using hq) i place u h₁ h₂ a h₃ o h₄).finish hI₀ hres hI hr fun a => rfl
  rw [hcalled.after]
  exact ⟨this.1, fun m₃ h₃ => (this.2 m₃ h₃).1⟩

/-! ## Steps -/

/-- What a step of a thread does to all others: nothing. Only the runtime can keep something else afterwards. -/
def Apart (m m' : Mem) : Prop := ∀ others kept, m.loc 0 = some (crowd others kept) → ∃ kept', m'.loc 0 = some (crowd others kept') ∧ Unseen others m m'

theorem Apart.trans {m₁ m₂ m₃ : Mem} (h₁ : Apart m₁ m₂) (h₂ : Apart m₂ m₃) : Apart m₁ m₃ := fun o k h => by
  obtain ⟨k', h₃, h₄⟩ := h₁ o k h
  obtain ⟨k'', h₅, h₆⟩ := h₂ o k' h₃
  exact ⟨k'', h₅, h₄.trans h₆⟩

/-- Only variables of its own are different. -/
theorem Apart.of_heap (h₁ : m'.loc 0 = m.loc 0) (h₂ : m'.heap = m.heap) : Apart m m' := fun o k h =>
  ⟨k, by rw [h₁, h], (Unseen.refl o m).of_heap rfl h₂⟩

theorem store_apart (h : c.Reserved) {t : Nat} {v : V} (hs : m.store c t v = .ok m') : m'.loc 0 = m.loc 0 ∧ m'.heap = m.heap := by
  obtain ⟨_, _, hs⟩ := run_ok hs
  obtain ⟨_, _, hs⟩ := run_ok hs
  cases run_pure hs
  exact ⟨setLoc_other (by have := h.off; simp only [Site.slot]; omega), rfl⟩

theorem outside_same (h : m'.loc 0 = m.loc 0) : outside m' = outside m := by funext a; simp only [outside, h]

theorem crowd_others {o l o' l' : List Nat} (h : some (crowd o l) = some (crowd o' l')) : o = o' := by
  simp only [Option.some.injEq, crowd, V.cons.injEq] at h
  simpa using congrArg V.refs h.1

/-- With the others in sight, nothing is left over. -/
theorem Holding.beside {k : Config} (h : Holding p k c s) : Inv (c.beside k.mem) (fun _ => 0) k.mem s := by
  obtain ⟨o, l, hg⟩ := h.others
  exact h.inv.beside h.waiting.reserved hg fun a => by simp [outside, hg]

theorem Holding.apart {k : Config} (h : Holding p k c s) (hr : Respects (c.beside k.mem).outer k.mem m') : m'.loc 0 = k.mem.loc 0 ∧ Apart k.mem m' := by
  obtain ⟨o, l, hg⟩ := h.others
  obtain ⟨h₁, h₂⟩ := unseen_of hr hg
  refine ⟨h₁.trans hg.symm, fun o' l' hg' => ?_⟩
  rw [hg] at hg'
  have e : crowd o l = crowd o' l' := by simpa using hg'
  obtain rfl := crowd_others (hg.symm.trans (e ▸ hg))
  exact ⟨l, h₁, h₂.fewer fun a ha => List.mem_append_left _ ha⟩

/-- What is passed is counted, and nothing else is different. -/
theorem Holding.passes {k : Config} (h : Holding p k c s) {t : Nat} {callee : Callee} {args : List Arg} (hcalled : Called c s s' t callee args) {n : Nat → Int} {vs : List V}
    (hpass : k.mem.pass c n false (callee.passed args) = .ok (m, vs)) : m.loc 0 = k.mem.loc 0 ∧ Apart k.mem m := by
  obtain ⟨_, hok⟩ := (give_sound h.beside n hcalled.give).2 _ _ hpass
  obtain ⟨_, hI, _⟩ := hok.inv
  exact h.apart hI.around

theorem Holding.ctx {k : Config} (h : Holding p k c s) : c.toContext = p.context k.function := by rw [h.site]; rfl

/-- Before a statement of a running function. -/
theorem Holding.head {k : Config} (h : Holding p k c s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest) :
    k.isDone = false ∧ ∃ s₁, Mir.op c s first = .ok s₁ ∧ ((∀ args, first.request ≠ .panic args) → Runs (p.context k.function) s₁ rest k.last) := by
  rcases h.state with ⟨hd, hr⟩ | ⟨_, _, h₃, _⟩
  · rw [ho] at hr; rw [h.ctx]; exact ⟨hd, hr.head⟩
  · rw [ho] at h₃; cases h₃

/-- Before the end of a block. -/
theorem Holding.last {k : Config} (h : Holding p k c s) (ho : k.ops = []) (hd : k.isDone = false) : ∃ lastOp next, ending c s lastOp k.last = .ok next ∧
    (∀ target args, lastOp ≠ some (.assign target (.call .panic args))) ∧ ∀ t ∈ next, ∃ b, k.function.blocks[t.1]? = some b ∧ enough c t.2 b.entry = .ok () := by
  rcases h.state with ⟨_, hr⟩ | ⟨h₁, _⟩
  · rw [ho] at hr; rw [h.ctx]; exact hr.last
  · rw [hd] at h₁; cases h₁

theorem Holding.ends {k : Config} (h : Holding p k c s) (ho : k.ops = []) (hl : k.last = .return) : ∃ fuel, AtEnd c s fuel := by
  cases hd : k.isDone with
  | false =>
    obtain ⟨_, _, hc, _⟩ := h.last ho hd
    rw [hl] at hc
    obtain ⟨h₁, h₂, h₃, h₄⟩ := return_ok hc
    exact ⟨_, h₁, h₂, h₃, h₄⟩
  | true =>
    rcases h.state with ⟨h', _⟩ | ⟨_, _, _, _, h'⟩
    · rw [hd] at h'; cases h'
    · exact h'

theorem Program.Accepted.of (hp : p.Accepted) {symbol : String} {f : Function} (hf : p.functions symbol = some f) : ∃ first rest, f.blocks = first :: rest ∧ f.fits = true ∧
    enough (p.context f) (start (p.context f)) first.entry = .ok () ∧ ∀ b ∈ f.blocks, Runs (p.context f) b.entry b.ops b.end := by
  obtain ⟨first, rest, h₁, h₂, h₃, _⟩ := check_spec (hp.check _ _ hf)
  exact ⟨first, rest, h₁, h₂, h₃, fun b hb => runs (hp.check _ _ hf) hb⟩

theorem agrees_takes {a b : Signature} (h : a.agrees b = true) : a.givesMut = b.givesMut ∧ ∀ args : List Arg,
    (args.length = a.params.length ∧ ∀ (i : Nat) (arg : Arg) (param : Param), args[i]? = some arg → a.params[i]? = some param → Takes param arg) →
    args.length = b.params.length ∧ ∀ (i : Nat) (arg : Arg) (param : Param), args[i]? = some arg → b.params[i]? = some param → Takes param arg := by
  simp only [Signature.agrees, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun args ⟨h₁, h₂⟩ => ⟨h₁.trans (by simpa using congrArg List.length h.2), fun i arg param ha hb => ?_⟩⟩
  have := congrArg (·[i]?) h.2
  simp only [List.getElem?_map, hb, Option.map_some] at this
  obtain ⟨param', hp, he⟩ := Option.map_eq_some_iff.mp this
  have ht := h₂ i arg param' ha hp
  simp only [Prod.mk.injEq] at he
  cases arg <;> simpa [Takes, he.1, he.2] using ht

/-- What the caller believes about a function that it calls by its name. -/
theorem Holding.agrees (hp : p.Accepted) {k : Config} (h : Holding p k c s) {symbol : String} {f : Function} (hf : p.functions symbol = some f) {signature : Signature}
    (hs : signatureOf c s (.func symbol) = .ok signature) : signature.agrees f.signature = true ∧ f.captures = [] := by
  obtain ⟨name, hk⟩ := h.known
  simp only [signatureOf] at hs
  split at hs
  · rename_i found hfound
    obtain ⟨_, h₁, h₂⟩ := ok_bind hs
    cases ok_pure h₂
    rw [h.ctx] at hfound h₁
    exact (hp.known _ _ _ _ _ hk hf hfound).imp_right (· (ok_unless h₁))
  · cases hs

theorem Holding.jump (hp : p.Accepted) {k : Config} (h : Holding p k c s) (ho : k.ops = []) (hd : k.isDone = false) {target : Nat} (hl : Leads p k target) {b : Block} (hb : k.function.blocks[target]? = some b) :
    ∃ s', Holding p { k with ops := b.ops, last := b.end } c s' := by
  obtain ⟨symbol, hf⟩ := h.known
  obtain ⟨lastOp, next, hc, _, hnext⟩ := h.last ho hd
  have go : ∃ s₂, Inv c (outside k.mem) k.mem s₂ ∧ (target, s₂) ∈ next := by
    cases hl with
    | goto hl => rw [hl] at hc; cases ok_pure hc; exact ⟨s, h.inv, by simp⟩
    | branch other v hl _ =>
      rcases hl with hl | hl <;> rw [hl] at hc <;>
      · simp only [ending] at hc
        obtain ⟨⟨s₂, llvm⟩, h₁, hc⟩ := ok_bind hc
        obtain ⟨_, _, hc⟩ := ok_bind hc
        cases ok_pure hc
        exact ⟨s₂, (plain_sound h.inv h₁).2, by simp⟩
    | switch yes no place cases found hl hcase he =>
      rw [hl] at hc
      rw [← h.site] at hcase
      obtain ⟨s₂, h₁, h₂⟩ := (switch_sound h.inv hc).2 found hcase
      exact ⟨s₂, h₁, by rw [he]; exact h₂⟩
  obtain ⟨s₂, hI, hin⟩ := go
  obtain ⟨b', hb', he⟩ := hnext _ hin
  rw [hb] at hb'; cases hb'
  obtain ⟨_, _, _, _, _, hruns⟩ := hp.of hf
  exact ⟨b.entry, ⟨⟨symbol, hf⟩, h.site, enough_sound hI he, h.others, h.waiting, .inl ⟨hd, hruns b (List.mem_iff_getElem?.mpr ⟨_, hb⟩)⟩⟩⟩

theorem Holding.back {k : Config} (hp : p.Accepted) (h : Holding p k d s') (ho : k.ops = []) (hl : k.last = .return) {f : Frame} {fs : List Frame} (hcallers : k.callers = f :: fs) {v : V}
    (hv : k.mem.loc ((k.site p).slot k.function.result) = some v) :
    (∀ e, (k.mem.leave (k.site p)).store (p.site f.function f.off) f.target v = .error e → e ≠ .memory) ∧
      ∀ m', (k.mem.leave (k.site p)).store (p.site f.function f.off) f.target v = .ok m' →
        ∃ c s, Holding p { function := f.function, off := f.off, ops := f.ops, last := f.last, mem := m', callers := fs } c s ∧ Apart k.mem m' := by
  obtain ⟨symbol, hf⟩ := h.known
  obtain ⟨_, _, _, hfits, _⟩ := hp.of hf
  obtain ⟨fuel, he⟩ := h.ends ho hl
  have hw := h.waiting
  rw [hcallers] at hw
  have hfun : d.function = k.function := congrArg (·.function) h.site
  cases hw with
  | @cons c _ s m given loans _ _ hw hsite hknown hI houter hmem hoff hexp hruns =>
    rw [← h.site, ← hfun] at hv
    obtain ⟨hres, hI₂, hret⟩ := return_sound hI h.inv houter hmem hoff he (by rw [hfun]; exact hfits) hv
    have := hexp.finish hI hres hI₂ hret fun a => rfl
    rw [← h.site, ← hsite]
    have hz : (k.mem.leave d).loc 0 = k.mem.loc 0 := by simp only [Mem.leave]; rw [if_neg (by have := h.waiting.reserved.off; omega)]
    refine ⟨this.1, fun m' h' => ?_⟩
    obtain ⟨h₁, h₂⟩ := store_apart hw.reserved h'
    have h₁ := h₁.trans hz
    refine ⟨c, _, ⟨hknown, hsite, by show Inv c (outside m') m' _; rw [outside_same h₁]; exact (this.2 m' h').1, by show ∃ o l, m'.loc 0 = _; rw [h₁]; exact h.others, hw, .inl ⟨rfl, ?_⟩⟩, .of_heap h₁ h₂⟩
    rw [show c.toContext = p.context f.function by rw [hsite]; rfl]
    exact hruns

theorem Holding.call (hp : p.Accepted) {k : Config} (h : Holding p k c s) {first : Op} {rest : List Op} {n : Nat → Int} {m : Mem} {vs vs' captured : List V} {target : Nat} {symbol : String} {f : Function}
    {b : Block} {bs : List Block} (ho : k.ops = first :: rest) (hpass : k.mem.pass (k.site p) n false first.request.args = .ok (m, vs)) (hcalls : Calls m vs first.request target symbol vs' captured)
    (hf : p.functions symbol = some f) (hb : f.blocks = b :: bs) (hfit : ∀ place args, first.request = .apply target place args → f.signature.fits args ((k.site p).isPointer target) = true)
    (hholds : f.holds captured = true) (htyped : Typed (p.site f (k.site p).top) (m.enter (p.site f (k.site p).top) vs' captured)) :
    ∃ d s', Holding p { function := f, off := (k.site p).top, ops := b.ops, last := b.end, mem := m.enter (p.site f (k.site p).top) vs' captured,
                        callers := ⟨k.function, k.off, target, rest, k.last⟩ :: k.callers } d s' ∧
      Apart k.mem (m.enter (p.site f (k.site p).top) vs' captured) := by
  obtain ⟨_, s₁, hc, hrest⟩ := h.head ho
  rw [← h.site] at hpass hfit htyped ⊢
  obtain ⟨callee, args, rfl, hargs, hcase⟩ := calls_op hcalls
  have hrest := hrest fun a h' => by obtain ⟨_, h''⟩ := request_panic h'; cases h''; rcases hcase with ⟨h', _⟩ | ⟨_, _, h', _⟩ <;> cases h'
  obtain ⟨hcalled⟩ := call_checked hc
  rw [hargs] at hpass
  obtain ⟨_, hok⟩ := (give_sound h.inv n hcalled.give).2 _ _ hpass
  obtain ⟨hzero, hapart⟩ := h.passes hcalled hpass
  obtain ⟨given, hI₀, _⟩ := hok.inv
  obtain ⟨first', rest', hb', hfits, henough, hruns⟩ := hp.of hf
  rw [hb] at hb'; cases hb'
  -- What the caller believes about the function is right.
  have agree : ((callee.passed args = args ∧ vs = vs' ∧ captured = [] ∧ f.captures = []) ∨
      ∃ place v symbol, callee.passed args = .lend place :: args ∧ vs = v :: vs' ∧ m.code v = .ok (symbol, captured)) ∧
      f.signature.givesMut = hcalled.signature.givesMut ∧
      (args.length = f.signature.params.length ∧ ∀ (i : Nat) (arg : Arg) (param : Param), args[i]? = some arg → f.signature.params[i]? = some param → Takes param arg) := by
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨place, v, rfl, hr, rfl, hcode⟩
    · obtain ⟨hagree, hnone⟩ := h.agrees hp hf hcalled.known
      obtain ⟨h₁, h₂⟩ := agrees_takes hagree
      have ht := hok.takes
      rw [hcalled.paramsOf nofun] at ht
      exact ⟨.inl ⟨rfl, rfl, rfl, hnone⟩, h₁.symm, h₂ _ ht⟩
    · obtain ⟨h₁, h₂, h₃⟩ := fits_takes (hfit place args hr)
      exact ⟨.inr ⟨place, v, symbol, rfl, rfl, hcode⟩, by rw [h₁, hcalled.kind.1], h₂, h₃⟩
  obtain ⟨hform, hmut, htakes⟩ := agree
  obtain ⟨lent, hinv, hlends⟩ := begin_sound hok hfits hform htakes hholds (site := p.site f c.top) rfl rfl (hp.empty _ _ · hf) htyped
  have hz : (m.enter (p.site f c.top) vs' captured).loc 0 = m.loc 0 := by
    have : ¬ (c.top ≤ 0 ∧ 0 < (p.site f c.top).top) := by have := h.waiting.reserved.off; have : c.top = c.off + c.width := rfl; omega
    show (if (p.site f c.top).off ≤ 0 ∧ 0 < (p.site f c.top).top then _ else _) = _
    exact if_neg this
  refine ⟨c.called m hcalled.s₁ (p.site f c.top) lent, b.entry, ⟨⟨symbol, hf⟩, rfl, ?_, ?_, ?_, .inl ⟨rfl, hruns b (by rw [hb]; simp)⟩⟩, hapart.trans (.of_heap hz rfl)⟩
  · rw [outside_same (hz.trans hzero)]; exact enough_sound hinv henough
  · show ∃ o l, (m.enter _ _ _).loc 0 = _
    rw [hz, hzero]; exact h.others
  refine .cons h.waiting h.site h.known hI₀ rfl rfl rfl (loans := hcalled.loans) (s := hcalled.s₁) ?_ ?_
  · show Expects c m hcalled.s₁ target hcalled.loans f.signature.givesMut lent
    rw [hmut]
    exact hcalled.expects fun hg o ho => hlends (by rw [hmut]; exact hg) hcalled.loans (fun q hq => by rw [hcalled.loansOf, hg]; exact mut_mem hq) o ho
  · have := hcalled.after
    rw [show c.toContext = p.context k.function from h.ctx] at this
    rw [← this]; exact hrest

/-- **Every step keeps everything true**, and leaves all others alone. -/
theorem Holding.next (hp : p.Accepted) {k k' : Config} (h : Holding p k c s) (hn : Next p k k') : (∃ c s, Holding p k' c s) ∧ Apart k.mem k'.mem := by
  have h0 := h.waiting.reserved
  -- If only the thread itself has done something.
  have alone_ : ∀ {m' s'}, Inv c (outside k.mem) m' s' → Inv (c.beside k.mem) (fun _ => 0) m' s' → (Inv c (outside m') m' s' ∧ ∃ o l, m'.loc 0 = some (crowd o l)) ∧ Apart k.mem m' := by
    intro m' s' h₁ h₂
    obtain ⟨h₃, h₄⟩ := h.apart h₂.around
    exact ⟨⟨by rw [outside_same h₃]; exact h₁, by rw [h₃]; exact h.others⟩, h₄⟩
  cases hn with
  | settle _ hs =>
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := alone_ ((settle_sound h.inv).2 _ hs).1 ((settle_sound h.beside).2 _ hs).1
    exact ⟨⟨c, s, h.known, h.site, h₁, h₂, h.waiting, h.state⟩, h₃⟩
  | op _ ho hr he =>
    obtain ⟨hd, s₁, hc, hrest⟩ := h.head ho
    rw [← h.site] at he
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := alone_ ((op_sound h.inv _ (fun t v e => request_asks hr e) hc).2 _ he) ((op_sound h.beside _ (fun t v e => request_asks hr e) hc).2 _ he)
    exact ⟨⟨c, s₁, h.known, h.site, h₁, h₂, h.waiting, .inl ⟨hd, hrest fun a h' => by rw [hr] at h'; cases h'⟩⟩, h₃⟩
  | jump _ ho hd hl hb => exact ⟨⟨c, h.jump hp ho hd hl hb⟩, .of_heap rfl rfl⟩
  | call _ ho hpass hcalls hf hb hfit hholds htyped =>
    obtain ⟨d, s', h₁, h₂⟩ := h.call hp ho hpass hcalls hf hb hfit hholds htyped
    exact ⟨⟨d, s', h₁⟩, h₂⟩
  | promise _ ho hpass hcalls _ hprom hs =>
    obtain ⟨hd, s₁, hc, hrest⟩ := h.head ho
    rw [← h.site] at hpass hprom hs
    obtain ⟨callee, args, he, hargs, _⟩ := calls_op hcalls
    obtain ⟨hcalled⟩ := call_checked (he ▸ hc)
    obtain ⟨h₁, h₂⟩ := h.passes hcalled (by rw [← hargs]; exact hpass)
    obtain ⟨h₃, h₄⟩ := store_apart h0 hs
    obtain ⟨o, l, l', h₅, h₆, h₇⟩ := hprom.others
    refine ⟨⟨c, s₁, h.known, h.site, ?_, ⟨o, l', h₃.trans h₆⟩, h.waiting, .inl ⟨hd, hrest fun a h' => ?_⟩⟩, (h₂.trans fun o₁ l₁ e => ?_).trans (.of_heap h₃ h₄)⟩
    · rw [outside_same h₃]; exact (promise_sound h.inv h0 h₁ hc hpass hcalls h.owns hprom).2 _ hs
    · rw [h'] at hcalls; cases hcalls
    · obtain rfl := crowd_others (h₅.symm.trans e)
      exact ⟨l', h₆, h₇⟩
  | constant _ ho hr hprom hs =>
    obtain ⟨hd, s₁, hc, hrest⟩ := h.head ho
    rw [← h.site] at hprom hs
    obtain ⟨symbol, rfl⟩ := request_constant hr
    obtain ⟨h₃, h₄⟩ := store_apart h0 hs
    obtain ⟨o, l, l', h₅, h₆, h₇⟩ := hprom.others
    refine ⟨⟨c, s₁, h.known, h.site, ?_, ⟨o, l', h₃.trans h₆⟩, h.waiting, .inl ⟨hd, hrest fun a h' => by rw [hr] at h'; cases h'⟩⟩, .trans (fun o₁ l₁ e => ?_) (.of_heap h₃ h₄)⟩
    · rw [outside_same h₃]; exact (constant_sound h.inv h0 hc h.owns hprom).2 _ hs
    · obtain rfl := crowd_others (h₅.symm.trans e)
      exact ⟨l', h₆, h₇⟩
  | back _ ho hl hcallers hv hs =>
    obtain ⟨c', s', h₁, h₂⟩ := (h.back hp ho hl hcallers hv).2 _ hs
    exact ⟨⟨c', s', h₁⟩, h₂⟩
  | done _ ho hl hcallers => exact ⟨⟨c, s, h.known, h.site, h.inv, h.others, h.waiting, .inr ⟨rfl, hcallers, ho, hl, h.ends ho hl⟩⟩, .of_heap rfl rfl⟩

theorem code_missing {v : V} (h : m.code v = .error .memory) : ∃ a, v = .ref a ∧ m.heap a = none := by
  cases v with
  | ref a =>
    refine ⟨a, rfl, ?_⟩
    simp only [Mem.code] at h
    split at h
    · cases h
    · cases h
    · assumption
  | cons a b => cases a <;> cases h
  | _ => cases h

/-- **Nothing goes wrong in the next step.** -/
theorem Holding.right (hp : p.Accepted) {k : Config} (h : Holding p k c s) : ¬ GoesWrong p k := by
  intro hw
  cases hw with
  | settle hs => exact (settle_sound h.inv).1 _ hs rfl
  | op _ ho hr he =>
    obtain ⟨_, s₁, hc, _⟩ := h.head ho
    rw [← h.site] at he
    exact (op_sound h.inv _ (fun t v e => request_asks hr e) hc).1 _ he rfl
  | condition _ ho hl he =>
    rcases h.state with ⟨hd, _⟩ | ⟨_, _, _, hl', _⟩
    · obtain ⟨_, _, hc, _⟩ := h.last ho hd
      rw [hl] at hc
      rw [← h.site] at he
      simp only [ending] at hc
      obtain ⟨⟨s₂, llvm⟩, h₁, _⟩ := ok_bind hc
      exact (plain_sound h.inv h₁).1 _ he rfl
    · rw [hl] at hl'; cases hl'
  | switch _ ho hl he =>
    rcases h.state with ⟨hd, _⟩ | ⟨_, _, _, hl', _⟩
    · obtain ⟨_, _, hc, _⟩ := h.last ho hd
      rw [hl] at hc
      rw [← h.site] at he
      exact (switch_sound h.inv hc).1 _ he rfl
    · rw [hl] at hl'; cases hl'
  | unreachable ho hl =>
    rcases h.state with ⟨hd, _⟩ | ⟨_, _, _, hl', _⟩
    · obtain ⟨lastOp, _, hc, hno, _⟩ := h.last ho hd
      rw [hl] at hc
      simp only [ending] at hc
      obtain ⟨_, h₁, _⟩ := ok_bind hc
      have h₁ := ok_unless h₁
      rw [no_contradiction h.inv, Bool.or_false] at h₁
      match lastOp, h₁, hno with
      | some (.assign t (.call .panic args)), _, hno => exact hno t args rfl
    · rw [hl] at hl'; cases hl'
  | args _ ho he =>
    obtain ⟨_, s₁, hc, _⟩ := h.head ho
    rw [← h.site] at he
    exact args_sound h.inv hc _ he rfl
  | code _ ho hr hpass he =>
    obtain ⟨_, s₁, hc, _⟩ := h.head ho
    rw [← h.site, hr] at hpass
    cases request_apply hr
    obtain ⟨hcalled⟩ := call_checked hc
    obtain ⟨_, hok⟩ := (give_sound h.inv _ hcalled.give).2 _ _ hpass
    obtain ⟨given, hI, _⟩ := hok.inv
    obtain ⟨_, _, _, g⟩ := hok.gifts
    -- The function is somewhere, so what it refers to is there.
    obtain ⟨a, rfl, hnone⟩ := code_missing he
    rcases g.sources (.ref a) (by show _ ∈ seenIn false (.lend _) _ ++ _; simp [seenIn]) with hr | ⟨w, hs, _⟩
    · cases hr
    · obtain ⟨o, hobj⟩ := hs.holds.there hI.counts hs.root a (by simp [occ])
      rw [hnone] at hobj; cases hobj
  | @unknown first rest target symbol args f ho hr hf hcap =>
    obtain ⟨_, s₁, hc, _⟩ := h.head ho
    cases request_call hr
    obtain ⟨hcalled⟩ := call_checked hc
    exact hcap (h.agrees hp hf hcalled.known).2
  | promise _ ho hpass hcalls _ hprom hs =>
    obtain ⟨_, s₁, hc, _⟩ := h.head ho
    rw [← h.site] at hpass hprom hs
    obtain ⟨callee, args, he, hargs, _⟩ := calls_op hcalls
    obtain ⟨hcalled⟩ := call_checked (he ▸ hc)
    exact (promise_sound h.inv h.waiting.reserved (h.passes hcalled (by rw [← hargs]; exact hpass)).1 hc hpass hcalls h.owns hprom).1 _ hs rfl
  | constant _ ho hr hprom hs =>
    obtain ⟨_, s₁, hc, _⟩ := h.head ho
    rw [← h.site] at hprom hs
    obtain ⟨symbol, rfl⟩ := request_constant hr
    exact (constant_sound h.inv h.waiting.reserved hc h.owns hprom).1 _ hs rfl
  | back _ ho hl hcallers hv hs => exact (h.back hp ho hl hcallers hv).1 _ hs rfl
  | noResult ho hl hn =>
    obtain ⟨_, he⟩ := h.ends ho hl
    obtain ⟨v, hv⟩ := h.inv.some_ _ he.usable.1
    rw [← h.site, ← show c.function = k.function from congrArg (·.function) h.site, hv] at hn; cases hn
  | leak ho hl hid howner hne hv =>
    obtain ⟨_, he⟩ := h.ends ho hl
    have hfun : c.function = k.function := congrArg (·.function) h.site
    rw [← h.site] at howner hv
    have hdead := h.inv.dead _ (by show _ < c.function.locals.length; rw [hfun]; exact hid) howner fun hlive =>
      (he.only _ hlive).elim (fun h' => hne (by rw [h', hfun])) fun h' => by rw [howner] at h'; cases h'
    rw [hdead] at hv; cases hv

end

end Mir
