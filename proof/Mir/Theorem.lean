import Mir.Begin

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
  | nil {c : Ctx} : c.off = 0 → Waiting p c []
  | cons {c d : Ctx} {s m given loans} {f : Frame} {fs} : Waiting p c fs → c.toSite = p.site f.function f.off → (∃ symbol, p.functions symbol = some f.function) →
      Inv c given m s → d.outer = c.interest m s → d.mem = m → d.off = c.top → Expects c m s f.target loans d.function.signature.givesMut d.lent →
      Runs (p.context f.function) (assigned (p.context f.function) s f.target loans) f.ops f.last → Waiting p d (f :: fs)

/-- What is true about a program while it runs. -/
structure Holding (p : Program) (k : Config) (c : Ctx) (s : State) : Prop where
  known : ∃ symbol, p.functions symbol = some k.function
  site : c.toSite = k.site p
  inv : Inv c (fun _ => 0) k.mem s
  waiting : Waiting p c k.callers
  state : k.isDone = false ∧ Runs (p.context k.function) s k.ops k.last ∨
    k.isDone = true ∧ k.callers = [] ∧ k.ops = [] ∧ k.last = .return ∧ ∃ fuel, AtEnd c s fuel

theorem Waiting.owns {fs : List Frame} (h : Waiting p c fs) (i : Nat) :
    (((c.function, c.off) :: fs.map fun f => (f.function, f.off)).any fun (f, off) => off ≤ i && i < off + f.locals.length && (f.locals.getD (i - off) default).kind = .owned) = true ↔
      c.isRoot i := by
  have mine : ∀ (c : Ctx), (decide (c.off ≤ i) && decide (i < c.off + c.function.locals.length) && decide ((c.function.locals.getD (i - c.off) default).kind = .owned)) = true ↔
      (c.off ≤ i ∧ i < c.off + c.width ∧ (c.var (i - c.off)).kind = .owned) := fun c => by simp [and_assoc, Context.var]
  induction h with
  | nil h₀ =>
    simp only [List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [mine]
    exact ⟨.inl, fun h => h.elim (fun h => h) fun h => by have := h.1; omega⟩
  | @cons c d s m given loans f fs hw hsite _ _ houter _ hoff _ _ ih =>
    rw [List.any_cons, Bool.or_eq_true, List.map_cons]
    have e : (f.function, f.off) = (c.function, c.off) := by rw [show c.function = f.function from congrArg (·.function) hsite, show c.off = f.off from congrArg (·.off) hsite]
    rw [e]
    refine or_congr (mine d) (ih.trans ⟨fun h => ⟨by rw [hoff]; exact Ctx.isRoot_lt h, by rw [houter]; simpa [Ctx.interest] using h⟩, fun h => ?_⟩)
    have := h.2; rw [houter] at this; simpa [Ctx.interest] using this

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
theorem Promise.sound {isRoot : Nat → Bool} (hroot : ∀ i, isRoot i = true ↔ c.isRoot i) {args : List Arg} {params : List Param} {vs : List V} (h : PassOk c extra m s args params vs)
    {isPointer : Bool} {v : V} (hp : Promise isRoot c.top args vs m m' isPointer v) :
    Respects (c.interest m s) m m' ∧ Inv c (fun a => extra a + if isPointer then 0 else occ a v) m' s ∧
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
  have hres := hp.respects _ hon (fun w a ha hr hw => open_ w a ha ⟨(hroot _).mp hr, hw⟩)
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
theorem constant_sound {t : Nat} {symbol : String} (h : Inv c extra m s) (hc : Mir.op c s (.assign t (.constant symbol)) = .ok s') {isRoot : Nat → Bool} (hroot : ∀ i, isRoot i = true ↔ c.isRoot i)
    {v : V} (hp : Promise isRoot c.top [] [] m m' false v) :
    (∀ e, m'.store c t v = .error e → e ≠ .memory) ∧ ∀ m₂, m'.store c t v = .ok m₂ → Inv c extra m₂ s' := by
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
  have hpass : PassOk c extra m s₁ [] [] [] :=
    ⟨⟨extra, h, fun a => by simp [ofList, occ]⟩, by simp, ⟨[], [], [], ⟨by simp, by simp, by simp, by simp [allSeen]⟩⟩, by simp⟩
  obtain ⟨_, hI, hr⟩ := hp.sound hroot hpass
  have := (data_sound (m := m') (extra := extra) hk hI rfl (by simpa [Returns] using hr)).store ht hfree hroots
  exact ⟨this.1, fun m₂ h₂ => (this.2 m₂ h₂).1⟩

/-- Somebody who has kept a promise gives the result to a caller. -/
theorem promise_sound {o : Op} {t : Nat} {symbol : String} {n : Nat → Int} {vs vs' captured : List V} {v : V} (h : Inv c extra m s) (hc : Mir.op c s o = .ok s') (hpass : m.pass c n false o.request.args = .ok (m', vs))
    (hcalls : Calls m' vs o.request t symbol vs' captured) {isRoot : Nat → Bool} (hroot : ∀ i, isRoot i = true ↔ c.isRoot i)
    (hp : Promise isRoot c.top o.request.args vs m' m₂ (c.isPointer t) v) :
    (∀ e, m₂.store c t v = .error e → e ≠ .memory) ∧ ∀ m₃, m₂.store c t v = .ok m₃ → Inv c extra m₃ s' := by
  obtain ⟨callee, args, rfl, hargs, _⟩ := calls_op hcalls
  obtain ⟨hcalled⟩ := call_checked hc
  rw [hargs] at hpass hp
  obtain ⟨hpend', hok⟩ := (give_sound h n hcalled.give).2 _ _ hpass
  obtain ⟨hres, hI, hr⟩ := hp.sound hroot hok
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
  have go : ∃ s₂, Inv c (fun _ => 0) k.mem s₂ ∧ (target, s₂) ∈ next := by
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
  exact ⟨b.entry, ⟨⟨symbol, hf⟩, h.site, enough_sound hI he, h.waiting, .inl ⟨hd, hruns b (List.mem_iff_getElem?.mpr ⟨_, hb⟩)⟩⟩⟩

theorem Holding.back {k : Config} (hp : p.Accepted) (h : Holding p k d s') (ho : k.ops = []) (hl : k.last = .return) {f : Frame} {fs : List Frame} (hcallers : k.callers = f :: fs) {v : V}
    (hv : k.mem.loc ((k.site p).slot k.function.result) = some v) :
    (∀ e, (k.mem.leave (k.site p)).store (p.site f.function f.off) f.target v = .error e → e ≠ .memory) ∧
      ∀ m', (k.mem.leave (k.site p)).store (p.site f.function f.off) f.target v = .ok m' →
        ∃ c s, Holding p { function := f.function, off := f.off, ops := f.ops, last := f.last, mem := m', callers := fs } c s := by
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
    refine ⟨this.1, fun m' h' => ⟨c, _, ⟨hknown, hsite, (this.2 m' h').1, hw, .inl ⟨rfl, ?_⟩⟩⟩⟩
    rw [show c.toContext = p.context f.function by rw [hsite]; rfl]
    exact hruns

theorem Holding.call (hp : p.Accepted) {k : Config} (h : Holding p k c s) {first : Op} {rest : List Op} {n : Nat → Int} {m : Mem} {vs vs' captured : List V} {target : Nat} {symbol : String} {f : Function}
    {b : Block} {bs : List Block} (ho : k.ops = first :: rest) (hpass : k.mem.pass (k.site p) n false first.request.args = .ok (m, vs)) (hcalls : Calls m vs first.request target symbol vs' captured)
    (hf : p.functions symbol = some f) (hb : f.blocks = b :: bs) (hfit : ∀ place args, first.request = .apply target place args → f.signature.fits args ((k.site p).isPointer target) = true)
    (hholds : f.holds captured = true) (htyped : Typed (p.site f (k.site p).top) (m.enter (p.site f (k.site p).top) vs' captured)) :
    ∃ d s', Holding p { function := f, off := (k.site p).top, ops := b.ops, last := b.end, mem := m.enter (p.site f (k.site p).top) vs' captured,
                        callers := ⟨k.function, k.off, target, rest, k.last⟩ :: k.callers } d s' := by
  obtain ⟨_, s₁, hc, hrest⟩ := h.head ho
  rw [← h.site] at hpass hfit htyped ⊢
  obtain ⟨callee, args, rfl, hargs, hcase⟩ := calls_op hcalls
  have hrest := hrest fun a h' => by obtain ⟨_, h''⟩ := request_panic h'; cases h''; rcases hcase with ⟨h', _⟩ | ⟨_, _, h', _⟩ <;> cases h'
  obtain ⟨hcalled⟩ := call_checked hc
  rw [hargs] at hpass
  obtain ⟨_, hok⟩ := (give_sound h.inv n hcalled.give).2 _ _ hpass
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
  refine ⟨c.called m hcalled.s₁ (p.site f c.top) lent, b.entry, ⟨⟨symbol, hf⟩, rfl, enough_sound hinv henough, ?_, .inl ⟨rfl, hruns b (by rw [hb]; simp)⟩⟩⟩
  refine .cons h.waiting h.site h.known hI₀ rfl rfl rfl (loans := hcalled.loans) (s := hcalled.s₁) ?_ ?_
  · show Expects c m hcalled.s₁ target hcalled.loans f.signature.givesMut lent
    rw [hmut]
    exact hcalled.expects fun hg o ho => hlends (by rw [hmut]; exact hg) hcalled.loans (fun q hq => by rw [hcalled.loansOf, hg]; exact mut_mem hq) o ho
  · have := hcalled.after
    rw [show c.toContext = p.context k.function from h.ctx] at this
    rw [← this]; exact hrest

/-- **Every step keeps everything true.** -/
theorem Holding.next (hp : p.Accepted) {k k' : Config} (h : Holding p k c s) (hn : Next p k k') : ∃ c s, Holding p k' c s := by
  cases hn with
  | settle _ hs => exact ⟨c, s, h.known, h.site, ((settle_sound h.inv).2 _ hs).1, h.waiting, h.state⟩
  | op _ ho hr he =>
    obtain ⟨hd, s₁, hc, hrest⟩ := h.head ho
    rw [← h.site] at he
    exact ⟨c, s₁, h.known, h.site, (op_sound h.inv _ (fun t v e => request_asks hr e) hc).2 _ he, h.waiting, .inl ⟨hd, hrest fun a h' => by rw [hr] at h'; cases h'⟩⟩
  | jump _ ho hd hl hb => exact ⟨c, h.jump hp ho hd hl hb⟩
  | call _ ho hpass hcalls hf hb hfit hholds htyped => exact h.call hp ho hpass hcalls hf hb hfit hholds htyped
  | promise _ ho hpass hcalls _ hprom hs =>
    obtain ⟨hd, s₁, hc, hrest⟩ := h.head ho
    rw [← h.site] at hpass hprom hs
    refine ⟨c, s₁, h.known, h.site, (promise_sound h.inv hc hpass hcalls h.owns hprom).2 _ hs, h.waiting, .inl ⟨hd, hrest fun a h' => ?_⟩⟩
    rw [h'] at hcalls; cases hcalls
  | constant _ ho hr hprom hs =>
    obtain ⟨hd, s₁, hc, hrest⟩ := h.head ho
    rw [← h.site] at hprom hs
    obtain ⟨symbol, rfl⟩ := request_constant hr
    exact ⟨c, s₁, h.known, h.site, (constant_sound h.inv hc h.owns hprom).2 _ hs, h.waiting, .inl ⟨hd, hrest fun a h' => by rw [hr] at h'; cases h'⟩⟩
  | back _ ho hl hcallers hv hs => exact (h.back hp ho hl hcallers hv).2 _ hs
  | done _ ho hl hcallers => exact ⟨c, s, h.known, h.site, h.inv, h.waiting, .inr ⟨rfl, hcallers, ho, hl, h.ends ho hl⟩⟩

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
    exact (promise_sound h.inv hc hpass hcalls h.owns hprom).1 _ hs rfl
  | constant _ ho hr hprom hs =>
    obtain ⟨_, s₁, hc, _⟩ := h.head ho
    rw [← h.site] at hprom hs
    obtain ⟨symbol, rfl⟩ := request_constant hr
    exact (constant_sound h.inv hc h.owns hprom).1 _ hs rfl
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

/-! ## The theorems -/

/-- A program starts with a function that has no parameters. -/
def Program.begin (p : Program) (main : Function) (first : Block) : Config where
  function := main
  off := 0
  ops := first.ops
  last := first.end
  mem := Mem.enter (p.site main 0) ⟨fun _ => none, fun _ => none, 0, []⟩ [] []

theorem Program.Accepted.begin (hp : p.Accepted) {symbol : String} {f : Function} (hf : p.functions symbol = some f) (hparams : f.signature.params = [])
    (hcaptures : f.captures = []) {first : Block} {rest : List Block} (hfirst : f.blocks = first :: rest) : ∃ c s, Holding p (p.begin f first) c s := by
  -- As if it was called by a function without variables.
  let nobody : Ctx := { p.site { (default : Function) with locals := [], captures := [] } 0 with
    outer := ⟨fun _ => False, 0, fun _ => false, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
    mem := ⟨fun _ => none, fun _ => none, 0, []⟩, lent := fun _ => False }
  have no : ∀ {id}, ¬ Usable ({} : State) id := fun h => by simp [Usable] at h
  have hI : Inv nobody (fun _ => 0) ⟨fun _ => none, fun _ => none, 0, []⟩ {} := by
    refine ⟨⟨⟨fun _ _ => rfl, fun _ => rfl, nofun⟩, ⟨nofun, nofun⟩, nofun, nofun, nofun, fun _ h => absurd h no, fun _ _ h => absurd h no, Respects.refl _ _, ⟨nofun, Nat.le_refl _, nofun, nofun, nofun, nofun⟩,
      fun _ _ _ h => absurd h no, fun _ _ _ h => absurd h no, fun _ _ _ _ h => absurd h no, fun _ _ h => absurd h no, fun _ _ _ h => absurd h no, nofun, nofun, ?_, ?_, nofun, fun _ _ h => absurd h no⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    · rintro q before h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · rintro q before h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  obtain ⟨first', rest', hb', hfits, henough, hruns⟩ := hp.of hf
  rw [hfirst] at hb'; cases hb'
  have hpass : PassOk nobody (fun _ => 0) ⟨fun _ => none, fun _ => none, 0, []⟩ {} [] [] [] :=
    ⟨⟨_, hI, fun a => by simp [ofList, occ]⟩, by simp, ⟨[], [], [], ⟨by simp, by simp, by simp, by simp [allSeen]⟩⟩, by simp⟩
  obtain ⟨lent, hinv, _⟩ := begin_sound hpass hfits (args' := []) (vs' := []) (captured := []) (.inl ⟨rfl, rfl, rfl, hcaptures⟩) (by simp [hparams]) (by simp [Function.holds, hcaptures])
    (site := p.site f 0) rfl rfl (hp.empty _ _ · hf) (fun id v hid _ hc hv => by
      simp only [Mem.enter] at hv
      rw [if_pos (by simp only [Site.slot, Site.top]; omega)] at hv
      simp [show (p.site f 0).function.captures = [] from hcaptures] at hv
      rw [← hv.2]; rfl)
  exact ⟨_, first.entry, ⟨⟨symbol, hf⟩, rfl, enough_sound hinv henough, .nil rfl, .inl ⟨rfl, hruns first (by rw [hfirst]; simp)⟩⟩⟩

theorem fine_always (hp : p.Accepted) {k k' : Config} (h : ∃ c s, Holding p k c s) (hsteps : Steps p k k') : ∃ c s, Holding p k' c s := by
  induction hsteps with
  | refl => exact h
  | step _ hn ih => obtain ⟨c, s, h⟩ := ih; exact h.next hp hn

/-- **A program whose functions the checker accepts never does anything wrong with memory**, however long it runs, and however deep its functions call each other.
Functions that nobody has checked have to keep their `Promise`. -/
theorem never_wrong (hp : p.Accepted) {symbol : String} {main : Function} (hmain : p.functions symbol = some main) (hparams : main.signature.params = [])
    (hcaptures : main.captures = []) {first : Block} {rest : List Block} (hfirst : main.blocks = first :: rest) {k : Config} (hsteps : Steps p (p.begin main first) k) : ¬ GoesWrong p k := by
  obtain ⟨c, s, h⟩ := fine_always hp (hp.begin hmain hparams hcaptures hfirst) hsteps
  exact h.right hp

/-- **At the end, only the result still owns something.** Each object that is left has exactly the owners that the result and other objects are. -/
theorem never_leaks (hp : p.Accepted) {symbol : String} {main : Function} (hmain : p.functions symbol = some main) (hparams : main.signature.params = [])
    (hcaptures : main.captures = []) {first : Block} {rest : List Block} (hfirst : main.blocks = first :: rest) {k : Config} (hsteps : Steps p (p.begin main first) k)
    (hdone : k.isDone = true) (hpend : k.mem.pending = []) (hown : (k.function.locals.getD k.function.result default).kind = .owned) :
    ∃ v, k.mem.loc (k.off + k.function.result) = some v ∧ ∀ a, k.mem.count a = occ a v + sum k.mem.size (ownersAt k.mem a) := by
  obtain ⟨c, s, h⟩ := fine_always hp (hp.begin hmain hparams hcaptures hfirst) hsteps
  rcases h.state with ⟨hd, _⟩ | ⟨_, hcallers, ho, hl, fuel, he⟩
  · rw [hdone] at hd; cases hd
  · obtain ⟨_, hknown⟩ := h.known
    obtain ⟨_, _, _, hfits, _⟩ := hp.of hknown
    have hfun : c.function = k.function := congrArg (·.function) h.site
    have hoff : c.off = k.off := congrArg (·.off) h.site
    obtain ⟨v, hv⟩ := h.inv.some_ _ he.usable.1
    refine ⟨v, by rw [← hfun, ← hoff]; exact hv, fun a => ?_⟩
    have hw := h.waiting
    rw [hcallers] at hw
    cases hw with
    | nil h₀ =>
      simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq] at hfits
      have hend := owners_end h.inv (by show c.function.result < c.function.locals.length; rw [hfun]; exact hfits.1.1.1.2) he.only hv a
      rw [if_pos (by show (c.function.locals.getD c.function.result default).kind = _; rw [hfun]; exact hown)] at hend
      rw [h.inv.counts.count a]
      unfold owners
      rw [hpend, show c.top = c.width by show c.off + _ = _; omega]
      simp only [h₀, Nat.zero_add] at hend
      rw [hend]; simp

end

def Module.table (m : Module) : Table := ⟨m.types, (m.signatures.lookup ·), m.capturesOf⟩

/-- The program that these modules are. Functions that are in none of them have to keep their `Promise`. -/
def linked (modules : List Module) : Program where
  table symbol := ((definer modules symbol).map (·.1.table)).getD {}
  functions symbol := (definer modules symbol).map (·.2)

theorem lookup_mem {l : List (String × Signature)} {symbol : String} {signature : Signature} (h : l.lookup symbol = some signature) : (symbol, signature) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      have : symbol = a := by simpa using he
      subst this; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- **If `mircheck` finds no mistake in the modules of a program, the theorems are about it.** -/
theorem linked_accepted {modules : List Module} (h : ∀ m ∈ modules, m.check = []) (hlink : link modules = []) : (linked modules).Accepted := by
  have found : ∀ {symbol f}, (linked modules).functions symbol = some f → ∃ m ∈ modules, definer modules symbol = some (m, f) ∧ f.symbol = symbol ∧
      m.functions.find? (·.symbol = symbol) = some f ∧ (linked modules).table f.symbol = m.table := by
    intro symbol f h
    obtain ⟨⟨m, f'⟩, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd' := hd
    unfold definer at hd'
    obtain ⟨m', hm, h₁⟩ := List.exists_of_findSome?_eq_some hd'
    obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.mp h₁
    cases e
    have hs : f'.symbol = symbol := by simpa using List.find?_some hg
    exact ⟨m, hm, hd, hs, hg, by simp [linked, hs, hd]⟩
  have checked : ∀ {m}, m ∈ modules → (∀ ty ∈ m.types.toList, ty.size = 0 → ty.counted = false) ∧ ∀ f ∈ m.functions, m.checkFunction f = .ok () := by
    intro m hm
    have hc := h m hm
    simp only [Module.check, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filterMap_eq_nil_iff, List.filter_eq_nil_iff] at hc
    refine ⟨fun ty hty h₀ => by simpa [h₀] using hc.1 ty hty, fun f hf => ?_⟩
    have := hc.2 f hf
    cases hx : m.checkFunction f with
    | ok u => rfl
    | error e => simp only [hx] at this; cases this
  -- What a module believes about a function.
  have believes : ∀ {m}, m ∈ modules → ∀ {symbol other f signature}, definer modules symbol = some (other, f) → m.signatures.lookup symbol = some signature →
      signature.agrees f.signature = true ∧ ((m.capturesOf symbol).getD []).length = f.captures.length := by
    intro m hm symbol other f signature hd hl
    have hin := lookup_mem hl
    have := List.flatMap_eq_nil_iff.mp hlink m hm
    rw [List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at this
    have := this.1 _ hin
    simp only [hd] at this
    split at this
    · cases this
    · rename_i h₁
      split at this
      · cases this
      · rename_i h₂
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h₁
        exact ⟨h₁.1, by simpa using congrArg List.length (Classical.not_not.mp h₂)⟩
  refine ⟨fun symbol f h => ?_, fun name g symbol f signature hg hf hs => ?_, fun name g ty hg h => ?_⟩
  · obtain ⟨m, hm, _, _, hfind, ht⟩ := found h
    obtain ⟨_, _, h₂⟩ := ok_bind ((checked hm).2 f (List.mem_of_find?_eq_some hfind))
    unfold Program.context; rw [ht]; exact h₂
  · obtain ⟨m, hm, _, _, _, ht⟩ := found hg
    obtain ⟨_, _, hd, _⟩ := found hf
    rw [ht] at hs
    refine (believes hm hd hs).imp_right fun hlen he => ?_
    rw [ht] at he
    have he : (m.capturesOf symbol).getD [] = [] := List.isEmpty_iff.mp he
    rw [he] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  · obtain ⟨m, hm, _, _, _, ht⟩ := found hg
    rw [ht] at h ⊢
    show (m.types.getD ty default).counted = false
    have h : (m.types.getD ty default).size = 0 := h
    by_cases hlt : ty < m.types.size
    · have hget : m.types.getD ty default = m.types[ty] := by simp [Array.getD, hlt]
      rw [hget] at h ⊢
      exact (checked hm).1 m.types[ty] (by simp) h
    · simp [Array.getD, hlt]; rfl

end Mir
