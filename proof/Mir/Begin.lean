import Mir.Return

/-!
A checked call makes everything true that the function relies on which it calls.
-/

namespace Mir
open V

variable {p : Program} {c d : Ctx} {m m' m₂ : Mem} {s s' s₁ : State} {extra given : Nat → Nat} {ls : List Loan}

/-- What is passed when somebody is called. -/
def Callee.passed (callee : Callee) (args : List Arg) : List Arg := callee.lent ++ args

/-- What a checked call is about. -/
structure Called (c : Ctx) (s s' : State) (t : Nat) (callee : Callee) (args : List Arg) where
  signature : Signature
  s₁ : State
  params : List Param
  loans : List Loan
  known : signatureOf c s callee = .ok signature
  give : Mir.give c false s (callee.passed args) params = .ok s₁
  loansOf : loans = if signature.givesMut then (args.filterMap (·.mut?)).map (⟨.at, ·⟩) else []
  kind : c.isPointer t = signature.givesMut ∧ ((c.var t).kind = .owned ∨ c.isPointer t = true)
  target : t < c.width
  free : c.isOwner t = true → t ∉ s₁.live
  roots : ∀ l ∈ loans, ∀ x, l.place.root = some x → x ≠ t ∧ Usable ((endLoans c s₁ t).forget t) x
  after : s' = assigned c s₁ t loans
  paramsOf : (∀ place, callee ≠ .value place) → params = signature.params

theorem call_checked {t : Nat} {callee : Callee} {args : List Arg} (hc : Mir.op c s (.assign t (.call callee args)) = .ok s') : Nonempty (Called c s s' t callee args) := by
  obtain ⟨s₁, loans, hv, ht, hfree, hlent, hroots, rfl⟩ := assign_ok hc
  simp only [Mir.value] at hv
  obtain ⟨signature, hsig, hv⟩ := ok_bind hv
  obtain ⟨s₂, hcall, hv⟩ := ok_bind hv
  obtain ⟨_, _, hv⟩ := ok_bind hv
  obtain ⟨_, hk, hv⟩ := ok_bind hv
  obtain ⟨_, _, hv⟩ := ok_bind hv
  cases ok_pure hv
  have hk := ok_unless hk
  have kind_ : c.isPointer t = signature.givesMut ∧ ((c.var t).kind = .owned ∨ c.isPointer t = true) := by
    cases hkind : (c.var t).kind with
    | owned => simp [hkind] at hk; simp [Context.isPointer, hkind, hk]
    | borrowed => simp [hkind] at hk
    | pointer => simp [hkind] at hk; simp [Context.isPointer, hkind, hk, hlent hkind]
  have give_ : ∃ params, Mir.give c false s (callee.passed args) params = .ok s₁ ∧ ((∀ place, callee ≠ .value place) → params = signature.params) := by
    cases callee with
    | value place =>
      simp only [Mir.call] at hcall
      obtain ⟨ty, _, hcall⟩ := ok_bind hcall
      exact ⟨_, hcall, fun h => absurd rfl (h place)⟩
    | func symbol => exact ⟨_, hcall, fun _ => rfl⟩
    | panic => exact ⟨_, hcall, fun _ => rfl⟩
  obtain ⟨params, hgive, hparams⟩ := give_
  exact ⟨⟨signature, s₁, params, _, hsig, hgive, rfl, kind_, ht, hfree, hroots, rfl, hparams⟩⟩

theorem mut_mem {args : List Arg} {place : Place} (h : .mut place ∈ args) : (⟨.at, place⟩ : Loan) ∈ (args.filterMap (·.mut?)).map (⟨.at, ·⟩) :=
  List.mem_map.mpr ⟨place, List.mem_filterMap.mpr ⟨_, h, rfl⟩, rfl⟩

theorem Via.fewer {f g : Bool} {w b : Way} {y : Nat} {ls' : List Loan} (h : Via s ls f w y g b) (hl : ∀ l ∈ ls, l ∈ ls') : Via s ls' f w y g b :=
  h.imp (fun h => h) fun ⟨h₀, h⟩ => ⟨h₀, h.imp (fun ⟨k, p, h₁, h₂⟩ => ⟨k, p, hl _ h₁, h₂⟩) fun ⟨l, h₁, h₂⟩ => ⟨l, hl l h₁, h₂⟩⟩

theorem Lends.fewer {o : Way} {ls' : List Loan} (h : Lends c m s ls o) (hl : ∀ l ∈ ls, l ∈ ls') : Lends c m s ls' o where
  open_ := h.open_
  free := h.free
  given := h.given
  later s₀ h₀ hr := by
    obtain ⟨h₁, h₂, h₃⟩ := h.later s₀ h₀ fun l hin => hr l (hl l hin)
    exact ⟨h₁, fun y hy hk => (h₂ y hy hk).fewer hl, fun y b hy hh => (h₃ y b hy hh).fewer hl⟩

/-- What the caller waits for. -/
theorem Called.expects {t : Nat} {callee : Callee} {args : List Arg} (h : Called c s s' t callee args) {lent : Way → Prop}
    (hl : h.signature.givesMut = true → ∀ o, lent o → Lends c m h.s₁ h.loans o) : Expects c m h.s₁ t h.loans h.signature.givesMut lent :=
  ⟨h.target, h.free, h.roots, h.kind, fun hg => by rw [h.loansOf, hg]; rfl, hl⟩

theorem view_seen {v w u : V} (hw : w ∈ v.toList) (hd : w.isData = true ∨ ∃ x, w = .view x) (hu : u ∈ w.seen :: w.seen.views) : w = u ∧ w.isData = true ∨ u ∈ v.views := by
  rcases hd with hd | ⟨x, rfl⟩
  · have hs : w.seen = w := by cases w <;> first | rfl | cases hd
    rw [hs, data_views hd] at hu
    simp only [List.mem_singleton] at hu
    exact .inl ⟨hu.symm, hd⟩
  · refine .inr (toList_views v hw ?_)
    simpa [V.seen, V.views] using hu

theorem code_view {v : V} {symbol : String} {captured : List V} (hc : m.code v = .ok (symbol, captured)) :
    (v = .code symbol ∧ captured = []) ∨ (∃ a k rest, v = .ref a ∧ m.heap a = some ⟨k, .cons (.code symbol) rest⟩ ∧ captured = rest.toList) ∨
      ∃ rest, v = .cons (.code symbol) rest ∧ captured = rest.toList := by
  unfold Mem.code at hc
  split at hc
  · cases hc; exact .inl ⟨rfl, rfl⟩
  · split at hc
    · rename_i ho; cases hc; exact .inr (.inl ⟨_, _, _, rfl, ho, rfl⟩)
    · cases hc
    · cases hc
  · cases hc; exact .inr (.inr ⟨_, rfl, rfl⟩)
  · cases hc

theorem code_addrs (hdata : ∀ a o, m.heap a = some o → o.val.isData = true) {v : V} {symbol : String} {captured : List V} (hc : m.code v = .ok (symbol, captured)) :
    (captured.flatMap (·.addrs)).Sublist v.addrs := by
  rcases code_view hc with ⟨_, rfl⟩ | ⟨a, k, rest, _, ho, rfl⟩ | ⟨rest, rfl, rfl⟩
  · exact List.nil_sublist _
  · have hd := hdata a _ ho
    simp only [V.isData, Bool.true_and] at hd
    have := toList_addrs rest
    rw [data_addrs hd] at this
    rw [List.eq_nil_of_sublist_nil this]; exact List.nil_sublist _
  · exact toList_addrs rest

theorem Holds.field_ {o : Loc} {q : List Step} {v u : V} {n : Nat} (h : Holds m o q v) (hf : v.field n = some u) : Holds m o (q ++ [.field n]) u := by
  obtain ⟨l, hl, hv⟩ := h
  obtain ⟨x, hx, hg⟩ := at_ok hv
  refine ⟨⟨l.base, l.path ++ [n]⟩, by rw [follow_append, hl]; rfl, ?_⟩
  have hget : x.get (l.path ++ [n]) = some u := by rw [get_append, hg]; simp [V.get, hf]
  simp [Mem.at?, hx, hget, pure, Except.pure]

theorem Holds.inside_ {o : Loc} {q : List Step} {a : Nat} {x : Obj} (h : Holds m o q (.ref a)) (ho : m.heap a = some x) : Holds m o (q ++ [.inside]) x.val := by
  obtain ⟨l, hl, hv⟩ := h
  refine ⟨⟨.obj a, []⟩, ?_, by simp [Mem.at?, Mem.content, ho, V.get, pure, Except.pure]⟩
  rw [follow_append, hl]
  show m.follow false l [.inside] = _
  simp only [Mem.follow, hv]
  rfl

/-- What a function has captured is where the function is. -/
theorem code_holds {o : Loc} {q : List Step} {v : V} {symbol : String} {captured : List V} (h : Holds m o q v) (hc : m.code v = .ok (symbol, captured)) {w : V} (hw : w ∈ captured) :
    ∃ e, Holds m o (q ++ e) w := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hw
  rcases code_view hc with ⟨_, rfl⟩ | ⟨a, k, rest, rfl, ho, rfl⟩ | ⟨rest, rfl, rfl⟩
  · simp at hn
  · have h₁ := (h.inside_ ho).field_ (n := n + 1) (u := w) (field_toList rest n hn)
    exact ⟨_, by rw [List.append_assoc] at h₁; exact h₁⟩
  · exact ⟨_, h.field_ (n := n + 1) (u := w) (field_toList rest n hn)⟩

theorem code_refs {v : V} {symbol : String} {captured : List V} (hr : v.refs = []) (hc : m.code v = .ok (symbol, captured)) {w : V} (hw : w ∈ captured) : w.refs = [] := by
  rcases code_view hc with ⟨_, rfl⟩ | ⟨a, k, rest, rfl, _⟩ | ⟨rest, rfl, rfl⟩
  · cases hw
  · cases hr
  · exact toList_refs rest (by simpa [V.refs] using hr) hw

/-- Where something is that a caller can see, for whoever is called. -/
theorem NewSource.seen {all v : V} {w : Way} (h : NewSource c m s ls all v w) : (∀ a, (c.interest m s).alone a → ¬ w.le a) ∧ ∀ a, (c.interest m s).way a → a.le w ∨ Sep w a :=
  ⟨h.alone, fun a ha => ha.elim (h.outer a) fun ⟨y, hy, hh⟩ => (h.others y a hy hh).symm.imp (·.1) fun h => h⟩

/-- **The start of a function.** `vs'` are its arguments, and `captured` what comes with it. -/
theorem begin_sound {args : List Arg} {params : List Param} {vs vs' captured : List V} (h : PassOk c extra m s args params vs) {args' : List Arg} {f : Function} (hfits : f.fits = true)
    -- Either only arguments are passed, or also the function itself.
    (hcase : (args = args' ∧ vs = vs' ∧ captured = [] ∧ f.captures = []) ∨
      ∃ place v symbol, args = .lend place :: args' ∧ vs = v :: vs' ∧ m.code v = .ok (symbol, captured))
    (htakes : args'.length = f.signature.params.length ∧ ∀ (i : Nat) (arg : Arg) (param : Param), args'[i]? = some arg → f.signature.params[i]? = some param → Takes param arg)
    (hholds : f.holds captured = true) {site : Site} (hsite : site.function = f) (hoff : site.off = c.top)
    (hempty : ∀ ty, (site.type ty).size = 0 → site.counted ty = false) (htyped : Typed site (m.enter site vs' captured)) :
    ∃ lent, Inv (c.called m s site lent) extra (m.enter site vs' captured) (start site) ∧
      (f.signature.givesMut = true → ∀ loans, (∀ place, .mut place ∈ args' → (⟨.at, place⟩ : Loan) ∈ loans) → ∀ o, lent o → Lends c m s loans o) := by
  obtain ⟨⟨given, hI, hgiven⟩, _, ⟨ls, ch, rd, g⟩, hlends⟩ := h
  obtain ⟨⟨hlen, hshape⟩, hself, hopens, hsources⟩ := g
  have hd := hI.counts.data
  -- The arguments of the function, among all that is passed.
  have index : ∃ k, ∀ (i : Nat), args'[i]? = args[i + k]? ∧ vs'[i]? = vs[i + k]? := by
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _⟩
    · exact ⟨0, fun i => ⟨rfl, rfl⟩⟩
    · exact ⟨1, fun i => ⟨by simp, by simp⟩⟩
  have hlen' : args'.length = vs'.length := by
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _⟩
    · exact hlen
    · simpa using hlen
  have hsub : ∀ a ∈ vs'.flatMap (·.addrs) ++ captured.flatMap (·.addrs), a ∈ vs.flatMap (·.addrs) := by
    intro a ha
    rcases hcase with ⟨rfl, rfl, rfl, _⟩ | ⟨_, v, _, rfl, rfl, hc⟩
    · simpa using ha
    · simp only [List.flatMap_cons, List.mem_append] at ha ⊢
      exact ha.symm.imp (fun h => (code_addrs hd hc).subset h) fun h => h
  have hseen : ∀ u ∈ allSeen false args' vs', u ∈ allSeen false args vs := by
    intro u hu
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨_, v, _, rfl, rfl, _⟩
    · exact hu
    · simp only [allSeen, List.mem_append]; exact .inr hu
  have sources_ : ∀ u ∈ allSeen false args vs, u.refs = [] ∨ ∃ w : Way, c.isRoot w.root ∧ Holds m (home w.root) w.path u ∧ (∀ a, (c.interest m s).alone a → ¬ w.le a) ∧
      (∀ a, (c.interest m s).way a → a.le w ∨ Sep w a) ∧ ∀ a ∈ vs'.flatMap (·.addrs) ++ captured.flatMap (·.addrs), ∀ b, Points c m b a → Sep w b := by
    intro u hu
    refine (hsources u hu).imp (fun h => h) fun ⟨w, hs, _⟩ => ⟨w, hs.root, hs.holds, hs.seen.1, hs.seen.2, fun a ha b hb => hs.self a ?_ b hb⟩
    rw [addrs_ofList]; exact hsub a ha
  have hflat : (vs'.flatMap (·.addrs) ++ captured.flatMap (·.addrs)).Pairwise fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w' := by
    rcases hcase with ⟨rfl, rfl, rfl, _⟩ | ⟨_, v, _, rfl, rfl, hc⟩
    · simpa using hself
    · rw [List.flatMap_cons, List.pairwise_append] at hself
      rw [List.pairwise_append]
      exact ⟨hself.2.1, hself.1.sublist (code_addrs hd hc), fun a ha b hb w w' hw hw' => (hself.2.2 b ((code_addrs hd hc).subset hb) a ha w' w hw' hw).symm⟩
  have hcap : Captured c m s f captured (vs'.flatMap (·.addrs) ++ captured.flatMap (·.addrs)) := by
    simp only [Function.holds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hholds
    have holds_ : ∀ (k id : Nat) (v : V), f.captures[k]? = some id → captured[k]? = some v →
        ((f.locals.getD id default).kind = .pointer ∧ (f.locals.getD id default).isLent = false ∧ ∃ b k f, v = .addr b k f) ∨
        ((f.locals.getD id default).kind = .pointer ∧ (f.locals.getD id default).isLent = true ∧ ∃ x, v = .view x) ∨ ((f.locals.getD id default).kind = .borrowed ∧ v.isData = true) := by
      intro k id v h₁ h₂
      have := hholds.2 (id, v) (List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_zip_eq_some]; exact ⟨h₁, h₂⟩⟩)
      cases v with
      | addr b k f => simp at this; exact .inl ⟨this.1, this.2, _, _, _, rfl⟩
      | view x => simp at this; exact .inr (.inl ⟨this.1, this.2, _, rfl⟩)
      | _ => simp at this; exact .inr (.inr (by simpa using this))
    refine ⟨hholds.1, fun k id v h₁ h₂ => ?_, fun k id w u h₁ h₂ hp hu => ?_⟩
    · rcases holds_ k id v h₁ h₂ with h | ⟨h, h', _⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨h, h'⟩)
      · exact .inr (.inr h)
    · rcases hcase with ⟨_, _, rfl, _⟩ | ⟨place, v, symbol, rfl, rfl, hc⟩
      · simp at h₂
      have hw : w ∈ captured := List.mem_iff_getElem?.mpr ⟨k, h₂⟩
      have hkind : w.isData = true ∨ ∃ x, w = .view x := by
        rcases holds_ k id w h₁ h₂ with ⟨h, h', _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
        · rcases hp with hp | hp
          · exact absurd h hp
          · rw [h'] at hp; cases hp
        · exact .inr h
        · exact .inl h
      have first : v ∈ allSeen false (.lend place :: args') (v :: vs') := by simp [allSeen, seenIn]
      rcases hkind with hdat | ⟨x, rfl⟩
      · -- It is a part of the function.
        have hs : w.seen = w := by cases w <;> first | rfl | cases hdat
        rw [hs, data_views hdat] at hu
        simp only [List.mem_singleton] at hu; subst hu
        refine (sources_ v first).imp (fun hr => code_refs hr hc hw) fun ⟨w', r₁, r₂, r₃, r₄, r₅⟩ => ?_
        obtain ⟨e, he⟩ := code_holds r₂ hc hw
        exact ⟨w'.more e, r₁, he, fun a ha hle => r₃ a ha ((w'.le_more e).le_trans hle),
          fun a ha => (r₄ a ha).imp (fun h => h.le_trans (w'.le_more e)) fun h => h.mono (w'.le_more e) (Way.le_refl a), fun a ha b hb => (r₅ a ha b hb).mono (w'.le_more e) (Way.le_refl b)⟩
      · refine sources_ u ?_
        have hv : u ∈ v.views := by
          have hu' : u ∈ (V.view x).views := by simpa [V.seen, V.views] using hu
          rcases code_view hc with ⟨_, rfl⟩ | ⟨a, k, rest, _, ho, rfl⟩ | ⟨rest, rfl, rfl⟩
          · cases hw
          · -- There are none on the heap.
            have hd' := hd a _ ho
            simp only [V.isData, Bool.true_and] at hd'
            have := toList_views rest hw hu'
            rw [data_views hd'] at this; cases this
          · simpa [V.views] using toList_views rest hw hu'
        simp [allSeen, seenIn, hv]
  have harr := call_arrives hI hfits hlen' (fun i arg v h₁ h₂ => by obtain ⟨k, hk⟩ := index; exact hshape _ arg v ((hk i).1 ▸ h₁) ((hk i).2 ▸ h₂)) htakes hcap hflat
    (fun a ha => by obtain ⟨w, h₁, h₂, _⟩ := hopens a (hsub a ha); exact ⟨ls, w, h₁, h₂⟩) (fun u hu => sources_ u (hseen u hu)) (extra := extra)
    (fun a => by
      rw [hgiven a]
      rcases hcase with ⟨rfl, rfl, _⟩ | ⟨_, v, _, rfl, rfl, _⟩
      · rfl
      · simp [ofList, occ]) hsite hoff
  refine ⟨_, enter_sound hI harr hempty hd hI.counts.fresh htyped, ?_⟩
  rintro hg loans hloans o ⟨id, v, a, hin, hp, ha, ho⟩
  subst hsite
  have hfits' := hfits
  simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq, hg, if_true, List.all_eq_true] at hfits'
  have hpk : (site.var id).kind = .pointer ∧ (site.var id).isLent = false := by simpa [Context.isPointer] using hp
  rcases List.mem_append.mp hin with hin | hin
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hin
    rw [List.getElem?_zip_eq_some] at hi
    have hlt : i < vs'.length := (List.getElem?_eq_some_iff.mp hi.2).1
    have hid : i = id := by have := hi.1; simp [hlt] at this; exact this
    subst hid
    have hargi : args'[i]? = some (args'[i]'(by rw [hlen']; exact hlt)) := by simp
    have hil : i < site.function.signature.params.length := by rw [← htakes.1, hlen']; exact hlt
    have hlw : i < site.function.locals.length := by
      have := congrArg List.length hfits'.1.1.1.1; rw [List.length_take] at this; omega
    have hparam : site.function.signature.params[i]? = some (site.var i) := by
      rw [← hfits'.1.1.1.1, List.getElem?_take_of_lt hil]; simp [Context.var, List.getD, hlw]
    have ht := htakes.2 i _ _ hargi hparam
    obtain ⟨k, hk⟩ := index
    cases harg : args'[i]'(by rw [hlen']; exact hlt) with
    | «mut» place =>
      rw [harg] at hargi
      -- The function itself is only lent, so its own pointer is not among these.
      refine hlends (loans ++ (args.filterMap (·.mut?)).map (⟨.at, ·⟩)) (fun q hq => List.mem_append_right _ (mut_mem hq)) (i + k) place v ((hk i).1 ▸ hargi) ((hk i).2 ▸ hi.2) a ha o ho |>.fewer ?_
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hl
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
        obtain ⟨x, hx, hxq⟩ := List.mem_filterMap.mp hq
        cases x <;> simp [Arg.mut?] at hxq
        subst hxq
        rcases hcase with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩
        · exact hloans _ hx
        · exact hloans _ (by simpa using hx)
    | own | borrow => rw [harg] at ht; rw [show (site.var i).kind = _ from ht] at hpk; cases hpk.1
    | lend => rw [harg] at ht; rw [ht.2] at hpk; cases hpk.2
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hin
    rw [List.getElem?_zip_eq_some] at hi
    have := hfits'.2 id (List.mem_iff_getElem?.mpr ⟨i, hi.1⟩)
    exact absurd hpk.1 this

end Mir
