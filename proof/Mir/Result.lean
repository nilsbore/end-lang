import Mir.Call

/-!
Before and after a call: what is passed, and what the result is worth to the caller.
-/

namespace Mir
open V

variable {c : Ctx} {m m₂ : Mem} {s s₁ s₀ : State} {extra given : Nat → Nat} {ls : List Loan}

theorem Passed.mut_at {isCaptured : Bool} {args : List Arg} {params : List Param} {ch rd : List Place} (h : Passed c isCaptured s args params ch rd) {i : Nat} {place : Place}
    (hi : args[i]? = some (.mut place)) : place ∈ ch ∧ Clear s place .write ∧ s.carries place = false ∧ place.root.any c.onlyReads = false := by
  induction h generalizing i with
  | nil => simp at hi
  | own _ _ ih | const _ _ _ ih | read _ _ _ _ ih | view _ _ _ _ _ ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih (by simpa using hi)
  | lend _ _ _ _ ih =>
    cases i with
    | zero => simp at hi
    | succ i => obtain ⟨h₁, h₂⟩ := ih (by simpa using hi); exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩
  | «mut» _ _ hc hcar hr _ ih =>
    cases i with
    | zero => simp at hi; subst hi; exact ⟨by simp, hc, hcar, hr⟩
    | succ i => obtain ⟨h₁, h₂⟩ := ih (by simpa using hi); exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩

theorem looks_get {isCaptured : Bool} {args : List Arg} {vs₀ vs : List V} (h : m.looks c isCaptured args vs₀ = .ok vs) {i : Nat} {arg : Arg} {v : V} (ha : args[i]? = some arg)
    (hv : vs[i]? = some v) : ∃ v₀, m.look c isCaptured v₀ arg = .ok v := by
  induction args generalizing i vs₀ vs with
  | nil => simp at ha
  | cons a args ih =>
    cases vs₀ with
    | nil => cases run_pure h; simp at hv
    | cons v₀ vs₀ =>
      obtain ⟨w, h₁, h⟩ := run_ok h
      obtain ⟨ws, h₂, h⟩ := run_ok h
      cases run_pure h
      cases i with
      | zero => simp at ha hv; subst ha; subst hv; exact ⟨v₀, h₁⟩
      | succ i => exact ih h₂ (by simpa using ha) (by simpa using hv)

/-- The address that somebody gets who is called, and what the caller knows about it if something in there comes back. -/
structure Lends (c : Ctx) (m : Mem) (s : State) (loans : List Loan) (o : Way) : Prop where
  open_ : ∃ a, Open c m s a o
  free : (c.core m s).Free o
  given : (∃ l, c.lent l ∧ l.le o) ∨ c.off ≤ o.root
  later : ∀ s₀, Less c s s₀ → (∀ l ∈ loans, ∀ x, l.place.root = some x → Usable s₀ x) → (c.off ≤ o.root → Usable s₀ (o.root - c.off)) ∧ (∀ y, Usable s₀ y → (c.var y).kind = .owned → Via s₀ loans true o y true ⟨c.slot y, []⟩) ∧
    ∀ y b, Usable s₀ y → Has c m y b → Via s₀ loans true o y (c.isPointer y) b

/-- What is true after everything was passed. -/
structure PassOk (c : Ctx) (extra : Nat → Nat) (m : Mem) (s : State) (args : List Arg) (params : List Param) (vs : List V) : Prop where
  inv : ∃ given, Inv c given m s ∧ ∀ a, given a = extra a + occ a (ofList (List.zipWith (fun arg v => if arg.isOwn then v else .nil) args vs))
  takes : args.length = params.length ∧ ∀ (i : Nat) (arg : Arg) (param : Param), args[i]? = some arg → params[i]? = some param → Takes c param arg
  gifts : ∃ ls ch rd, Gifts c m s ls false ch rd args vs
  lends : ∀ loans, (∀ place, .mut place ∈ args → (⟨.at, place⟩ : Loan) ∈ loans) → ∀ (i : Nat) (place : Place) (v : V), args[i]? = some (.mut place) → vs[i]? = some v →
    ∀ a ∈ v.addrs, ∀ o, Points c m o a → Lends c m s loans o

theorem give_sound (h : Inv c extra m s) {args : List Arg} {params : List Param} (n : Nat → Int) (hc : give c false s args params = .ok s₁) :
    (∀ e, m.pass c n false args = .error e → e ≠ .memory) ∧ ∀ m₁ vs, m.pass c n false args = .ok (m₁, vs) → m₁.pending = m.pending ∧ PassOk c extra m₁ s₁ args params vs := by
  obtain ⟨⟨s₂, ch, rd⟩, hc, ha⟩ := ok_bind hc
  obtain ⟨_, ha, hs⟩ := ok_bind ha
  cases ok_pure hs
  obtain ⟨_, hp⟩ := pass_state hc
  obtain ⟨he, hok⟩ := pass_sound h n hc
  obtain ⟨h₁, h₂, h₃⟩ := apart_ok ha
  have hroots : ∀ p ∈ ch ++ rd, ∀ x, p.root = some x → Usable s₁ x := fun p hp x hx => by
    obtain ⟨_, hr⟩ := h₂ p hp; obtain ⟨_, _, hr', hu, _⟩ := read_ok hr; rw [hx] at hr'; cases hr'; exact hu
  have hls : ∀ p ∈ ch ++ rd, (⟨.changes, p⟩ : Loan) ∈ (ch ++ rd).map (⟨.changes, ·⟩) := fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩
  constructor
  · intro e h'
    rcases run_error h' with h' | ⟨⟨m₁, vs₀⟩, hv, h'⟩
    · exact he e h'
    · obtain ⟨hI, _, hg⟩ := hok m₁ vs₀ hv
      rcases run_error h' with h' | ⟨_, _, h'⟩
      · exact (looks_sound hI (Less.refl _) hp h₁ h₂ h₃ ⟨fun p h => hls p (List.mem_append_left _ h), fun p h => ⟨_, hls p (List.mem_append_right _ h)⟩⟩ hroots hg).1 e h'
      · exact (run_no_error h').elim
  · intro m₁ vs h'
    obtain ⟨⟨m₂, vs₀⟩, hv, h'⟩ := run_ok h'
    obtain ⟨vs', hvs, h'⟩ := run_ok h'
    cases run_pure h'
    obtain ⟨hI, hpend, hg⟩ := hok _ vs₀ hv
    obtain ⟨g, hocc⟩ := (looks_sound hI (Less.refl _) hp h₁ h₂ h₃ ⟨fun p h => hls p (List.mem_append_left _ h), fun p h => ⟨_, hls p (List.mem_append_right _ h)⟩⟩ hroots hg).2 vs hvs
    refine ⟨hpend, ⟨_, hI, fun a => by rw [hocc a]⟩, hp.takes, ⟨_, _, _, g⟩, ?_⟩
    intro loans hloans i place v hi hvi a hin o ho
    obtain ⟨hch, hclear, hcar, hreads⟩ := hp.mut_at hi
    obtain ⟨v₀, hlook⟩ := looks_get hvs hi hvi
    obtain ⟨ty, hw⟩ := (h₃ place hch).resolve_right (by simp [hreads])
    have hmem : (⟨.at, place⟩ : Loan) ∈ loans := hloans place (List.mem_iff_getElem?.mpr ⟨i, hi⟩)
    have hu := hroots place (List.mem_append_left _ hch)
    have gift := fun s₀ (h₀ : Less c s₁ s₀) (hr : ∀ x, place.root = some x → Usable s₀ x) =>
      (mut_gift (isCaptured := false) hI h₀ (k := .at) (by nofun) hw hr hclear hcar (by assumption) hmem).2 v hlook
    obtain ⟨w, h₄, h₅, _, x, hux, hgrab⟩ := (gift s₁ (Less.refl _) hu).opens a hin
    cases h₄.points.unique hI.counts ho
    refine ⟨⟨a, h₄.toOpen⟩, h₅, ?_, fun s₀ h₀ hr => ?_⟩
    · cases hgrab with
      | spot hs =>
        rcases hs.starts with hk | ⟨hpx, hh⟩
        · exact .inr (by simp [Site.slot])
        · exact (hI.given x _ hux hpx hh).imp (fun ⟨l, h₁, h₂⟩ => ⟨l, h₁, h₂.le_trans (Way.le_more _ _)⟩) fun h => h
      | function hr _ hpx hh =>
        -- A place that can be changed is no function.
        obtain ⟨v', a', hv', ha', _⟩ := hh
        have := hI.toInv₀.is_data hr hcar (write_lent hw) hux hpx hv'
        rw [not_data ha'] at this; cases this
    · obtain ⟨w', h₆, _⟩ := (gift s₀ h₀ fun x hx => hr _ hmem x hx).opens a hin
      cases h₆.points.unique hI.counts ho
      exact ⟨h₆.usable, h₆.own, h₆.has⟩

theorem Via.more {f g : Bool} {w b : Way} {y : Nat} (h : Via s ls true w y g b) {w' : Way} (hw : w.le w') : Via s ls f w' y g b := by
  refine h.elim (fun h => .inl (h.mono hw (Way.le_refl b))) fun ⟨h₀, h⟩ => .inr ⟨h₀.le_trans hw, h.imp ?_ ?_⟩
  · rintro ⟨k, p, h₁, h₂, h₃⟩
    exact ⟨k, p, h₁, fun _ => h₂ rfl, fun hg => (h₃ hg).imp fun q ⟨h₄, h₅, _⟩ => ⟨h₄, h₅.le_trans hw, fun hk => absurd hk (h₂ rfl)⟩⟩
  · rintro ⟨l, h₁, x, z, k, p, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨l, h₁, x, z, k, p, h₂, h₃, h₄, fun _ => h₅ rfl, fun hg => (h₆ hg).imp fun q ⟨h₇, h₈⟩ => ⟨h₇, h₈.le_trans hw⟩⟩

/-- What a function waits for: the result, which becomes the value of a variable. -/
structure Expects (c : Ctx) (m : Mem) (s : State) (t : Nat) (loans : List Loan) (isMut : Bool) (lent : Way → Prop) : Prop where
  target : t < c.width
  free : c.isOwner t = true → t ∉ s.live
  roots : ∀ l ∈ loans, ∀ x, l.place.root = some x → x ≠ t ∧ Usable ((endLoans c s t).forget t) x
  kind : c.isPointer t = isMut ∧ ((c.var t).kind = .owned ∨ c.isPointer t = true)
  none_ : isMut = false → loans = []
  result : isMut = true → ∀ o, lent o → Lends c m s loans o

/-- What comes back is data, or leads into something that was lent. -/
def Returns (c : Ctx) (m₂ : Mem) (s : State) (m : Mem) (isMut : Bool) (lent : Way → Prop) (v : V) : Prop :=
  if isMut then ∃ a : Address, v = .addr a.1 a.2.1 a.2.2 ∧ ∃ w o, lent o ∧ o.le w ∧ Points c m₂ w a ∧ (∃ u, m₂.at? ⟨a.1, a.2.1⟩ = .ok u ∧ u.isData = true ∧ NoTag u) ∧
    ((c.interest m s).bits w.root → a.2.2 = true)
  else v.isData = true

/-- **After a call, the caller goes on with the result.** Everything that it relies on is still there. -/
theorem Expects.finish {t : Nat} {loans : List Loan} {isMut : Bool} {lent : Way → Prop} (he : Expects c m s t loans isMut lent) (h : Inv c given m s) (hr : Respects (c.interest m s) m m₂)
    {given₂ : Nat → Nat} (h₂ : Inv c given₂ m₂ s) {v : V} (hv : Returns c m₂ s m isMut lent v) (hcount : ∀ a, given₂ a = extra a + if isMut then 0 else occ a v) :
    (∀ e, m₂.store c t v = .error e → e ≠ .memory) ∧ ∀ m', m₂.store c t v = .ok m' → Inv c extra m' (assigned c s t loans) ∧ m'.pending = m₂.pending := by
  have hrc := hr.within (core_within c m s h.bound)
  suffices ValueSound c extra m₂ s t loans (pure (m₂, v)) from this.store he.target he.free he.roots
  cases isMut with
  | false =>
    rw [he.none_ rfl]
    have hk : (c.var t).kind = .owned := he.kind.2.resolve_right (by rw [he.kind.1]; nofun)
    have : (fun a => extra a + occ a v) = given₂ := by funext a; simp [hcount a]
    exact data_sound (.inl hk) (by rw [this]; exact h₂) rfl (by simpa [Returns] using hv)
  | true =>
    have hp : c.isPointer t = true := he.kind.1
    have hkt : (c.var t).kind ≠ .owned := fun h' => by rw [not_pointer h'] at hp; cases hp
    simp only [Returns, if_true] at hv
    obtain ⟨a, rfl, w, o, hlent, hle, hpt, hcontent, hbits⟩ := hv
    obtain ⟨⟨a₀, ho⟩, hfree, hgiven, hlater⟩ := he.result rfl o hlent
    refine ⟨fun e h' => (run_no_error h').elim, fun m' v' h' => ?_⟩
    cases run_pure h'
    refine ⟨rfl, given₂, h₂, fun _ => ⟨fun a => by simp [hcount a, hkt], fun s₀ h₀ hroots => ?_⟩⟩
    obtain ⟨husable, hown, hhas⟩ := hlater s₀ h₀ hroots
    have hus : ∀ {x}, Usable s₀ x → Usable s x := fun hx => h₀.usable _ hx
    have back : ∀ {y b}, Usable s₀ y → Has c m₂ y b → Has c m y b := fun hy hb => (hrc.has h.toInv₀ h₂.counts (hus hy)).mp hb
    have fact : ∀ {q before}, IsFact c m₂ s₀ q before → IsFact c m s q before := fun hq => hrc.fact h.toInv₀ h₂.counts (h₀.toWeaker₀.isFact hq)
    have hroot : c.isRoot o.root := ho.points.1
    have hroot_usable : c.off ≤ w.root → Usable s₀ (w.root - c.off) := by rw [← hle.1]; exact husable
    have unique : ∀ {w'}, Points c m₂ w' a → w' = w := fun h' => h'.unique h₂.counts hpt
    have hsub : ∀ {d}, IsAlone c m₂ s₀ d → IsAlone c m s d := fun ⟨q, hq, x, b, p, hs, e⟩ =>
      ⟨q, h₀.alone q hq, x, b, p, (hrc.spot h.toInv₀ h₂.counts (.inl ⟨h₀.alone q hq, rfl⟩)).mp hs, e⟩
    have hopen : NewOpen c m₂ s₀ loans a w := by
      refine ⟨⟨hpt, hroot_usable, hcontent, fun r hr' => ?_, by rw [← hle.1]; exact ho.var, fun hb => hbits ?_, ho.free.more hle⟩, ⟨?_, ?_, ?_⟩, fun y hy hky => (hown y hy hky).more hle,
        fun y b hy hb => (hhas y b hy (back hy hb)).more hle⟩
      · -- What was data is still data.
        have hvar : (c.core m s).isVar o.root := by
          by_cases hoff : c.off ≤ o.root
          · exact .inr ⟨hoff, (ho.usable hoff).1⟩
          · exact .inl ⟨by omega, ho.var (by omega)⟩
        obtain ⟨u, hu, _⟩ := ho.content
        cases hr₀ : m.loc o.root with
        | none => exact (nothing_there hr₀ ⟨_, follow_weaken ho.points.2, hu⟩).elim
        | some r₀ =>
          obtain ⟨r', h₁, h₂⟩ := hrc.data _ r₀ hvar (by simpa [Ctx.core, Ctx.interest] using hroot) hr₀ (ho.data r₀ hr₀)
          rw [hle.1, hr'] at h₁; cases h₁; exact h₂
      · rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact .inl ⟨h₁, h₂⟩
        · exact .inr ⟨h₁, root_kind (by rw [← hle.1]; exact hroot) h₁, h₂⟩
      · rintro d ((hd | hd) | (hd | ⟨f, hf, before, hb, hreal, x, b, p, hs, rfl⟩)) hle'
        · exact hfree.facts d (.inl (.inl hd)) (hle.le_trans hle')
        · exact hfree.facts d (.inl (.inr (hsub hd))) (hle.le_trans hle')
        · exact hfree.facts d (.inr (.inl hd)) (hle.le_trans hle')
        · have hmem : f.1 ∈ s.cases.map (·.1) := List.mem_map.mpr ⟨f, h₀.cases f hf, rfl⟩
          have hreal' := hrc.real h.toInv₀ h₂.counts hmem hb hreal
          exact hfree.facts _ (.inr (.inr ⟨f, h₀.cases f hf, before, hb, hreal', x, b, p, (hrc.spot h.toInv₀ h₂.counts (.inr ⟨hmem, hb, hreal'⟩)).mp hs, rfl⟩)) (hle.le_trans hle')
      · rintro d (hd | ⟨x, u, hx, hk, hu, rfl, hwhy⟩)
        · exact (hfree.still d (.inl hd)).mono hle (Way.le_refl d)
        · refine Sep.mono ?_ hle (Way.le_refl _)
          obtain ⟨u₀, hu₀⟩ := h.some_ x (hus hx).1
          refine hfree.still _ (.inr (.inr ⟨x, u₀, hus hx, hk, hu₀, rfl, ?_⟩))
          rcases hwhy with hd | ⟨q, before, hq, hj⟩
          · have := hrc.value h.toInv₀ (hus hx) hu hd
            rw [hu₀] at this; cases this; exact .inl hd
          · exact .inr ⟨q, before, fact hq, hj⟩
      · rintro d (hd | ⟨y, hy, hh⟩)
        · exact ((hfree.way d (.inl hd)).imp (fun h => h.le_trans hle) fun h => h.mono hle (Way.le_refl d))
        · exact ((hfree.way d (.inr ⟨y, hus hy, back hy hh⟩)).imp (fun h => h.le_trans hle) fun h => h.mono hle (Way.le_refl d))
    refine ⟨fun _ => ⟨_, _, _, rfl⟩, fun h' => (by rw [hp] at h'; cases h'), fun h' => (by rw [hp] at h'; cases h'), hroots, ?_, by simp [V.addrs], ?_, ?_, ?_⟩
    · intro a' ha'; simp only [V.addrs, List.mem_singleton] at ha'; subst ha'; exact ⟨w, hopen⟩
    · intro u hu; simp [sourcesOf, hp, V.views] at hu
    · -- What others see is still there, and not in what was lent.
      intro x u u' hx hu hu'
      have hu₀ : u'.refs = [] ∨ m.loc (c.slot x) = some u := by
        by_cases hk : (c.var x).kind = .owned
        · cases hd : u.isData with
          | false => exact .inr (hrc.value h.toInv₀ (hus hx) hu hd)
          | true => simp [sourcesOf, hk, data_views hd] at hu'
        · exact .inr (by rw [← hrc.same (hus hx).1 hk]; exact hu)
      rcases hu₀ with hu₀ | hu₀
      · exact .inl hu₀
      · refine (h.sources x u u' (hus hx) hu₀ hu').imp (fun h => h) fun ⟨w', hs⟩ => ⟨w', (hrc.source h.toInv₀ h₂.counts (hus hx) hu₀ hu' hs).weaken h₀.toWeaker₀ (h₀.tidy h.tidy).linked hx, ?_⟩
        intro a' ha' b hb
        simp only [V.addrs, List.mem_singleton] at ha'; subst ha'
        rw [unique hb]
        exact (hfree.still w' (.inr (.inl ⟨x, u, u', hus hx, hu₀, hu', hs⟩))).mono hle (Way.le_refl w')
    · intro _ a' ha' b hb
      simp only [V.addrs, List.mem_singleton] at ha'; subst ha'
      rw [unique hb, ← hle.1]
      exact hgiven.imp (fun ⟨l, h₁, h₂⟩ => ⟨l, h₁, h₂.le_trans hle⟩) fun h => h

end Mir
