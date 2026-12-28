import Mir.Change

/-!
Looking at a place that the checker allows to read, or to change, does nothing wrong with memory.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

theorem position_usable {c : Context} {s : State} {x : Nat} (h : isPosition c s (.var x) = true) : Usable s x := by
  simp only [isPosition, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1, by simpa using h.1.1.2⟩

/-- What a value at a place points at is there. -/
theorem Holds.there (h : Counts c m extra) {id : Nat} {p : List Step} {v : V} (hr : c.isRoot id) (hv : Holds m (home id) p v) (a : Nat)
    (ha : 0 < occ a v) : ∃ o, m.heap a = some o := by
  obtain ⟨l, hf, hl⟩ := hv
  have := root_of_follow h hr hf hl
  obtain ⟨w, hw, hg⟩ := at_ok hl
  have h₁ := ownersOf_le this hw a
  have h₂ := occ_get hg a
  have h₃ := h.count a
  exact h.there (by omega)

/-- Everything that a variable starts with is there. -/
theorem Inv₀.start (h : Inv₀ c extra m s) {x : Nat} (hx : Usable s x) : ∃ o, m.start c x = .ok o ∧ Fine m o.base := by
  rcases kinds c x with hk | ⟨hk, hp⟩
  · obtain ⟨b, l, hs, hl, hr, hf⟩ := start_way h hx hk
    refine ⟨l, hl, ?_⟩
    have : ∃ v, m.at? l = .ok v := by
      cases hs with
      | own hk =>
        obtain ⟨v, hv⟩ := h.some_ x hx.1
        cases hf; exact ⟨v, at_of (by simpa [Mem.content] using hv) rfl⟩
      | pointer hp hh =>
        obtain ⟨v, a, hv, ha, hpt⟩ := hh
        obtain ⟨w, ho⟩ := h.opens x v a hx hv ha
        obtain ⟨u, hu, _⟩ := ho.content
        cases ho.points.unique h.counts hpt
        have := hpt.2; rw [hf] at this; cases this
        exact ⟨u, hu⟩
    obtain ⟨v, hv⟩ := this
    obtain ⟨y, hy, _⟩ := at_ok hv
    exact h.counts.fine (root_of_follow h.counts hr hf hv) hy
  · obtain ⟨v, hv⟩ := h.some_ x hx.1
    refine ⟨home (c.slot x), by simp [Mem.start, hp, pure, Except.pure], v, hv, fun a ha => ?_⟩
    rcases h.sources x v v hx hv (by simp [sourcesOf, hk, hp]) with h0 | ⟨w, hw⟩
    · rw [← occ_refs, h0] at ha; simp at ha
    · exact hw.holds.there h.counts hw.root a ha

/-- A step that the checker allows does nothing wrong. -/
theorem step_fine (h : Inv₀ c extra m s) {id : Nat} {o : Loc} (ho : m.start c id = .ok o) {before : List Step} {whole ty : Nat}
    {known : Option (List Nat)} {step : Step} (hw : walk c s id before.reverse = .ok (whole, known)) (hn : next c s whole known step = .ok ty) {loc : Loc}
    (hg : m.go c false o (c.var id).ty before = .ok loc) (hf : Fine m loc.base) :
    ∀ e, m.step c false loc whole step = .error e → e ≠ .memory := by
  have hcases : ∀ f ∈ s.cases, f.1.root = some id → CaseOk c m o id f.1.path f.2 := fun f hf' hr => h.cases f hf' id o hr ho
  have look : ∀ {l₁ : Loc} {e}, Fine m l₁.base → m.at? l₁ = .error e → e ≠ .memory := by
    rintro l₁ e hf' h' rfl
    exact at_fine hf' h'
  have deref : ∀ {e}, m.deref false loc = .error e → e ≠ .memory := by
    intro e h'
    simp only [Mem.deref, bind, Except.bind] at h'
    cases hv : m.at? loc with
    | error e' => rw [hv] at h'; cases h'; exact look hf hv
    | ok v => rw [hv] at h'; cases v with
      | ref a => simp at h'; cases h'
      | num | tag | code | addr | view | nil | cons => cases h'; nofun
  have tag : ∀ {e}, m.tag c whole loc = .error e → e ≠ .memory := by
    intro e h'
    simp only [Mem.tag, bind, Except.bind] at h'
    cases hv : m.at? loc with
    | error e' => rw [hv] at h'; cases h'; exact look hf hv
    | ok v =>
      rw [hv] at h'
      dsimp only at h'
      split at h'
      · split at h' <;> cases h'; nofun
      · cases h'; nofun
  -- The case that the value has is one that the checker knows.
  have found : ∀ {k}, m.tag c whole loc = .ok k → ∀ ks, known = some ks → k ∈ ks := by
    rintro k hk ks rfl
    obtain ⟨t, h₁, h₂⟩ := tag_is hg hk
    exact known_sound hcases hw hg h₁ h₂
  intro e he
  cases step with
  | inside => exact deref he
  | field n => cases he
  | value k n =>
    simp only [Mem.step, bind, Except.bind] at he
    cases hk : m.tag c whole loc with
    | error e' => rw [hk] at he; cases he; exact tag hk
    | ok k' =>
      rw [hk] at he
      dsimp only at he
      split at he
      · cases he
      · rename_i hne
        exfalso; apply hne
        obtain ⟨t, _, h₂⟩ := tag_is hg hk
        obtain ⟨_, cases₀, case₀, h₃, h₄, _⟩ := caseOf_spec h₂
        unfold next at hn
        rw [h₃] at hn
        dsimp only at hn
        split at hn
        · rename_i field hfield
          cases known with
          | none =>
            obtain ⟨h₅, _⟩ := ok_then hn
            have h₅ : cases₀.length = 1 := by simpa using h₅
            have a₁ : k' < cases₀.length := by
              by_cases hlt : k' < cases₀.length
              · exact hlt
              · rw [List.getElem?_eq_none (by omega)] at h₄; cases h₄
            have a₂ : k < cases₀.length := by
              by_cases hlt : k < cases₀.length
              · exact hlt
              · rw [List.getElem?_eq_none (by omega)] at hfield; cases hfield
            omega
          | some ks =>
            obtain ⟨h₅, _⟩ := ok_then hn
            have := List.all_eq_true.mp h₅ k' (found hk ks rfl)
            simpa using this
        · cases hn
  | part ty₂ =>
    simp only [Mem.step, bind, Except.bind] at he
    cases hk : m.tag c whole loc with
    | error e' => rw [hk] at he; cases he; exact tag hk
    | ok k =>
      rw [hk] at he
      obtain ⟨t, h₁, h₂⟩ := tag_ok hk
      have h₁ : ∃ v, m.at? loc = .ok v ∧ v.field 0 = some (.tag t) := by
        cases hv : m.at? loc with
        | error e' => simp only [Mem.tag, bind, Except.bind, hv] at hk; cases hk
        | ok v =>
          obtain ⟨w, hw, hg⟩ := at_ok hv
          obtain ⟨w', hw', hg'⟩ := at_ok h₁
          have : w = w' := by have : m.content loc.base = some w' := hw'; rw [hw] at this; cases this; rfl
          subst this
          refine ⟨v, rfl, ?_⟩
          have : (w.get loc.path).bind (·.get [0]) = some (.tag t) := by rw [← get_append]; exact hg'
          rw [hg] at this
          cases hfield : v.field 0 with
          | none => simp [V.get, hfield] at this
          | some x => simpa [V.get, hfield] using this
      obtain ⟨v, hv, hfield⟩ := h₁
      rw [hv] at he
      simp only [hfield] at he
      split at he
      · cases he
      · rename_i hne
        exfalso; apply hne
        obtain ⟨_, cases₀, case₀, h₃, h₄, h₅⟩ := caseOf_spec h₂
        unfold next at hn
        rw [h₃] at hn
        dsimp only at hn
        split at hn
        · rename_i tag₂ parts hparts
          obtain ⟨h₆, _⟩ := ok_then hn
          have hlt : k < cases₀.length := by
            by_cases hlt : k < cases₀.length
            · exact hlt
            · rw [List.getElem?_eq_none (by omega)] at h₄; cases h₄
          have hin : k ∈ known.getD (List.range cases₀.length) := by
            cases known with
            | none => simpa using hlt
            | some ks => exact found hk ks rfl
          have h₇ := List.all_eq_true.mp h₆ k hin
          simp only [h₄, Option.any_some, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₇
          obtain ⟨part, hp, h₇, _⟩ := h₇
          unfold caseOf
          rw [hparts]
          simp only [List.findIdx?_isSome, List.any_eq_true, decide_eq_true_eq]
          exact ⟨part, hp, by rw [h₇, h₅]⟩
        · cases hn
  | element i =>
    simp only [Mem.step, bind, Except.bind] at he
    have hposition : isPosition c s i = true := by
      unfold next at hn
      split at hn <;> simp_all only [Step.element.injEq, reduceCtorEq]
      all_goals first | (obtain ⟨_, h', _⟩ := ok_bind hn; exact ok_unless h') | cases hn
    cases hi : m.index c i with
    | error e' =>
      rw [hi] at he; cases he
      cases i with
      | const n => simp only [Mem.index] at hi; split at hi <;> cases hi; nofun
      | var x =>
        obtain ⟨v, hv⟩ := h.some_ x (position_usable hposition).1
        simp only [Mem.index, hv] at hi
        cases v with
        | num n => dsimp only at hi; split at hi <;> cases hi; nofun
        | tag | code | addr | view | ref | nil | cons => cases hi; nofun
    | ok n =>
      rw [hi] at he
      dsimp only at he
      have element : ∀ {loc' : Loc} {e}, Fine m loc'.base → m.element loc' n = .error e → e ≠ .memory := by
        intro loc' e hf' h'
        simp only [Mem.element, bind, Except.bind] at h'
        cases hv : m.at? loc' with
        | error e' => rw [hv] at h'; cases h'; exact look hf' hv
        | ok v => rw [hv] at h'; dsimp only at h'; split at h' <;> cases h'; nofun
      split at he
      · cases hd : m.deref false loc with
        | error e' => rw [hd] at he; cases he; exact deref hd
        | ok loc' =>
          rw [hd] at he
          exact element (follow_fine h.counts hf _ _ (deref_ok hd)) he
      · exact element hf he

theorem go_sound (h : Inv₀ c extra m s) {id : Nat} {o : Loc} (ho : m.start c id = .ok o) (hf : Fine m o.base) {path : List Step} {ty : Nat}
    {known : Option (List Nat)} (hw : walk c s id path.reverse = .ok (ty, known)) :
    (∀ e, m.go c false o (c.var id).ty path = .error e → e ≠ .memory) ∧
      ∀ l, m.go c false o (c.var id).ty path = .ok l → Fine m l.base := by
  have key : ∀ (path : List Step) ty known, walk c s id path = .ok (ty, known) →
      (∀ e, m.go c false o (c.var id).ty path.reverse = .error e → e ≠ .memory) ∧
        ∀ l, m.go c false o (c.var id).ty path.reverse = .ok l → Fine m l.base := by
    intro path
    induction path with
    | nil => intro ty known _; exact ⟨fun e h' => (by cases h'), fun l h' => by cases h'; exact hf⟩
    | cons step path ih =>
      intro ty known hw
      simp only [walk] at hw
      obtain ⟨⟨whole, before⟩, h₁, h₂⟩ := ok_bind hw
      obtain ⟨ty', h₃, _⟩ := ok_bind h₂
      obtain ⟨he, hok⟩ := ih whole before h₁
      have hlast := go_last (c := c) (m := m) false o (walk_type (by rw [List.reverse_reverse]; exact h₁)) step (next_type h₃)
      rw [List.reverse_cons, hlast]
      cases hg : m.go c false o (c.var id).ty path.reverse with
      | error e => exact ⟨fun e' h' => (by cases h'; exact he e hg), fun l h' => by cases h'⟩
      | ok loc =>
        simp only [Except.bind]
        refine ⟨step_fine h ho (by rw [List.reverse_reverse]; exact h₁) h₃ hg (hok loc hg), fun l hl => ?_⟩
        obtain ⟨q, _, hq⟩ := step_ok hl
        exact follow_fine h.counts (hok loc hg) q l hq
  simpa using key path.reverse ty known hw

theorem type_of_read {place : Place} {ty : Nat} (hr : Mir.read c s place = .ok ty) : placeType c place = some ty := by
  obtain ⟨id, known, h₁, _, _, h₄⟩ := read_ok hr
  simp [placeType, h₁, walk_type h₄]

theorem bitsOnly_error {v : V} {e : Fault} (h : bitsOnly v = .error e) : e ≠ .memory := by
  unfold bitsOnly at h; split at h <;> cases h; nofun

theorem bitsOnly_ok {v : V} (h : bitsOnly v = .ok ()) : v.isBits = true := by
  unfold bitsOnly at h; split at h
  · assumption
  · cases h

theorem fits_error {b : Bool} {v : V} {e : Fault} (h : fits b v = .error e) : e ≠ .memory := by
  unfold fits at h; split at h
  · exact bitsOnly_error h
  · cases h

theorem fits_ok {b : Bool} {v : V} (h : fits b v = .ok ()) : b = true → v.isBits = true := by
  intro hb; unfold fits at h; rw [if_pos hb] at h; exact bitsOnly_ok h

theorem need_error {b : Bool} {f e : Fault} (h : need b f = .error e) : b = false ∧ e = f := by
  unfold need at h; split at h <;> cases h; rename_i hn; exact ⟨by simpa using hn, rfl⟩

theorem need_ok {b : Bool} {f : Fault} (h : need b f = .ok ()) : b = true := by
  unfold need at h; split at h
  · assumption
  · cases h

/-- What somebody finds at a place that the checker lets them read. -/
theorem read_sound (h : Inv₀ c extra m s) {place : Place} {ty : Nat} (hr : Mir.read c s place = .ok ty) :
    ∃ id o, place.root = some id ∧ Usable s id ∧ m.start c id = .ok o ∧ (∀ e, m.locate c false place = .error e → e ≠ .memory) ∧
      (∀ e, m.read c place = .error e → e ≠ .memory) ∧ ∀ v, m.read c place = .ok v → (∃ p, Fits (c.now m) place.path p ∧ Holds m o p v) ∧
        (c.counted ty = false → v.isBits = true) := by
  obtain ⟨id, known, hroot, hu, _, hw⟩ := read_ok hr
  obtain ⟨o, ho, hf⟩ := h.start hu
  obtain ⟨he, hok⟩ := go_sound h ho hf hw
  have hloc : m.locate c false place = m.go c false o (c.var id).ty place.path := by simp [Mem.locate, hroot, ho, bind, Except.bind]
  refine ⟨id, o, hroot, hu, ho, by rw [hloc]; exact he, ?_, ?_⟩
  · intro e h'
    rcases run_error h' with h' | ⟨l, hl, h'⟩
    · rw [hloc] at h'; exact he e h'
    · rw [hloc] at hl
      rcases run_error h' with h' | ⟨v, hv, h'⟩
      · rintro rfl; exact at_fine (hok l hl) h'
      · rcases run_error h' with h' | ⟨_, _, h'⟩
        · exact fits_error h'
        · exact (run_no_error h').elim
  · intro v h'
    obtain ⟨l, hl, h'⟩ := run_ok h'
    rw [hloc] at hl
    obtain ⟨v', hv, h'⟩ := run_ok h'
    have : v' = v ∧ (c.counted ty = false → v'.isBits = true) := by
      simp only [type_of_read hr, Option.any_some] at h'
      obtain ⟨_, hb, h'⟩ := run_ok h'
      exact ⟨run_pure h', fun hc => fits_ok hb (by simp [hc])⟩
    obtain ⟨rfl, hbits⟩ := this
    obtain ⟨p, h₁, h₂⟩ := go_ok hl
    exact ⟨⟨p, h₁, l, h₂, hv⟩, hbits⟩

theorem Holds.fits {o : Loc} {path : List Step} {ty : Nat} {l : Loc} {v : V} (hg : m.go c false o ty path = .ok l) (hv : m.at? l = .ok v) :
    ∃ p, Fits (c.now m) path p ∧ Holds m o p v := by
  obtain ⟨p, h₁, h₂⟩ := go_ok hg
  exact ⟨p, h₁, l, h₂, hv⟩

theorem go_alone (h : Inv₀ c extra m s) {id : Nat} (hu : Usable s id) {o : Loc} {b : Way} (hb : Starts c m id b) (hbl : m.follow true (home b.root) b.path = .ok o) (rest before : List Step) {loc : Loc} {ty : Nat} (hg : m.go c false o (c.var id).ty before = .ok loc)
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
        obtain ⟨i, b', q, ⟨hi, hb', hfit⟩, hsole⟩ := h.alone _ hin
        simp only [Option.some.injEq] at hi; subst hi
        cases hb'.unique h hu hb
        simp only [Mem.deref, bind, Except.bind]
        cases hv : m.at? loc with
        | error e => rfl
        | ok v =>
          cases v with
          | ref a =>
            obtain ⟨q', hfit', hholds⟩ := Holds.fits hg hv
            obtain ⟨a', ha'⟩ := hsole.1
            have : q' = q := hfit'.unique hfit hholds ((holds_from (follow_weaken hbl)).mpr ha')
            subst this
            have := hsole.2 (b.path ++ q') [] a rfl ((holds_from (follow_weaken hbl)).mp hholds)
            simp [this]
          | num | tag | code | addr | view | nil | cons => rfl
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
theorem write_sound (h : Inv₀ c extra m s) {place : Place} {ty : Nat} (hw : Mir.write c s place = .ok ty) :
    ∃ id b, place.root = some id ∧ Usable s id ∧ Starts c m id b ∧ c.isRoot b.root ∧ Mir.read c s place = .ok ty ∧ (∀ e, m.locate c true place = .error e → e ≠ .memory) ∧
      ∀ loc, m.locate c true place = .ok loc → m.locate c false place = .ok loc ∧ Fine m loc.base ∧
        ∃ p, Fits (c.now m) place.path p ∧ m.follow true (home b.root) (b.path ++ p) = .ok loc := by
  unfold Mir.write at hw
  split at hw
  · cases hw
  · rename_i id hroot
    obtain ⟨hk, h₁⟩ := ok_if hw
    obtain ⟨ty', h₂, h₃⟩ := ok_bind h₁
    obtain ⟨ha, h₄⟩ := ok_if h₃
    cases ok_pure h₄
    have ha : aloneOnTheWay c s id [] place.path = true := by simpa using ha
    obtain ⟨id', known, hr', hu, _, hwalk⟩ := read_ok h₂
    rw [hroot] at hr'; cases hr'
    have hk : (c.var id).kind = .owned ∨ c.isPointer id = true := by
      simp only [Context.onlyReads, Context.isPointer] at hk ⊢
      cases hkind : (c.var id).kind <;> simp_all
    obtain ⟨b, o, hs, ho, hr, hf⟩ := start_way h hu hk
    obtain ⟨o', ho', hfine⟩ := h.start hu
    rw [ho] at ho'; cases ho'
    obtain ⟨he, hok⟩ := go_sound h ho hfine hwalk
    have same := go_alone h hu hs hf place.path [] (loc := o) (ty := (c.var id).ty) rfl rfl ha
    have hloc : ∀ alone, m.locate c alone place = m.go c alone o (c.var id).ty place.path := by intro alone; simp [Mem.locate, hroot, ho, bind, Except.bind]
    refine ⟨id, b, hroot, hu, hs, hr, h₂, ?_, ?_⟩
    · intro e h'; rw [hloc, same] at h'; exact he e h'
    · intro loc h'
      rw [hloc] at h' ⊢
      refine ⟨by rw [← same]; exact h', hok loc (by rw [← same]; exact h'), ?_⟩
      obtain ⟨p, h₅, h₆⟩ := go_ok h'
      exact ⟨p, h₅, by rw [follow_append, hf]; exact h₆⟩

end Mir
