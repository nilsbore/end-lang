import Mir.Move

/-!
What somebody gets who is called, or a function without a name that is made. Nothing that one of them can change has to do with another one.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat} {ls : List Loan}

/-- `s'` relies on nothing that `s` did not rely on. An owner can be gone. -/
structure Small (s s' : State) : Prop where
  usable : ∀ x, Usable s' x → Usable s x
  fewer : ∀ l ∈ s'.loans, l ∈ s.loans
  alone : ∀ q ∈ s'.alone, q ∈ s.alone
  cases : ∀ f ∈ s'.cases, f ∈ s.cases

theorem Small.refl (s : State) : Small s s := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem Small.trans {s₁ s₂ s₃ : State} (h₁ : Small s₁ s₂) (h₂ : Small s₂ s₃) : Small s₁ s₃ :=
  ⟨fun x h => h₁.usable x (h₂.usable x h), fun x h => h₁.fewer x (h₂.fewer x h), fun x h => h₁.alone x (h₂.alone x h), fun x h => h₁.cases x (h₂.cases x h)⟩
theorem Less.small (h : Less c s s') : Small s s' := ⟨h.usable, h.fewer, h.alone, h.cases⟩
theorem gone_small (s : State) (id : Nat) : Small s (gone c s id) :=
  ⟨(gone_weaker s id).usable, fun _ hl => invalidate_loans _ _ _ _ (of_filter hl), (gone_weaker (c := c) s id).alone, (gone_weaker (c := c) s id).cases⟩

theorem Clear.small {place : Place} {use : Use} (h : Clear s place use) (hs : Small s s') : Clear s' place use :=
  ⟨fun x l hx hl => h.loans x l (hs.usable x hx) (hs.fewer _ hl), fun q hq => h.alone q (hs.alone q hq), fun hu f hf => h.cases hu f (hs.cases f hf)⟩

theorem Small.carries {place : Place} (h : Small s s') (hc : s.carries place = false) : s'.carries place = false := by
  cases hc' : s'.carries place with
  | false => rfl
  | true =>
    simp only [State.carries, List.any_eq_true] at hc'
    obtain ⟨l, h₁, h₂⟩ := hc'
    have : s.carries place = true := List.any_eq_true.mpr ⟨l, h.fewer l h₁, h₂⟩
    rw [hc] at this; cases this

theorem operand_small {o : Operand} {r : State × Nat × Loans} (h : Mir.operand c s o = .ok r) : Small s r.1 := by
  cases o with
  | const => obtain ⟨_, _, h⟩ := ok_bind h; cases ok_pure h; exact Small.refl s
  | copy place =>
    obtain ⟨_, _, h⟩ := ok_bind h
    split at h
    · obtain ⟨_, h₁, h⟩ := ok_bind h; cases ok_pure h; exact (use_ok h₁).1.small
    · obtain ⟨_, h⟩ := ok_if h; obtain ⟨_, h₁, h⟩ := ok_bind h; cases ok_pure h; exact (look_ok h₁).1.small
  | move id =>
    obtain ⟨_, _, h⟩ := ok_bind h
    obtain ⟨_, h⟩ := ok_if h
    obtain ⟨_, _, h⟩ := ok_bind h
    obtain ⟨_, _, h⟩ := ok_bind h
    obtain ⟨_, h₁, h⟩ := ok_bind h
    cases ok_pure h; exact (use_ok h₁).1.small.trans (gone_small _ _)

/-- What the checker knows about each argument after it has looked at all of them. -/
inductive Passed (c : Context) (isCaptured : Bool) (s : State) : List Arg → List Param → List Place → List Place → Prop where
  | nil : Passed c isCaptured s [] [] [] []
  | own {v param args params ch rd} : param.kind = (if isCaptured then .borrowed else .owned) → Passed c isCaptured s args params ch rd →
      Passed c isCaptured s (.own v :: args) (param :: params) ch rd
  | const {k ty param args params ch rd} : param.kind = .borrowed → isCaptured = false → Passed c isCaptured s args params ch rd →
      Passed c isCaptured s (.borrow (.const k ty) :: args) (param :: params) ch rd
  | read {place param args params ch rd} : param.kind = .borrowed ∧ (isCaptured = true → param.isLent = true) ∧ (param.isLent = true ∨ c.isLent place = false) → Clear s place .read → s.carries place = false → Passed c isCaptured s args params ch rd →
      Passed c isCaptured s (.borrow (.read place) :: args) (param :: params) ch (place :: rd)
  | «mut» {place param args params ch rd} : param.kind = .pointer → param.isLent = false → Clear s place .write → s.carries place = false → place.root.any c.onlyReads = false → Passed c isCaptured s args params ch rd →
      Passed c isCaptured s (.mut place :: args) (param :: params) (place :: ch) rd
  | lend {place param args params ch rd} : param.kind = .pointer → param.isLent = true → Clear s place .write → Passed c isCaptured s args params ch rd →
      Passed c isCaptured s (.lend place :: args) (param :: params) (place :: ch) rd
  | view {place param args params ch rd} : param.kind = .pointer → param.isLent = true → Clear s place .read → s.carries place = false → Passed c isCaptured s args params ch rd →
      Passed c isCaptured s (.lend place :: args) (param :: params) ch (place :: rd)

/-- The first argument, and then the others. -/
theorem pass_next {isCaptured : Bool} {arg : Arg} {args : List Arg} {param : Param} {params : List Param} {ch rd : List Place}
    (hc : Mir.pass c isCaptured s (arg :: args) (param :: params) = .ok (s', ch, rd)) :
    (∃ o s₁, arg = .own o ∧ param.kind = (if isCaptured then .borrowed else .owned) ∧ Mir.whole c s o param.ty = .ok s₁ ∧ Mir.pass c isCaptured s₁ args params = .ok (s', ch, rd)) ∨
      (∀ v, arg ≠ .own v) ∧ ∃ s₁ ch' rd', Less c s s₁ ∧ Mir.pass c isCaptured s₁ args params = .ok (s', ch', rd') ∧
        (Small s₁ s' → Passed c isCaptured s' args params ch' rd' → Passed c isCaptured s' (arg :: args) (param :: params) ch rd) := by
  cases arg with
  | own o =>
    obtain ⟨_, hk, h₁⟩ := ok_bind hc
    obtain ⟨s₁, h₂, h₃⟩ := ok_bind h₁
    exact .inl ⟨o, s₁, rfl, by simpa using ok_unless hk, h₂, h₃⟩
  | borrow i =>
    cases i with
    | const k ty =>
      obtain ⟨_, hk, h₁⟩ := ok_bind hc
      obtain ⟨_, _, h₁⟩ := ok_bind h₁
      obtain ⟨_, _, h₁⟩ := ok_bind h₁
      have hk := ok_unless hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
      exact .inr ⟨by nofun, s, ch, rd, Less.refl s, h₁, fun _ h => .const hk.1 hk.2 h⟩
    | read place =>
      obtain ⟨_, hk, h₁⟩ := ok_bind hc
      obtain ⟨_, _, h₁⟩ := ok_bind h₁
      obtain ⟨_, _, h₁⟩ := ok_bind h₁
      obtain ⟨_, hcar, h₁⟩ := ok_bind h₁
      obtain ⟨s₁, hl, h₁⟩ := ok_bind h₁
      obtain ⟨⟨_, _, _⟩, h₂, h₁⟩ := ok_bind h₁
      cases ok_pure h₁
      have hk := ok_unless hk
      have hcar := ok_unless hcar
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk hcar
      obtain ⟨hless, hclear, _⟩ := look_ok hl
      exact .inr ⟨by nofun, s₁, _, _, hless, h₂, fun hs h => .read ⟨hk.1, fun hcap => hk.2.resolve_left (by simp [hcap]), hcar.2⟩ (hclear.small hs) ((hless.small.trans hs).carries hcar.1) h⟩
  | «mut» place =>
    obtain ⟨_, hk, h₁⟩ := ok_bind hc
    obtain ⟨_, hw, h₁⟩ := ok_bind h₁
    obtain ⟨_, _, h₁⟩ := ok_bind h₁
    obtain ⟨_, hcar, h₁⟩ := ok_bind h₁
    obtain ⟨s₁, hl, h₁⟩ := ok_bind h₁
    obtain ⟨⟨_, _, _⟩, h₂, h₁⟩ := ok_bind h₁
    cases ok_pure h₁
    have hreads : place.root.any c.onlyReads = false := by
      unfold Mir.write at hw
      split at hw
      · cases hw
      · rename_i id hr; obtain ⟨hn, _⟩ := ok_if hw; simpa [hr] using hn
    have hk := ok_unless hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
    obtain ⟨hless, hclear, _⟩ := change_ok hl
    exact .inr ⟨by nofun, s₁, _, _, hless, h₂, fun hs h => .mut hk.1 hk.2 (hclear.small hs) ((hless.small.trans hs).carries (by simpa using ok_unless hcar)) hreads h⟩
  | lend place =>
    obtain ⟨_, hk, h₁⟩ := ok_bind hc
    obtain ⟨_, _, h₁⟩ := ok_bind h₁
    obtain ⟨_, _, h₁⟩ := ok_bind h₁
    have hk := ok_unless hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    split at h₁
    · obtain ⟨s₁, hl, h₁⟩ := ok_bind h₁
      obtain ⟨⟨_, _, _⟩, h₂, h₁⟩ := ok_bind h₁
      cases ok_pure h₁
      obtain ⟨hless, hclear, _⟩ := change_ok hl
      exact .inr ⟨by nofun, s₁, _, _, hless, h₂, fun hs h => .lend hk.1 hk.2 (hclear.small hs) h⟩
    · rename_i hcar
      obtain ⟨s₁, hl, h₁⟩ := ok_bind h₁
      obtain ⟨⟨_, _, _⟩, h₂, h₁⟩ := ok_bind h₁
      cases ok_pure h₁
      obtain ⟨hless, hclear, _⟩ := look_ok hl
      exact .inr ⟨by nofun, s₁, _, _, hless, h₂, fun hs h => .view hk.1 hk.2 (hclear.small hs) ((hless.small.trans hs).carries (by simpa using hcar)) h⟩

theorem pass_state {isCaptured : Bool} {args : List Arg} {params : List Param} {ch rd : List Place} (hc : Mir.pass c isCaptured s args params = .ok (s', ch, rd)) :
    Small s s' ∧ Passed c isCaptured s' args params ch rd := by
  induction args generalizing s params ch rd with
  | nil =>
    cases params with
    | cons => cases hc
    | nil => cases ok_pure hc; exact ⟨Small.refl _, .nil⟩
  | cons arg args ih =>
    cases params with
    | nil => cases hc
    | cons param params =>
      rcases pass_next hc with ⟨o, s₁, rfl, hk, h₂, h₃⟩ | ⟨_, s₁, _, _, hl, h₂, h₃⟩
      · obtain ⟨_, h₄, _⟩ := whole_ok h₂
        obtain ⟨i₁, i₂⟩ := ih h₃
        exact ⟨(operand_small h₄).trans i₁, .own hk i₂⟩
      · obtain ⟨i₁, i₂⟩ := ih h₂
        exact ⟨hl.small.trans i₁, h₃ i₁ i₂⟩

/-- What is given away is data, and the others are not there yet. -/
inductive Given : List Arg → List V → Prop where
  | nil : Given [] []
  | own {o v args vs} : v.isData = true → Given args vs → Given (.own o :: args) (v :: vs)
  | other {arg n args vs} : (∀ o, arg ≠ .own o) → Given args vs → Given (arg :: args) (.num n :: vs)

theorem pass_sound (h : Inv c extra m s) {isCaptured : Bool} {args : List Arg} {params : List Param} (n : Nat → Int) {ch rd : List Place}
    (hc : Mir.pass c isCaptured s args params = .ok (s', ch, rd)) :
    (∀ e, m.owns c n args = .error e → e ≠ .memory) ∧
      ∀ m' vs, m.owns c n args = .ok (m', vs) → Inv c (fun a => extra a + occ a (ofList vs)) m' s' ∧ m'.pending = m.pending ∧ Given args vs := by
  induction args generalizing m s extra n params ch rd with
  | nil =>
    cases params with
    | cons => cases hc
    | nil =>
      cases ok_pure hc
      refine ⟨fun e he => (run_no_error he).elim, fun m' vs he => ?_⟩
      cases run_pure he; exact ⟨by simpa [ofList, occ] using h, rfl, .nil⟩
  | cons arg args ih =>
    cases params with
    | nil => cases hc
    | cons param params =>
      rcases pass_next hc with ⟨o, s₁, rfl, hk, h₂, h₃⟩ | ⟨hno, s₁, _, _, hl, h₂, _⟩
      · obtain ⟨found, h₄, _⟩ := whole_ok h₂
        obtain ⟨he, hok⟩ := operand_sound h (n 0) h₄
        constructor
        · intro e h'
          rcases run_error h' with h' | ⟨⟨m₁, v⟩, hv, h'⟩
          · exact he e h'
          · obtain ⟨hI, _⟩ := hok m₁ v hv
            rcases run_error h' with h' | ⟨_, _, h'⟩
            · exact (ih hI (fun i => n (i + 1)) h₃).1 e h'
            · exact (run_no_error h').elim
        · intro m' vs h'
          obtain ⟨⟨m₁, v⟩, hv, h'⟩ := run_ok h'
          obtain ⟨hI, hp, hd, _⟩ := hok m₁ v hv
          obtain ⟨⟨m₂, vs'⟩, hvs, h'⟩ := run_ok h'
          cases run_pure h'
          obtain ⟨j₁, j₂, j₃⟩ := (ih hI (fun i => n (i + 1)) h₃).2 _ _ hvs
          refine ⟨?_, j₂.trans hp, .own hd j₃⟩
          have : (fun a => extra a + occ a (ofList (v :: vs'))) = fun a => extra a + occ a v + occ a (ofList vs') := by funext a; simp [ofList, occ]; omega
          rw [this]; exact j₁
      · obtain ⟨i₃, i₄⟩ := ih (h.less hl) (fun i => n (i + 1)) h₂
        have hstep : m.owns c n (arg :: args) = (m.owns c (fun i => n (i + 1)) args >>= fun r => pure (r.1, .num (n 0) :: r.2)) := by
          cases arg with
          | own v => exact absurd rfl (hno v)
          | _ => rfl
        rw [hstep]
        refine ⟨fun e he => ?_, fun m' vs he => ?_⟩
        · rcases run_error he with he | ⟨_, _, he⟩
          · exact i₃ e he
          · exact (run_no_error he).elim
        · obtain ⟨⟨m₁, vs'⟩, h₂, he⟩ := run_ok he
          cases run_pure he
          obtain ⟨j₁, j₂, j₃⟩ := i₄ _ _ h₂
          exact ⟨by simpa [ofList, occ] using j₁, j₂, .other hno j₃⟩

/-! ## What the arguments have to do with each other -/

/-- Whether somebody can change what is at a way, after getting what is in a place. -/
inductive Grab (c : Ctx) (m : Mem) (place : Place) (x : Nat) : Way → Prop where
  | spot {b p} : Spot c m place x b p → Grab c m place x (b.more p)
  | function {w} : place.root = some x → place.path = [] → c.isPointer x = false → Has c m x w → Grab c m place x w

theorem Grab.root {place : Place} {x : Nat} {w : Way} (h : Grab c m place x w) : place.root = some x := by
  cases h with
  | spot h => exact h.root
  | function h => exact h

/-- Something in a place and what others can change have nothing in common, if the checker says so. -/
theorem spot_grab (h : Inv₀ c extra m s) {p₁ p₂ : Place} (hno : p₁.overlaps p₂ = false) {u : Use} (h₁ : Quiet s p₁ u) (h₂ : Quiet s p₂ .write) {x₁ x₂ : Nat} (hu₁ : Usable s x₁)
    (hu₂ : Usable s x₂) {b₁ : Way} {q₁ : List Step} (hs₁ : Spot c m p₁ x₁ b₁ q₁) {w₂ : Way} (hs₂ : Grab c m p₂ x₂ w₂) : Sep (b₁.more q₁) w₂ := by
  have hl := h.tidy.linked
  by_cases hx : x₁ = x₂
  · subst hx
    cases hs₂ with
    | @spot b₂ q₂ hs₂ =>
      cases hs₁.starts.unique h hu₁ hs₂.starts
      refine Classical.byContradiction fun hn => ?_
      have hcomp : q₁ <+: q₂ ∨ q₂ <+: q₁ := (not_sep hn).imp Way.more_le_more.mp Way.more_le_more.mp
      have := overlaps_of (r := some x₁) hs₁.fits hs₂.fits hcomp
      have e₁ := hs₁.root; have e₂ := hs₂.root
      obtain ⟨r₁, path₁⟩ := p₁; obtain ⟨r₂, path₂⟩ := p₂
      dsimp only at e₁ e₂; subst e₁; subst e₂
      rw [this] at hno; cases hno
    | function hr hp _ _ =>
      have e₁ := hs₁.root
      obtain ⟨r₁, path₁⟩ := p₁; obtain ⟨r₂, path₂⟩ := p₂
      dsimp only at e₁ hr hp; subst e₁; subst hr; subst hp
      rw [overlaps_all] at hno; cases hno
  · cases hs₂ with
    | @spot b₂ q₂ hs₂ =>
      rcases hs₁.starts with hk₁ | ⟨hp₁, hh₁⟩ <;> rcases hs₂.starts with hk₂ | ⟨hp₂, hh₂⟩
      · exact sep_roots fun e => hx (slot_inj e)
      · exact (((h.own x₂ b₂ x₁ hu₂ hu₁ hh₂ hk₁).apart hl hu₂ h₁ (.inr rfl) hs₁.root hs₁.fits).mono (b₂.le_more q₂) (Way.le_refl _)).symm
      · exact ((h.own x₁ b₁ x₂ hu₁ hu₂ hh₁ hk₂).apart hl hu₁ h₂ (.inr rfl) hs₂.root hs₂.fits).mono (b₁.le_more q₁) (Way.le_refl _)
      · rcases h.pairs x₁ b₁ x₂ b₂ hu₁ hu₂ hx hh₁ hh₂ with hf | ⟨hf, _⟩
        · rw [hp₂] at hf; exact (hf.apart hl hu₁ h₂ (.inr rfl) hs₂.root hs₂.fits).mono (b₁.le_more q₁) (Way.le_refl _)
        · rw [hp₁] at hf; exact ((hf.apart hl hu₂ h₁ (.inr rfl) hs₁.root hs₁.fits).mono (b₂.le_more q₂) (Way.le_refl _)).symm
    | function hr hp hpx hh₂ =>
      rcases hs₁.starts with hk₁ | ⟨hp₁, hh₁⟩
      · exact ((h.own x₂ w₂ x₁ hu₂ hu₁ hh₂ hk₁).apart hl hu₂ h₁ (.inr rfl) hs₁.root hs₁.fits).symm
      · rcases h.pairs x₁ b₁ x₂ w₂ hu₁ hu₂ hx hh₁ hh₂ with hf | ⟨hf, _⟩
        · exact (hf.whole hl hu₁ h₂ (.inr rfl) hr hp).mono (b₁.le_more q₁) (Way.le_refl _)
        · rw [hp₁] at hf; exact (hf.apart hl hu₂ h₁ (.inr rfl) hs₁.root hs₁.fits).symm

theorem overlaps_symm (a b : Place) : a.overlaps b = b.overlaps a := by
  have key : ∀ p q : List Step, relation p q = .disjoint → relation q p = .disjoint := by
    intro p
    induction p with
    | nil => intro q h; simp [relation] at h
    | cons s p ih =>
      intro q h
      cases q with
      | nil => simp [relation] at h
      | cons t q =>
        cases s <;> cases t <;> simp only [relation] at h ⊢ <;> (repeat' (split at h)) <;>
          first | exact ih _ h | (simp_all; done) | (rename_i h'; simp [Ne.symm h']; done) | (simp_all; exact fun e => absurd e.symm (by assumption)) | (simp_all [eq_comm]; done)
  have both : (relation (bare a.path) (bare b.path) = .disjoint) ↔ (relation (bare b.path) (bare a.path) = .disjoint) := ⟨key _ _, key _ _⟩
  unfold Place.overlaps
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, both, eq_comm (a := a.root)]

theorem grabs_apart (h : Inv₀ c extra m s) {p₁ p₂ : Place} (hno : p₁.overlaps p₂ = false) (h₁ : Quiet s p₁ .write) (h₂ : Quiet s p₂ .write) {x₁ x₂ : Nat} (hu₁ : Usable s x₁)
    (hu₂ : Usable s x₂) {w₁ w₂ : Way} (hs₁ : Grab c m p₁ x₁ w₁) (hs₂ : Grab c m p₂ x₂ w₂) : Sep w₁ w₂ := by
  cases hs₁ with
  | spot hs₁ => exact spot_grab h hno h₁ h₂ hu₁ hu₂ hs₁ hs₂
  | function hr₁ hp₁ hpx₁ hh₁ =>
    cases hs₂ with
    | spot hs₂ => exact (spot_grab h (by rw [overlaps_symm]; exact hno) h₂ h₁ hu₂ hu₁ hs₂ (.function hr₁ hp₁ hpx₁ hh₁)).symm
    | function hr₂ hp₂ hpx₂ hh₂ =>
      have hx : x₁ ≠ x₂ := by
        rintro rfl
        obtain ⟨r₁, path₁⟩ := p₁; obtain ⟨r₂, path₂⟩ := p₂
        dsimp only at hr₁ hr₂ hp₁ hp₂; subst hr₁; subst hr₂; subst hp₁; subst hp₂
        rw [overlaps_all] at hno; cases hno
      rcases h.pairs x₁ w₁ x₂ w₂ hu₁ hu₂ hx hh₁ hh₂ with hf | ⟨hf, _⟩
      · exact hf.whole h.tidy.linked hu₁ h₂ (.inr rfl) hr₂ hp₂
      · exact (hf.whole h.tidy.linked hu₂ h₁ (.inr rfl) hr₁ hp₁).symm

/-- What one of them sees, no other one can change. -/
theorem sight_apart (h : Inv₀ c extra m s) {p₁ p₂ : Place} (hno : p₁.overlaps p₂ = false) {u : Use} (h₁ : Quiet s p₁ u) (h₂ : Quiet s p₂ .write) {x₁ x₂ : Nat}
    (hu₁ : Usable s x₁) (hu₂ : Usable s x₂) {w₁ w₂ : Way} (hs₁ : Sight c m s p₁ x₁ w₁) (hs₂ : Grab c m p₂ x₂ w₂) (hfree : (c.core m s).Free w₂) : Sep w₁ w₂ := by
  rcases hs₁ with ⟨b, p, hs, rfl⟩ | ⟨v, u, w₀, p, hv, hu, hs, rfl⟩
  · exact spot_grab h hno h₁ h₂ hu₁ hu₂ hs hs₂
  · exact ((hfree.still w₀ (.inr (.inl ⟨x₁, v, u, hu₁, hv, hu, hs⟩))).mono (Way.le_refl _) (w₀.le_more p)).symm

end Mir
