import Mir.Machine

/-!
Facts about values, sums and memory that do not depend on the checker.
-/

namespace Mir

/-! ## Sums over the numbers below `n` -/

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih fun i hi => h i (by omega), h n (by omega)]

theorem le_sum {n i : Nat} (f : Nat → Nat) (h : i < n) : f i ≤ sum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases hi : i = n
    · subst hi; omega
    · have := ih (by omega); omega

theorem two_le_sum {n i j : Nat} (f : Nat → Nat) (hi : i < n) (hj : j < n) (h : i ≠ j) : f i + f j ≤ sum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases h1 : i = n
    · subst h1; have := le_sum f (show j < i by omega); omega
    · by_cases h2 : j = n
      · subst h2; have := le_sum f (show i < j by omega); omega
      · have := ih (by omega) (by omega); omega

/-- Changing one of the numbers changes the sum by as much. -/
theorem sum_update {n i : Nat} {f g : Nat → Nat} (h : i < n) (hg : ∀ j, j ≠ i → g j = f j) : sum n g + f i = sum n f + g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases hi : i = n
    · subst hi
      have := sum_congr (n := i) (f := g) (g := f) fun j hj => hg j (by omega)
      omega
    · have := ih (by omega); have := hg n (by omega); omega

/-! ## Values -/

namespace V

theorem occ_refs (a : Nat) (v : V) : v.refs.count a = occ a v := by
  induction v with
  | num | tag | code | addr | view => rfl
  | ref b =>
    simp only [refs, occ, List.count_cons, List.count_nil, Nat.zero_add, beq_iff_eq]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  | nil => rfl
  | cons h t ih₁ ih₂ => simp [refs, occ, ih₁, ih₂]

theorem occ_field {v w : V} {n : Nat} (h : v.field n = some w) (a : Nat) : occ a w ≤ occ a v := by
  induction v generalizing n with
  | num | tag | code | addr | view | ref | nil => simp [field] at h
  | cons x t _ ih =>
    cases n with
    | zero => simp [field] at h; subst h; simp [occ]
    | succ n => have := ih (by simpa [field] using h); simp [occ]; omega

theorem occ_setField {v w : V} {n : Nat} (h : v.field n = some w) (new : V) (a : Nat) :
    occ a (v.setField n new) + occ a w = occ a v + occ a new := by
  induction v generalizing n with
  | num | tag | code | addr | view | ref | nil => simp [field] at h
  | cons x t _ ih =>
    cases n with
    | zero => simp [field] at h; subst h; simp [occ, setField]; omega
    | succ n => have := ih (by simpa [field] using h); simp [occ, setField]; omega

theorem occ_get {v w : V} {path : List Nat} (h : v.get path = some w) (a : Nat) : occ a w ≤ occ a v := by
  induction path generalizing v with
  | nil => simp [get] at h; subst h; exact Nat.le_refl _
  | cons n path ih =>
    simp only [get, Option.bind_eq_some_iff] at h
    obtain ⟨part, h₁, h₂⟩ := h
    exact Nat.le_trans (ih h₂) (occ_field h₁ a)

theorem occ_set {v w : V} {path : List Nat} (h : v.get path = some w) (new : V) (a : Nat) :
    occ a (v.set path new) + occ a w = occ a v + occ a new := by
  induction path generalizing v with
  | nil => simp [get] at h; subst h; simp [set]; omega
  | cons n path ih =>
    simp only [get, Option.bind_eq_some_iff] at h
    obtain ⟨part, h₁, h₂⟩ := h
    have h₃ := ih h₂
    have h₄ := occ_setField h₁ (part.set path new) a
    simp only [set, h₁]
    omega

theorem field_setField {v w : V} {n : Nat} (h : v.field n = some w) (new : V) : (v.setField n new).field n = some new := by
  induction v generalizing n with
  | num | tag | code | addr | view | ref | nil => simp [field] at h
  | cons x t _ ih =>
    cases n with
    | zero => simp [setField, field]
    | succ n => simpa [setField, field] using ih (by simpa [field] using h)

theorem field_setField_other {v : V} {m n : Nat} (h : m ≠ n) (new : V) : (v.setField n new).field m = v.field m := by
  induction v generalizing m n with
  | num | tag | code | addr | view | ref | nil => simp [setField]
  | cons x t _ ih =>
    cases n with
    | zero => cases m with
      | zero => omega
      | succ m => simp [setField, field]
    | succ n => cases m with
      | zero => simp [setField, field]
      | succ m => simpa [setField, field] using ih (by omega)

theorem get_append (v : V) (p q : List Nat) : v.get (p ++ q) = (v.get p).bind (·.get q) := by
  induction p generalizing v with
  | nil => rfl
  | cons n p ih =>
    simp only [List.cons_append, get]
    cases v.field n with
    | none => rfl
    | some w => simpa using ih w

theorem get_set {v w : V} {path : List Nat} (h : v.get path = some w) (new : V) : (v.set path new).get path = some new := by
  induction path generalizing v with
  | nil => rfl
  | cons n path ih =>
    simp only [get, Option.bind_eq_some_iff] at h
    obtain ⟨part, h₁, h₂⟩ := h
    simp [set, h₁, get, field_setField h₁, ih h₂]

/-- Neither is the start of the other. -/
def Apart (p q : List Nat) : Prop := ¬ p <+: q ∧ ¬ q <+: p

theorem apart_cons {m n : Nat} {p q : List Nat} (h : Apart (m :: p) (n :: q)) : m ≠ n ∨ Apart p q := by
  by_cases hm : m = n
  · subst hm
    right
    exact ⟨fun hp => h.1 (by simpa using hp), fun hq => h.2 (by simpa using hq)⟩
  · exact .inl hm

/-- Changing one part does not change another. -/
theorem get_set_apart {v : V} {p q : List Nat} (h : Apart p q) (new : V) : (v.set p new).get q = v.get q := by
  induction p generalizing v q with
  | nil => exact absurd (List.nil_prefix) h.1
  | cons m p ih =>
    cases q with
    | nil => exact absurd (List.nil_prefix) h.2
    | cons n q =>
      cases hf : v.field m with
      | none => simp [set, hf]
      | some part =>
        simp only [set, hf, get]
        rcases apart_cons h with hmn | hpq
        · rw [field_setField_other (Ne.symm hmn)]
        · by_cases hmn : m = n
          · subst hmn
            simp [field_setField hf, hf, ih hpq]
          · rw [field_setField_other (Ne.symm hmn)]

/-- If a value points at an object only once, there is only one way to that pointer. -/
theorem one_way {v : V} {p q : List Nat} {a : Nat} (hp : v.get p = some (ref a)) (hq : v.get q = some (ref a))
    (h : occ a v ≤ 1) : p = q := by
  have hr : ∀ (r : List Nat) (w : V), (ref a).get r = some w → r = [] := by
    intro r w hr
    cases r with
    | nil => rfl
    | cons n r => simp [get, field] at hr
  induction p generalizing v q with
  | nil =>
    simp [get] at hp; subst hp
    exact (hr q _ hq).symm
  | cons m p ih =>
    cases q with
    | nil => simp [get] at hq; subst hq; exact hr _ _ hp
    | cons n q =>
      simp only [get, Option.bind_eq_some_iff] at hp hq
      obtain ⟨x, hx, hp⟩ := hp
      obtain ⟨y, hy, hq⟩ := hq
      by_cases hmn : m = n
      · subst hmn
        rw [hx] at hy; cases hy
        rw [ih hp hq (Nat.le_trans (occ_field hx a) h)]
      · exfalso
        -- Both parts are in the value, next to each other.
        have h₁ : 1 ≤ occ a x := by have := occ_get hp a; simpa [occ] using this
        have h₂ : 1 ≤ occ a y := by have := occ_get hq a; simpa [occ] using this
        have h₃ := occ_setField hx nil a
        have h₄ : (v.setField m nil).field n = some y := by rw [field_setField_other (Ne.symm hmn), hy]
        have h₅ := occ_field h₄ a
        simp [occ] at h₃
        omega

/-- The only pointer to an object is in every part of a value that points at it. -/
theorem only_way {v w : V} {p q : List Nat} {a : Nat} (hp : v.get p = some (ref a)) (hq : v.get q = some w)
    (hw : 0 < occ a w) (h : occ a v ≤ 1) : q <+: p := by
  induction q generalizing v p with
  | nil => exact List.nil_prefix
  | cons n q ih =>
    cases p with
    | nil =>
      simp [get] at hp; subst hp
      simp [get, field] at hq
    | cons m p =>
      simp only [get, Option.bind_eq_some_iff] at hp hq
      obtain ⟨x, hx, hp⟩ := hp
      obtain ⟨y, hy, hq⟩ := hq
      by_cases hmn : m = n
      · subst hmn
        rw [hx] at hy; cases hy
        simpa using ih hp hq (Nat.le_trans (occ_field hx a) h)
      · exfalso
        have h₁ : 1 ≤ occ a x := by have := occ_get hp a; simpa [occ] using this
        have h₂ : 1 ≤ occ a y := Nat.lt_of_lt_of_le hw (occ_get hq a)
        have h₃ := occ_setField hx nil a
        have h₄ : (v.setField m nil).field n = some y := by rw [field_setField_other (Ne.symm hmn), hy]
        have h₅ := occ_field h₄ a
        simp [occ] at h₃
        omega

theorem occ_ofList (a : Nat) (vs : List V) : occ a (ofList vs) = (vs.map (occ a)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ofList, occ, ih]

end V

end Mir
