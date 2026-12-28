import Mir.State

/-!
How a place in a program, such as `%1.0_Some:0[%2]`, becomes a path that only has fields and pointers. The checker compares places, and this is why
it is right about the paths.
-/

namespace Mir
open V

variable {c : Context} {m m' : Mem}

/-- `q` is a path for a place. `ix` says which numbers an index can have. -/
inductive Fits (ix : Index → Nat → Prop) : List Step → List Step → Prop where
  | nil : Fits ix [] []
  | inside {p q} : Fits ix p q → Fits ix (.inside :: p) (.inside :: q)
  | field {n p q} : Fits ix p q → Fits ix (.field n :: p) (.field n :: q)
  | value {k n p q} : Fits ix p q → Fits ix (.value k n :: p) (.field (n + 1) :: q)
  | part {t p q} : Fits ix p q → Fits ix (.part t :: p) q
  | vec {i n p q} : ix i n → Fits ix p q → Fits ix (.element i :: p) (.inside :: .field n :: q)
  | array {i n p q} : ix i n → Fits ix p q → Fits ix (.element i :: p) (.field n :: q)

/-- Any number. -/
def anyIndex : Index → Nat → Prop := fun _ _ => True

/-- The numbers that the variables have now. -/
def Mem.now (m : Mem) : Index → Nat → Prop := fun i n => m.index i = .ok n

theorem Fits.mono {ix ix' : Index → Nat → Prop} {p q : List Step} (h : Fits ix p q) (hi : ∀ i n, .element i ∈ p → ix i n → ix' i n) : Fits ix' p q := by
  induction h with
  | nil => exact .nil
  | inside _ ih => exact .inside (ih fun i n h => hi i n (by simp [h]))
  | field _ ih => exact .field (ih fun i n h => hi i n (by simp [h]))
  | value _ ih => exact .value (ih fun i n h => hi i n (by simp [h]))
  | part _ ih => exact .part (ih fun i n h => hi i n (by simp [h]))
  | vec h₁ _ ih => exact .vec (hi _ _ (by simp) h₁) (ih fun i n h => hi i n (by simp [h]))
  | array h₁ _ ih => exact .array (hi _ _ (by simp) h₁) (ih fun i n h => hi i n (by simp [h]))

theorem Fits.any {ix : Index → Nat → Prop} {p q : List Step} (h : Fits ix p q) : Fits anyIndex p q := h.mono fun _ _ _ _ => trivial

theorem Fits.simple {ix : Index → Nat → Prop} {p q : List Step} (h : Fits ix p q) : simple q := by
  induction h with
  | nil => intro s hs; simp at hs
  | part _ ih => exact ih
  | inside _ ih => intro s hs; exact (List.mem_cons.mp hs).elim (fun e => e ▸ .inl rfl) (ih s)
  | field _ ih | value _ ih | array _ _ ih => intro s hs; exact (List.mem_cons.mp hs).elim (fun e => e ▸ .inr ⟨_, rfl⟩) (ih s)
  | vec _ _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact .inl rfl
    · exact (List.mem_cons.mp hs).elim (fun e => e ▸ .inr ⟨_, rfl⟩) (ih s)

theorem Fits.append {ix : Index → Nat → Prop} {p q p' q' : List Step} (h : Fits ix p q) (h' : Fits ix p' q') : Fits ix (p ++ p') (q ++ q') := by
  induction h with
  | nil => exact h'
  | inside _ ih => exact .inside ih
  | field _ ih => exact .field ih
  | value _ ih => exact .value ih
  | part _ ih => exact .part ih
  | vec h₁ _ ih => exact .vec h₁ ih
  | array h₁ _ ih => exact .array h₁ ih

theorem bare_nil : bare [] = [] := rfl
theorem bare_part (t : Nat) (p : List Step) : bare (.part t :: p) = bare p := rfl
theorem bare_append (p q : List Step) : bare (p ++ q) = bare p ++ bare q := by simp [bare]

/-- Nothing in it is seen as another type. -/
theorem Fits.bare {ix : Index → Nat → Prop} {p q : List Step} (h : Fits ix p q) : Fits ix (bare p) q := by
  induction h with
  | nil => exact .nil
  | inside _ ih => exact .inside ih
  | field _ ih => exact .field ih
  | value _ ih => exact .value ih
  | part _ ih => exact ih
  | vec h₁ _ ih => exact .vec h₁ ih
  | array h₁ _ ih => exact .array h₁ ih

theorem bare_no_part (p : List Step) (t : Nat) : Step.part t ∉ bare p := by simp [bare]

/-- What the checker says about two places holds for their paths: they have nothing in common, if it is clear how these are related. -/
theorem fits_disjoint {ix ix' : Index → Nat → Prop} {ps qs p q : List Step} (hp : Fits ix ps p) (hq : Fits ix' qs q)
    (hr : relation (bare ps) (bare qs) = .disjoint) : relation p q = .disjoint ∨ relation p q = .unclear := by
  have key : ∀ {ps p}, Fits ix ps p → (∀ t, Step.part t ∉ ps) → ∀ {qs q}, Fits ix' qs q → (∀ t, Step.part t ∉ qs) → relation ps qs = .disjoint →
      relation p q = .disjoint ∨ relation p q = .unclear := by
    intro ps p hp
    induction hp with
    | nil => intro _ _ _ _ _ h; simp [relation] at h
    | part _ _ => intro h; exact absurd (List.mem_cons_self ..) (h _)
    | inside _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp [relation] at h
      | inside hq => simp only [relation, if_true] at h ⊢; exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation] at h
    | @field n _ _ _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp [relation] at h
      | @field k _ _ hq =>
        by_cases hnk : n = k
        · simp only [relation, hnk, if_true] at h ⊢; exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h
        · simp [relation, hnk]
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation] at h
    | @value k n _ _ _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp [relation] at h
      | @value k' n' _ _ hq =>
        by_cases hk : k = k'
        · by_cases hnn : n = n'
          · simp only [relation, hk, hnn, if_true] at h ⊢; exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h
          · simp [relation, hnn]
        · simp [relation, hk] at h
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation] at h
    | @vec i n _ _ _ _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp [relation] at h
      | @vec i' n' _ _ _ hq =>
        by_cases hnn : n = n'
        · simp only [relation, hnn, if_true] at h ⊢; exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h
        · simp [relation, hnn]
      | array => simp [relation]
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation] at h
    | @array i n _ _ _ _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp [relation] at h
      | @array i' n' _ _ _ hq =>
        by_cases hnn : n = n'
        · simp only [relation, hnn, if_true] at h ⊢; exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h
        · simp [relation, hnn]
      | vec => simp [relation]
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation] at h
  exact key hp.bare (bare_no_part _) hq.bare (bare_no_part _) hr

/-- If a path is the start of another, the checker knows that one place can be a part of the other. -/
theorem fits_prefix {ix ix' : Index → Nat → Prop} {ps qs p q : List Step} (hp : Fits ix ps p) (hq : Fits ix' qs q) (h : p <+: q) :
    relation (bare ps) (bare qs) = .contains ∨ relation (bare ps) (bare qs) = .unclear := by
  have key : ∀ {ps p}, Fits ix ps p → (∀ t, Step.part t ∉ ps) → ∀ {qs q}, Fits ix' qs q → (∀ t, Step.part t ∉ qs) → p <+: q →
      relation ps qs = .contains ∨ relation ps qs = .unclear := by
    intro ps p hp
    induction hp with
    | nil => intro _ _ _ _ _ _; exact .inl (by simp [relation])
    | part _ _ => intro h; exact absurd (List.mem_cons_self ..) (h _)
    | inside _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp at h
      | inside hq =>
        simp only [relation, if_true]
        exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) (by simpa using h)
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation]
    | @field n _ _ _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp at h
      | @field k _ _ hq =>
        simp only [List.cons_prefix_cons, Step.field.injEq] at h
        obtain ⟨rfl, h⟩ := h
        simp only [relation, if_true]
        exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation]
    | @value k n _ _ _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp at h
      | @value k' n' _ _ hq =>
        simp only [List.cons_prefix_cons, Step.field.injEq, Nat.add_right_cancel_iff] at h
        obtain ⟨rfl, h⟩ := h
        by_cases hk : k = k'
        · simp only [relation, hk, if_true]
          exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h
        · simp [relation, hk]
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation]
    | @vec i n _ _ _ _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp at h
      | @vec i' n' _ _ _ hq =>
        simp only [List.cons_prefix_cons, Step.field.injEq, true_and] at h
        simp only [relation]
        exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h.2
      | array => simp at h
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation]
    | @array i n _ _ _ _ ih =>
      intro hn _ _ hq hn' h
      cases hq with
      | nil => simp at h
      | @array i' n' _ _ _ hq =>
        simp only [List.cons_prefix_cons, Step.field.injEq] at h
        simp only [relation]
        exact ih (fun t h => hn t (by simp [h])) hq (fun t h => hn' t (by simp [h])) h.2
      | vec => simp at h
      | part => exact absurd (List.mem_cons_self ..) (hn' _)
      | _ => simp [relation]
  exact key hp.bare (bare_no_part _) hq.bare (bare_no_part _) h

theorem contains_of_prefix {ix ix' : Index → Nat → Prop} {p q : Place} {p' q' : List Step} (hr : p.root = q.root) (hp : Fits ix p.path p')
    (hq : Fits ix' q.path q') (h : p' <+: q') : p.contains q = true := by
  simp only [Place.contains, hr, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  exact fits_prefix hp hq h

/-- A place that starts at another one cannot contain more than that. -/
theorem contains_start {r : Option Nat} {p t : List Step} {q : Place} (h : Place.contains ⟨r, p ++ t⟩ q = true) : Place.contains ⟨r, p⟩ q = true := by
  have key : ∀ p t q : List Step, relation (p ++ t) q = .contains ∨ relation (p ++ t) q = .unclear → relation p q = .contains ∨ relation p q = .unclear := by
    intro p
    induction p with
    | nil => intro _ _ _; exact .inl (by simp [relation])
    | cons s p ih =>
      intro t q h
      cases q with
      | nil => simp [relation] at h
      | cons s' q =>
        cases s <;> cases s' <;> simp only [List.cons_append, relation] at h ⊢ <;> (repeat' (split at h)) <;>
          first | exact ih _ _ h | (simp_all; done) | (simp_all; exact ih _ _ h)
  simp only [Place.contains, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bare_append] at h ⊢
  exact ⟨h.1, key _ _ _ h.2⟩

/-- Whatever contains a place also contains its parts. -/
theorem contains_more {p : Place} {r : Option Nat} {q t : List Step} (h : p.contains ⟨r, q⟩ = true) : p.contains ⟨r, q ++ t⟩ = true := by
  have key : ∀ p q t : List Step, relation p q = .contains ∨ relation p q = .unclear → relation p (q ++ t) = .contains ∨ relation p (q ++ t) = .unclear := by
    intro p
    induction p with
    | nil => intro _ _ _; exact .inl (by simp [relation])
    | cons s p ih =>
      intro q t h
      cases q with
      | nil => simp [relation] at h
      | cons s' q =>
        cases s <;> cases s' <;> simp only [List.cons_append, relation] at h ⊢ <;> (repeat' (split at h)) <;>
          first | exact ih _ _ h | (simp_all; done) | (simp_all; exact ih _ _ h)
  simp only [Place.contains, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bare_append] at h ⊢
  exact ⟨h.1, key _ _ _ h.2⟩

/-! ## Following a place -/

theorem deref_ok {alone : Bool} {loc l : Loc} (h : m.deref alone loc = .ok l) : m.follow alone loc [.inside] = .ok l := by
  unfold Mem.deref at h
  simp only [Mem.follow]
  simp only [bind, Except.bind] at h ⊢
  cases hv : m.at? loc with
  | error e => rw [hv] at h; cases h
  | ok v =>
    rw [hv] at h
    cases v with
    | ref a => dsimp only at h ⊢; split at h <;> simp_all
    | num | tag | code | lent | nil | cons => cases h

theorem element_ok {loc l : Loc} {n : Nat} (h : m.element loc n = .ok l) : l = loc.down n := by
  simp only [Mem.element, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h; rfl

theorem tag_ok {ty k : Nat} {loc : Loc} (h : m.tag c ty loc = .ok k) : ∃ t, m.at? (loc.down 0) = .ok (.tag t) ∧ caseOf c ty t = some k := by
  simp only [Mem.tag, bind, Except.bind] at h
  cases hv : m.at? loc with
  | error e => rw [hv] at h; cases h
  | ok v =>
    rw [hv] at h
    dsimp only at h
    obtain ⟨w, hw, hg⟩ := at_ok hv
    have : ∀ t, v.field 0 = some (.tag t) → m.at? (loc.down 0) = .ok (.tag t) := fun t ht => at_of hw (by simp [Loc.down, get_append, hg, V.get, ht])
    split at h
    · cases h
    · split at h
      · split at h <;> cases h
        exact ⟨_, this _ (by assumption), by assumption⟩
      · cases h

/-- One step, and what it means for the path. -/
theorem step_ok {alone : Bool} {loc l : Loc} {ty : Nat} {step : Step} (h : m.step c alone loc ty step = .ok l) :
    ∃ q, Fits m.now [step] q ∧ m.follow alone loc q = .ok l ∧ m.plainStep c ty step = .ok q := by
  cases step with
  | inside => exact ⟨_, .inside .nil, deref_ok h, rfl⟩
  | field n => cases h; exact ⟨_, .field .nil, rfl, rfl⟩
  | value k n =>
    simp only [Mem.step, bind, Except.bind] at h
    split at h
    · cases h
    · split at h <;> cases h
      exact ⟨_, .value .nil, rfl, rfl⟩
  | part t =>
    simp only [Mem.step, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h <;> cases h
          exact ⟨_, .part .nil, rfl, rfl⟩
        · cases h
  | element i =>
    simp only [Mem.step, Mem.plainStep, bind, Except.bind] at h ⊢
    cases hn : m.index i with
    | error e => rw [hn] at h; cases h
    | ok n =>
      rw [hn] at h
      dsimp only at h ⊢
      split at h
      · rename_i hs
        cases hd : m.deref alone loc with
        | error e => rw [hd] at h; cases h
        | ok l' =>
          rw [hd] at h
          have := element_ok h; subst this
          refine ⟨_, .vec hn .nil, ?_, rfl⟩
          have := deref_ok hd
          rw [show [Step.inside, .field n] = [.inside] ++ [.field n] from rfl, follow_append, this]; rfl
      · rename_i hs
        have := element_ok h; subst this
        exact ⟨_, .array hn .nil, rfl, rfl⟩

theorem go_ok {alone : Bool} {path : List Step} {loc l : Loc} {ty : Nat} (h : m.go c alone loc ty path = .ok l) :
    ∃ q, Fits m.now path q ∧ m.follow alone loc q = .ok l := by
  induction path generalizing loc ty with
  | nil => exact ⟨[], .nil, h⟩
  | cons step path ih =>
    simp only [Mem.go] at h
    split at h
    · cases h
    · simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i l' h'
        obtain ⟨q₁, f₁, e₁, _⟩ := step_ok h'
        obtain ⟨q₂, f₂, e₂⟩ := ih h
        exact ⟨q₁ ++ q₂, f₁.append f₂, by rw [follow_append, e₁]; exact e₂⟩

theorem trail_ok {path : List Step} {loc l : Loc} {ty : Nat} (h : m.go c false loc ty path = .ok l) :
    ∃ q, m.trail c loc ty path = .ok q ∧ Fits m.now path q ∧ m.follow false loc q = .ok l := by
  induction path generalizing loc ty with
  | nil => exact ⟨[], rfl, .nil, h⟩
  | cons step path ih =>
    simp only [Mem.go] at h
    simp only [Mem.trail]
    split at h
    · cases h
    · rename_i next hs
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i l' h'
        obtain ⟨q₁, f₁, e₁, t₁⟩ := step_ok h'
        obtain ⟨q₂, t₂, f₂, e₂⟩ := ih h
        refine ⟨q₁ ++ q₂, ?_, f₁.append f₂, by rw [follow_append, e₁]; exact e₂⟩
        simp only [t₁, bind, Except.bind, h', t₂]; rfl

/-- There are no fields in a pointer. -/
theorem no_fields {base : Base} {k : List Nat} {a : Nat} (h : m.at? ⟨base, k⟩ = .ok (.ref a)) (n : Nat) (ks : List Nat) (r : List Step) {l : Loc}
    {v : V} (hf : m.follow false ⟨base, k ++ n :: ks⟩ r = .ok l) (hv : m.at? l = .ok v) : False := by
  have none_ : ∀ ks u, m.at? ⟨base, k ++ n :: ks⟩ ≠ .ok u := by
    intro ks u hu
    obtain ⟨x, hx, hg⟩ := at_ok hu
    obtain ⟨y, hy, hg'⟩ := at_ok h
    dsimp only at hx hy hg hg'
    rw [hx] at hy; cases hy
    simp [get_append, hg', V.get, V.field] at hg
  induction r generalizing ks with
  | nil => simp [Mem.follow, pure, Except.pure] at hf; subst hf; exact none_ _ _ hv
  | cons s r ih =>
    cases s with
    | field j => simp only [Mem.follow] at hf; exact ih (ks ++ [j]) (by simpa using hf)
    | inside =>
      simp only [Mem.follow, bind, Except.bind] at hf
      cases hu : m.at? ⟨base, k ++ n :: ks⟩ with
      | error e => rw [hu] at hf; cases hf
      | ok u => exact none_ _ _ hu
    | value | part | element => cases hf

theorem follow_inside {l l' : Loc} {r : List Step} (h : m.follow false l (.inside :: r) = .ok l') :
    ∃ a, m.at? l = .ok (.ref a) ∧ m.follow false ⟨.obj a, []⟩ r = .ok l' := by
  simp only [Mem.follow, bind, Except.bind] at h
  cases hv : m.at? l with
  | error e => rw [hv] at h; cases h
  | ok v => rw [hv] at h; cases v with
    | ref a => exact ⟨a, rfl, by simpa using h⟩
    | num | tag | code | lent | nil | cons => cases h

/-- In the same memory, a place has only one path that leads to a value. -/
theorem Fits.unique {id : Nat} {ps p q : List Step} (hp : Fits m.now ps p) (hq : Fits m.now ps q) {v w : V} (h₁ : Holds m id p v) (h₂ : Holds m id q w) :
    p = q := by
  obtain ⟨l₁, f₁, v₁⟩ := h₁
  obtain ⟨l₂, f₂, v₂⟩ := h₂
  have key : ∀ {ps p}, Fits m.now ps p → ∀ {q} (l : Loc), Fits m.now ps q → m.follow false l p = .ok l₁ → m.follow false l q = .ok l₂ → p = q := by
    intro ps p hp
    induction hp with
    | nil => intro q l hq _ _; cases hq; rfl
    | inside _ ih =>
      intro q l hq f₁ f₂
      cases hq with
      | inside hq =>
        obtain ⟨a, ha, f₁⟩ := follow_inside f₁
        obtain ⟨b, hb, f₂⟩ := follow_inside f₂
        rw [ha] at hb; cases hb
        rw [ih _ hq f₁ f₂]
    | field _ ih => intro q l hq f₁ f₂; cases hq with | field hq => rw [ih _ hq f₁ f₂]
    | value _ ih => intro q l hq f₁ f₂; cases hq with | value hq => rw [ih _ hq f₁ f₂]
    | part _ ih => intro q l hq f₁ f₂; cases hq with | part hq => rw [ih _ hq f₁ f₂]
    | @vec i n _ _ hn _ ih =>
      intro q l hq f₁ f₂
      cases hq with
      | @vec _ n' _ _ hn' hq =>
        have : n = n' := by unfold Mem.now at hn hn'; rw [hn] at hn'; cases hn'; rfl
        subst this
        obtain ⟨a, ha, f₁⟩ := follow_inside f₁
        obtain ⟨b, hb, f₂⟩ := follow_inside f₂
        rw [ha] at hb; cases hb
        rw [ih _ hq f₁ f₂]
      | array hn' hq =>
        obtain ⟨a, ha, _⟩ := follow_inside f₁
        exact (no_fields (base := l.base) (k := l.path) ha _ [] _ f₂ v₂).elim
    | @array i n _ _ hn _ ih =>
      intro q l hq f₁ f₂
      cases hq with
      | @array _ n' _ _ hn' hq =>
        have : n = n' := by unfold Mem.now at hn hn'; rw [hn] at hn'; cases hn'; rfl
        subst this
        rw [ih _ hq f₁ f₂]
      | vec hn' hq =>
        obtain ⟨a, ha, _⟩ := follow_inside f₂
        exact (no_fields (base := l.base) (k := l.path) ha _ [] _ f₁ v₁).elim
  exact key hp _ hq f₁ f₂

/-! ## What following a place says about it -/

theorem typeAt_append (ty : Nat) (p q : List Step) : typeAt c ty (p ++ q) = (typeAt c ty p).bind fun ty => typeAt c ty q := by
  induction p generalizing ty with
  | nil => rfl
  | cons s p ih =>
    simp only [List.cons_append, typeAt]
    cases stepType c ty s with
    | none => rfl
    | some ty => exact ih ty

/-- The last step of a place. -/
theorem go_last (alone : Bool) (loc : Loc) {ty ty' : Nat} {p : List Step} (ht : typeAt c ty p = some ty') (s : Step) {next : Nat} (hs : stepType c ty' s = some next) :
    m.go c alone loc ty (p ++ [s]) = (m.go c alone loc ty p).bind fun loc => m.step c alone loc ty' s := by
  induction p generalizing loc ty with
  | nil =>
    cases ht
    simp only [List.nil_append, Mem.go, hs]
    simp only [Except.bind, bind, pure, Except.pure]
    cases m.step c alone loc _ s <;> rfl
  | cons x p ih =>
    simp only [typeAt] at ht
    cases hx : stepType c ty x with
    | none => rw [hx] at ht; cases ht
    | some t =>
      rw [hx] at ht
      simp only [List.cons_append, Mem.go, hx, bind, Except.bind]
      cases m.step c alone loc ty x with
      | error e => rfl
      | ok l => exact ih l ht

theorem go_split {alone : Bool} {loc l : Loc} {ty : Nat} {p q : List Step} (h : m.go c alone loc ty (p ++ q) = .ok l) :
    ∃ l' ty', m.go c alone loc ty p = .ok l' ∧ typeAt c ty p = some ty' ∧ m.go c alone l' ty' q = .ok l := by
  induction p generalizing loc ty with
  | nil => exact ⟨loc, ty, rfl, rfl, h⟩
  | cons s p ih =>
    simp only [List.cons_append, Mem.go] at h ⊢
    cases hs : stepType c ty s with
    | none => rw [hs] at h; cases h
    | some t =>
      rw [hs] at h
      simp only [bind, Except.bind] at h ⊢
      cases hl : m.step c alone loc ty s with
      | error e => rw [hl] at h; cases h
      | ok l₁ =>
        rw [hl] at h
        obtain ⟨l', ty', h₁, h₂, h₃⟩ := ih h
        exact ⟨l', ty', h₁, by simp [typeAt, hs, h₂], h₃⟩

/-- The number of the case that the value at a place has. -/
def TagIs (m : Mem) (i : Nat) (path : List Step) (t : Int) : Prop := ∃ p, Fits m.now path p ∧ Holds m i (p ++ [.field 0]) (.tag t)

theorem TagIs.unique {i : Nat} {path : List Step} {t t' : Int} (h : TagIs m i path t) (h' : TagIs m i path t') : t = t' := by
  obtain ⟨p, h₁, h₂⟩ := h
  obtain ⟨q, h₃, h₄⟩ := h'
  have := Fits.unique (h₁.append (.field (n := 0) .nil)) (h₃.append (.field (n := 0) .nil)) h₂ h₄
  have : p = q := by simpa using this
  subst this
  have := h₂.unique h₄; cases this; rfl

theorem tag_is {i : Nat} {path : List Step} {ty ty' k : Nat} {l : Loc} (h : m.go c false ⟨.var i, []⟩ ty path = .ok l) (hk : m.tag c ty' l = .ok k) :
    ∃ t, TagIs m i path t ∧ caseOf c ty' t = some k := by
  obtain ⟨t, h₁, h₂⟩ := tag_ok hk
  obtain ⟨p, h₃, h₄⟩ := go_ok h
  exact ⟨t, ⟨p, h₃, l.down 0, by rw [follow_append, h₄]; rfl, h₁⟩, h₂⟩

/-- Whoever has read a value of a case has seen that case. -/
theorem go_case {alone : Bool} {i ty k n : Nat} {l : Loc} {p r : List Step} (h : m.go c alone ⟨.var i, []⟩ ty (p ++ .value k n :: r) = .ok l) :
    ∃ t ty', typeAt c ty p = some ty' ∧ TagIs m i p t ∧ caseOf c ty' t = some k := by
  obtain ⟨l', ty', h₁, h₂, h₃⟩ := go_split h
  simp only [Mem.go] at h₃
  cases hs : stepType c ty' (.value k n) with
  | none => rw [hs] at h₃; cases h₃
  | some t =>
    rw [hs] at h₃
    simp only [bind, Except.bind, Mem.step] at h₃
    cases hk : m.tag c ty' l' with
    | error e => rw [hk] at h₃; cases h₃
    | ok k' =>
      rw [hk] at h₃
      dsimp only at h₃
      split at h₃
      · cases h₃
      · rename_i h₄
        split at h₄ <;> cases h₄
        rename_i hkk; subst hkk
        obtain ⟨t, h₅, h₆⟩ := tag_ok hk
        obtain ⟨q, h₇, h₈⟩ := go_ok h₁
        have h₈ : m.follow false ⟨.var i, []⟩ q = .ok l' := by cases alone with | false => exact h₈ | true => exact follow_weaken h₈
        exact ⟨t, ty', h₂, ⟨q, h₇, l'.down 0, by rw [follow_append, h₈]; rfl, h₅⟩, h₆⟩

/-- Wherever a value is seen as an `A | B` on the way to a place, it had one of the cases of its own type. -/
def Seen (c : Context) (m : Mem) (i : Nat) (path : List Step) : Prop :=
  ∀ p ty₂ r, path = p ++ .part ty₂ :: r → ∃ ty t k, typeAt c (c.var i).ty p = some ty ∧ TagIs m i p t ∧ caseOf c ty t = some k

theorem go_seen {i : Nat} {l : Loc} {path : List Step} (h : m.go c false ⟨.var i, []⟩ (c.var i).ty path = .ok l) : Seen c m i path := by
  rintro p ty₂ r rfl
  obtain ⟨l', ty', h₁, h₂, h₃⟩ := go_split h
  simp only [Mem.go] at h₃
  cases hs : stepType c ty' (.part ty₂) with
  | none => rw [hs] at h₃; cases h₃
  | some t =>
    rw [hs] at h₃
    simp only [bind, Except.bind, Mem.step] at h₃
    cases hk : m.tag c ty' l' with
    | error e => rw [hk] at h₃; cases h₃
    | ok k => obtain ⟨t, h₄, h₅⟩ := tag_is h₁ hk; exact ⟨ty', t, k, h₂, h₄, h₅⟩

/-- What the checker knows about the case of a value: it is one of these, or the value is in another one that has another case. -/
inductive CaseOk (c : Context) (m : Mem) (i : Nat) (path : List Step) (possible : List Nat) : Prop where
  | here {ty t k} : typeAt c (c.var i).ty path = some ty → TagIs m i path t → caseOf c ty t = some k → k ∈ possible → Seen c m i path →
      CaseOk c m i path possible
  | elsewhere {p k n r ty t k'} : path = p ++ .value k n :: r → typeAt c (c.var i).ty p = some ty → TagIs m i p t → caseOf c ty t = some k' → k' ≠ k →
      Seen c m i p → CaseOk c m i path possible

/-- If the value is there, it has one of the cases. -/
theorem CaseOk.found {alone : Bool} {i ty k : Nat} {t : Int} {l : Loc} {path : List Step} {possible : List Nat} (h : CaseOk c m i path possible)
    (hg : m.go c alone ⟨.var i, []⟩ (c.var i).ty path = .ok l) (ht : TagIs m i path t) (hty : typeAt c (c.var i).ty path = some ty)
    (hk : caseOf c ty t = some k) : k ∈ possible := by
  cases h with
  | here h₁ h₂ h₃ h₄ _ =>
    rw [hty] at h₁; cases h₁
    cases h₂.unique ht
    rw [hk] at h₃; cases h₃; exact h₄
  | elsewhere e h₁ h₂ h₃ h₄ _ =>
    subst e
    obtain ⟨t', ty', h₅, h₆, h₇⟩ := go_case hg
    rw [h₁] at h₅; cases h₅
    cases h₂.unique h₆
    rw [h₃] at h₇; cases h₇; exact absurd rfl h₄

/-- A place that is in a case which its value cannot have. -/
theorem excluded_spec {s : State} {root : Option Nat} {before path : List Step} (h : s.excluded root before path = true) :
    ∃ p k n r possible, path = p ++ .value k n :: r ∧ s.cases.lookup ⟨root, before ++ p⟩ = some possible ∧ k ∉ possible := by
  induction path generalizing before with
  | nil => simp [State.excluded] at h
  | cons step path ih =>
    simp only [State.excluded, Bool.or_eq_true] at h
    rcases h with h | h
    · cases step with
      | value k n =>
        dsimp only at h
        cases hl : s.cases.lookup ⟨root, before⟩ with
        | none => rw [hl] at h; cases h
        | some possible => rw [hl] at h; exact ⟨[], k, n, path, possible, rfl, by simpa using hl, by simpa using h⟩
      | _ => cases h
    · obtain ⟨p, k, n, r, possible, h₁, h₂, h₃⟩ := ih h
      exact ⟨step :: p, k, n, r, possible, by simp [h₁], by simpa using h₂, h₃⟩

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a', b'⟩ := x
    simp only [List.lookup] at h
    split at h
    · rename_i he; have := eq_of_beq he; cases h; subst this; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- Nobody can be in a case that is not possible. -/
theorem not_excluded {s : State} {alone : Bool} {i : Nat} {l : Loc} {path : List Step}
    (hc : ∀ f ∈ s.cases, f.1.root = some i → CaseOk c m i f.1.path f.2) (hg : m.go c alone ⟨.var i, []⟩ (c.var i).ty path = .ok l) :
    s.isExcluded ⟨some i, path⟩ = false := by
  cases h : s.isExcluded ⟨some i, path⟩ with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨p, k, n, r, possible, rfl, h₂, h₃⟩ := excluded_spec (before := []) h
    simp only [List.nil_append] at h₂
    obtain ⟨t, ty, h₄, h₅, h₆⟩ := go_case hg
    obtain ⟨l', _, h₇, _⟩ := go_split hg
    exact h₃ ((hc _ (mem_of_lookup h₂) rfl).found h₇ h₅ h₄ h₆)

theorem caseOf_spec {ty k : Nat} {t : Int} (h : caseOf c ty t = some k) : ∃ tag cases case, c.shape ty = .enum tag cases ∧ cases[k]? = some case ∧ case.number = t := by
  unfold caseOf at h
  split at h
  · rename_i tag cases hs
    rw [List.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hk, h₁, _⟩ := h
    exact ⟨tag, cases, cases[k], hs, by simp [hk], by simpa using h₁⟩
  · cases h

theorem ok_then {p : Prop} [Decidable p] {α : Type} {e : String} {x : Checked α} {b : α} (h : (if p then x else throw e) = .ok b) : p ∧ x = .ok b := by
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- `next` only allows steps that lead somewhere. -/
theorem next_type {s : State} {ty ty' : Nat} {known : Option (List Nat)} {step : Step} (h : next c s ty known step = .ok ty') : stepType c ty step = some ty' := by
  unfold next at h
  unfold stepType
  split at h
  · simp_all [pure, Except.pure]
  · split at h <;> simp_all [pure, Except.pure]
  · obtain ⟨_, _, h⟩ := ok_bind h; have := ok_pure h; simp_all
  · obtain ⟨_, _, h⟩ := ok_bind h; have := ok_pure h; simp_all
  · split at h
    · cases known with
      | none => obtain ⟨_, h⟩ := ok_then h; have := ok_pure h; simp_all
      | some known => obtain ⟨_, h⟩ := ok_then h; have := ok_pure h; simp_all
    · cases h
  · split at h
    · obtain ⟨_, h⟩ := ok_then h; have := ok_pure h; simp_all
    · cases h
  · cases h

/-- `walk` goes to the same type. -/
theorem walk_type {s : State} {id : Nat} {path : List Step} {ty : Nat} {known : Option (List Nat)} (h : walk c s id path.reverse = .ok (ty, known)) :
    typeAt c (c.var id).ty path = some ty := by
  have key : ∀ (path : List Step) ty known, walk c s id path = .ok (ty, known) → typeAt c (c.var id).ty path.reverse = some ty := by
    intro path
    induction path with
    | nil => intro ty known h; simp only [walk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; simp [typeAt, h.1]
    | cons step path ih =>
      intro ty known h
      simp only [walk] at h
      obtain ⟨⟨whole, k⟩, h₁, h₂⟩ := ok_bind h
      obtain ⟨ty', h₃, h₄⟩ := ok_bind h₂
      have := ok_pure h₄; simp only [Prod.mk.injEq] at this
      rw [List.reverse_cons, typeAt_append, ih _ _ h₁]
      simp [typeAt, next_type h₃, this.1]
  simpa using key _ _ _ h

/-- What `walk` says about the cases of a value is right. -/
theorem known_sound {s : State} {i : Nat} (hc : ∀ f ∈ s.cases, f.1.root = some i → CaseOk c m i f.1.path f.2) {alone : Bool} {path : List Step} {ty : Nat}
    {known : List Nat} (hw : walk c s i path.reverse = .ok (ty, some known)) {l : Loc} (hg : m.go c alone ⟨.var i, []⟩ (c.var i).ty path = .ok l)
    {t : Int} {k : Nat} (ht : TagIs m i path t) (hk : caseOf c ty t = some k) : k ∈ known := by
  have key : ∀ (path : List Step) ty known l t k, walk c s i path = .ok (ty, some known) → m.go c alone ⟨.var i, []⟩ (c.var i).ty path.reverse = .ok l →
      TagIs m i path.reverse t → caseOf c ty t = some k → k ∈ known := by
    intro path
    induction path with
    | nil =>
      intro ty known l t k hw hg ht hk
      simp only [walk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, hp⟩ := hw
      unfold possible at hp
      rw [not_excluded hc (by simpa using hg)] at hp
      simp only [Bool.false_eq_true, if_false] at hp
      cases hl : s.cases.lookup ⟨some i, []⟩ with
      | none => rw [hl] at hp; cases hp
      | some found =>
        rw [hl] at hp; cases hp
        exact (hc _ (mem_of_lookup hl) rfl).found (by simpa using hg) (by simpa using ht) rfl hk
    | cons step path ih =>
      intro ty known l t k hw hg ht hk
      have hty := walk_type (path := (step :: path).reverse) (by rw [List.reverse_reverse]; exact hw)
      simp only [walk] at hw
      obtain ⟨⟨whole, before⟩, h₁, h₂⟩ := ok_bind hw
      obtain ⟨ty', h₃, h₄⟩ := ok_bind h₂
      have := ok_pure h₄; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, hp⟩ := this
      unfold possible at hp
      rw [not_excluded hc hg] at hp
      simp only [Bool.false_eq_true, if_false] at hp
      cases hl : s.cases.lookup ⟨some i, (step :: path).reverse⟩ with
      | some found =>
        rw [hl] at hp; cases hp
        exact (hc _ (mem_of_lookup hl) rfl).found hg ht hty hk
      | none =>
        rw [hl] at hp
        cases step with
        | part ty₂ =>
          dsimp only at hp
          have : ty₂ = ty' := by have := next_type h₃; unfold stepType at this; split at this <;> simp_all
          subst this
          split at hp
          · rename_i tag parts tag' cases' known₀ hs₁ hs₂
            cases hp
            -- The same value with the larger type.
            rw [List.reverse_cons] at hg ht
            obtain ⟨l', ty₃, h₅, h₆, h₇⟩ := go_split hg
            have h₈ : typeAt c (c.var i).ty path.reverse = some whole := walk_type (by rw [List.reverse_reverse]; exact h₁)
            rw [h₈] at h₆; cases h₆
            simp only [Mem.go, next_type h₃, bind, Except.bind, Mem.step] at h₇
            cases hw : m.tag c whole l' with
            | error e => rw [hw] at h₇; cases h₇
            | ok k₀ =>
              obtain ⟨t', h₉, h₁₀⟩ := tag_ok hw
              obtain ⟨q, h₁₁, h₁₂⟩ := go_ok h₅
              have h₁₂ : m.follow false ⟨.var i, []⟩ q = .ok l' := by cases alone with | false => exact h₁₂ | true => exact follow_weaken h₁₂
              have ht' : TagIs m i path.reverse t' := ⟨q, h₁₁, l'.down 0, by rw [follow_append, h₁₂]; rfl, h₉⟩
              have : t' = t := by
                refine TagIs.unique (path := path.reverse ++ [.part ty₂]) ⟨q, ?_, l'.down 0, by rw [follow_append, h₁₂]; rfl, h₉⟩ ht
                simpa using h₁₁.append (.part (t := ty₂) .nil)
              subst this
              have hmem := ih whole known₀ l' t' k₀ h₁ h₅ ht' h₁₀
              obtain ⟨_, _, case₀, e₁, e₂, e₃⟩ := caseOf_spec h₁₀
              obtain ⟨_, _, case₁, e₄, e₅, e₆⟩ := caseOf_spec hk
              rw [hs₂] at e₁; cases e₁
              rw [hs₁] at e₄; cases e₄
              refine List.mem_filter.mpr ⟨?_, ?_⟩
              · have : k < parts.length := by
                  by_cases hlt : k < parts.length
                  · exact hlt
                  · rw [List.getElem?_eq_none (by omega)] at e₅; cases e₅
                simpa using this
              · simp only [e₅, Option.map_some, Option.any_some, List.contains_iff_mem]
                refine List.mem_filterMap.mpr ⟨k₀, hmem, ?_⟩
                simp [e₂, e₃, e₆]
          · cases hp
        | _ => cases hp
  exact key path.reverse ty known l t k hw (by simpa using hg) (by simpa using ht) hk

/-! ## What cannot happen -/

/-- A place is in another case than the one that is there. -/
def Wrong (c : Context) (m : Mem) (i : Nat) (path : List Step) : Prop := ∃ p k n r ty t k', path = p ++ .value k n :: r ∧ typeAt c (c.var i).ty p = some ty ∧
  TagIs m i p t ∧ caseOf c ty t = some k' ∧ k' ≠ k ∧ Seen c m i p

theorem Wrong.more {i : Nat} {path : List Step} (h : Wrong c m i path) (r : List Step) : Wrong c m i (path ++ r) := by
  obtain ⟨p, k, n, r', ty, t, k', rfl, h⟩ := h
  exact ⟨p, k, n, r' ++ r, ty, t, k', by simp, h⟩

theorem CaseOk.cases_ {i ty k : Nat} {t : Int} {path : List Step} {possible : List Nat} (h : CaseOk c m i path possible)
    (ht : TagIs m i path t) (hty : typeAt c (c.var i).ty path = some ty) (hk : caseOf c ty t = some k) : k ∈ possible ∨ Wrong c m i path := by
  cases h with
  | here h₁ h₂ h₃ h₄ _ =>
    rw [hty] at h₁; cases h₁
    cases h₂.unique ht
    rw [hk] at h₃; cases h₃; exact .inl h₄
  | elsewhere e h₁ h₂ h₃ h₄ h₅ => exact .inr ⟨_, _, _, _, _, _, _, e, h₁, h₂, h₃, h₄, h₅⟩

theorem excluded_wrong {s : State} {i : Nat} {path : List Step} (hc : ∀ f ∈ s.cases, f.1.root = some i → CaseOk c m i f.1.path f.2)
    (h : s.isExcluded ⟨some i, path⟩ = true) : Wrong c m i path := by
  obtain ⟨p, k, n, r, possible, rfl, h₂, h₃⟩ := excluded_spec (before := []) h
  simp only [List.nil_append] at h₂
  cases hc _ (mem_of_lookup h₂) rfl with
  | here e₁ e₂ e₃ e₄ e₅ => exact ⟨p, k, n, r, _, _, _, rfl, e₁, e₂, e₃, fun h => h₃ (h ▸ e₄), e₅⟩
  | elsewhere e h₁ h₂ h₃ h₄ h₅ =>
    have := Wrong.more (c := c) (m := m) (i := i) ⟨_, _, _, _, _, _, _, e, h₁, h₂, h₃, h₄, h₅⟩ (.value k n :: r)
    exact this

/-- `walk` is right about cases, unless the place is in a wrong case. -/
theorem known_or_wrong {s : State} {i : Nat} (hc : ∀ f ∈ s.cases, f.1.root = some i → CaseOk c m i f.1.path f.2) {path : List Step} {ty : Nat}
    {known : List Nat} (hw : walk c s i path.reverse = .ok (ty, some known)) (hseen : Seen c m i path)
    {t : Int} {k : Nat} (ht : TagIs m i path t) (hk : caseOf c ty t = some k) : k ∈ known ∨ Wrong c m i path := by
  have key : ∀ (path : List Step) ty known t k, walk c s i path = .ok (ty, some known) → Seen c m i path.reverse →
      TagIs m i path.reverse t → caseOf c ty t = some k → k ∈ known ∨ Wrong c m i path.reverse := by
    intro path
    induction path with
    | nil =>
      intro ty known t k hw _ ht hk
      simp only [walk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, hp⟩ := hw
      unfold possible at hp
      split at hp
      · rename_i hx; exact .inr (excluded_wrong hc hx)
      · cases hl : s.cases.lookup ⟨some i, []⟩ with
        | none => rw [hl] at hp; cases hp
        | some found => rw [hl] at hp; cases hp; exact (hc _ (mem_of_lookup hl) rfl).cases_ (by simpa using ht) rfl hk
    | cons step path ih =>
      intro ty known t k hw hseen ht hk
      have hty := walk_type (path := (step :: path).reverse) (by rw [List.reverse_reverse]; exact hw)
      simp only [walk] at hw
      obtain ⟨⟨whole, before⟩, h₁, h₂⟩ := ok_bind hw
      obtain ⟨ty', h₃, h₄⟩ := ok_bind h₂
      have := ok_pure h₄; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, hp⟩ := this
      unfold possible at hp
      split at hp
      · rename_i hx; exact .inr (excluded_wrong hc hx)
      cases hl : s.cases.lookup ⟨some i, (step :: path).reverse⟩ with
      | some found => rw [hl] at hp; cases hp; exact (hc _ (mem_of_lookup hl) rfl).cases_ ht hty hk
      | none =>
        rw [hl] at hp
        cases step with
        | part ty₂ =>
          dsimp only at hp
          have : ty₂ = ty' := by have := next_type h₃; unfold stepType at this; split at this <;> simp_all
          subst this
          split at hp
          · rename_i tag parts tag' cases' known₀ hs₁ hs₂
            cases hp
            obtain ⟨whole', t', k₀, h₅, h₆, h₇⟩ := hseen path.reverse ty₂ [] (by simp)
            have h₈ : typeAt c (c.var i).ty path.reverse = some whole := walk_type (by rw [List.reverse_reverse]; exact h₁)
            rw [h₈] at h₅; cases h₅
            have : t' = t := by
              obtain ⟨q, h₉, h₁₀⟩ := h₆
              exact TagIs.unique (path := path.reverse ++ [.part ty₂]) ⟨q, by simpa using h₉.append (.part (t := ty₂) .nil), h₁₀⟩ (by simpa using ht)
            subst this
            have seen : Seen c m i path.reverse := fun p ty₃ r e => hseen p ty₃ (r ++ [.part ty₂]) (by simp [e])
            rcases ih whole known₀ t' k₀ h₁ seen h₆ h₇ with hmem | hwrong
            · left
              obtain ⟨_, _, case₀, e₁, e₂, e₃⟩ := caseOf_spec h₇
              obtain ⟨_, _, case₁, e₄, e₅, e₆⟩ := caseOf_spec hk
              rw [hs₂] at e₁; cases e₁
              rw [hs₁] at e₄; cases e₄
              refine List.mem_filter.mpr ⟨?_, ?_⟩
              · have : k < parts.length := by
                  by_cases hlt : k < parts.length
                  · exact hlt
                  · rw [List.getElem?_eq_none (by omega)] at e₅; cases e₅
                simpa using this
              · simp only [e₅, Option.map_some, Option.any_some, List.contains_iff_mem]
                refine List.mem_filterMap.mpr ⟨k₀, hmem, ?_⟩
                simp [e₂, e₃, e₆]
            · right; rw [List.reverse_cons]; exact hwrong.more _
          · cases hp
        | _ => cases hp
  have := key path.reverse ty known t k hw (by simpa using hseen) (by simpa using ht) hk
  simpa using this

/-- The start of a place that can be read can be read too. -/
theorem walk_start {s : State} {i : Nat} {p r : List Step} {step : Step} {res : Nat × Option (List Nat)} (h : walk c s i (p ++ step :: r).reverse = .ok res) :
    ∃ whole known ty, walk c s i p.reverse = .ok (whole, known) ∧ next c s whole known step = .ok ty := by
  have key : ∀ (r : List Step) res, walk c s i (r ++ step :: p.reverse) = .ok res →
      ∃ whole known ty, walk c s i p.reverse = .ok (whole, known) ∧ next c s whole known step = .ok ty := by
    intro r
    induction r with
    | nil =>
      intro res h
      simp only [List.nil_append, walk] at h
      obtain ⟨⟨whole, known⟩, h₁, h₂⟩ := ok_bind h
      obtain ⟨ty, h₃, _⟩ := ok_bind h₂
      exact ⟨whole, known, ty, h₁, h₃⟩
    | cons x r ih =>
      intro res h
      simp only [List.cons_append, walk] at h
      obtain ⟨res', h₁, _⟩ := ok_bind h
      exact ih _ h₁
  exact key r.reverse res (by simpa using h)

/-- The checker lets nobody read a place in a wrong case. -/
theorem never_in_wrong {s : State} {i : Nat} (hc : ∀ f ∈ s.cases, f.1.root = some i → CaseOk c m i f.1.path f.2) :
    ∀ {path : List Step} {res : Nat × Option (List Nat)}, walk c s i path.reverse = .ok res → ¬ Wrong c m i path := by
  intro path
  induction hn : path.length using Nat.strongRecOn generalizing path with
  | ind len ih =>
    rintro res hw ⟨p, k, n, r, ty, t, k', rfl, h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨whole, known, ty', h₆, h₇⟩ := walk_start hw
    have := walk_type h₆
    rw [h₁] at this; cases this
    obtain ⟨_, cases₀, case₀, e₁, e₂, _⟩ := caseOf_spec h₃
    unfold next at h₇
    rw [e₁] at h₇
    dsimp only at h₇
    split at h₇
    · rename_i field hfield
      cases known with
      | none =>
        obtain ⟨h₈, _⟩ := ok_then h₇
        have h₈ : cases₀.length = 1 := by simpa using h₈
        have a₁ : k' < cases₀.length := by
          by_cases hlt : k' < cases₀.length
          · exact hlt
          · rw [List.getElem?_eq_none (by omega)] at e₂; cases e₂
        have a₂ : k < cases₀.length := by
          by_cases hlt : k < cases₀.length
          · exact hlt
          · rw [List.getElem?_eq_none (by omega)] at hfield; cases hfield
        omega
      | some ks =>
        obtain ⟨h₈, _⟩ := ok_then h₇
        rcases known_or_wrong hc h₆ h₅ h₂ h₃ with hin | hwrong
        · exact h₄ (by simpa using List.all_eq_true.mp h₈ k' hin)
        · exact ih p.length (by subst hn; simp only [List.length_append, List.length_cons]; omega) rfl h₆ hwrong
    · cases h₇

end Mir
