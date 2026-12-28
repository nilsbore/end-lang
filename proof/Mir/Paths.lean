import Mir.Lemmas

/-!
Following paths through memory. The main result is `follow_change`: when everything on the way to a place has a single owner, a change there
cannot be seen from any place that is apart from it.
-/

namespace Mir
open V

/-- A path from a variable. -/
structure Way where
  root : Nat
  path : List Step

/-- What somebody knows about the memory, and relies on while others change it. All of that is about paths from variables that own something. -/
structure Interest where
  /-- The variables that this is about. -/
  isVar : Nat → Prop
  /-- All variables before this one that have no value do not get one. -/
  below : Nat
  /-- Which of them own something. -/
  root : Nat → Bool
  /-- There is a pointer without other owners at the end of these, and none on the way there has any. -/
  alone : Way → Prop
  /-- There is a value whose case is known. -/
  tag : Way → Prop
  /-- Whatever is there does not change. -/
  still : Way → Prop
  /-- Somebody has the address of this, and changes what is there. -/
  way : Way → Prop
  /-- Nothing in these variables can be counted. -/
  bits : Nat → Prop

/-- A function that was called by others. -/
structure Ctx extends Site where
  outer : Interest
  /-- How everything was at that moment. -/
  mem : Mem
  /-- What it has got the address of. -/
  lent : Way → Prop

instance : Coe Ctx Site := ⟨Ctx.toSite⟩

variable (c : Ctx)

/-- How many variables a function has. -/
abbrev Context.width (c : Context) : Nat := c.function.locals.length

/-- The number of all variables that there are. -/
abbrev Site.top (c : Site) : Nat := c.off + c.width

/-- Whether a variable owns its value, among all that there are. -/
def Ctx.isRoot (i : Nat) : Prop := (c.off ≤ i ∧ i < c.off + c.width ∧ (c.var (i - c.off)).kind = .owned) ∨ (i < c.off ∧ c.outer.root i = true)

instance (i : Nat) : Decidable (c.isRoot i) := by unfold Ctx.isRoot; infer_instance

theorem Ctx.isRoot_own {c : Ctx} {id : Nat} (h : id < c.width) (hk : (c.var id).kind = .owned) : c.isRoot (c.slot id) :=
  .inl ⟨by simp [Site.slot], by simp only [Site.slot]; omega, by simpa [Site.slot] using hk⟩

theorem Ctx.isRoot_lt {c : Ctx} {i : Nat} (h : c.isRoot i) : i < c.top := by
  rcases h with h | h
  · exact h.2.1
  · have := h.1; show i < c.off + c.width; omega

theorem Ctx.isRoot_slot {c : Ctx} {id : Nat} (h : c.isRoot (c.slot id)) : (c.var id).kind = .owned := by
  rcases h with h | h
  · simpa [Site.slot] using h.2.2
  · simp only [Site.slot] at h; omega

def ownersIn (m : Mem) (a : Nat) (id : Nat) : Nat := if c.isRoot id then ((m.loc id).map (occ a)).getD 0 else 0
def ownersAt (m : Mem) (a : Nat) (b : Nat) : Nat := ((m.heap b).map fun o => occ a o.val).getD 0

/-- How many owners an object has in this function and on the heap. -/
def owners (m : Mem) (a : Nat) : Nat :=
  sum c.top (ownersIn c m a) + sum m.size (ownersAt m a) + m.pending.count a

def IsRoot (m : Mem) : Base → Prop
  | .var id => c.isRoot id
  | .obj a => a < m.size

/-- Each object counts its owners. `extra` are those that are somewhere else. -/
structure Counts (m : Mem) (extra : Nat → Nat) : Prop where
  fresh : ∀ a, m.size ≤ a → m.heap a = none
  count : ∀ a, m.count a = owners c m a + extra a
  /-- Nobody can put an address into something on the heap. -/
  data : ∀ a o, m.heap a = some o → o.val.isData = true

variable {c} {m : Mem} {extra : Nat → Nat}

theorem ownersOf_le {base : Base} {v : V} (hr : IsRoot c m base) (hv : m.content base = some v) (a : Nat) : occ a v ≤ owners c m a := by
  unfold owners
  cases base with
  | var id =>
    have h := le_sum (ownersIn c m a) (Ctx.isRoot_lt hr)
    have : ownersIn c m a id = occ a v := by simp only [Mem.content] at hv; simp [ownersIn, show c.isRoot id from hr, hv]
    omega
  | obj b =>
    have h := le_sum (ownersAt m a) hr
    have : ownersAt m a b = occ a v := by
      simp only [Mem.content, Option.map_eq_some_iff] at hv
      obtain ⟨o, ho, rfl⟩ := hv
      simp [ownersAt, ho]
    omega

/-- Those that have been given up count as well. -/
theorem ownersOf_le' {base : Base} {v : V} (hr : IsRoot c m base) (hv : m.content base = some v) (a : Nat) :
    occ a v + m.pending.count a ≤ owners c m a := by
  have h := ownersOf_le (m := { m with pending := [] }) (c := c) (base := base) (v := v)
    (by cases base <;> exact hr) (by cases base <;> exact hv) a
  have : owners c { m with pending := [] } a + m.pending.count a = owners c m a := by
    show sum _ (ownersIn c m a) + sum _ (ownersAt m a) + List.count a [] + _ = _
    unfold owners; simp
  omega

/-- Two different places cannot both point at an object with a single owner. -/
theorem ownersOf_two {b₁ b₂ : Base} {v₁ v₂ : V} (h₁ : IsRoot c m b₁) (h₂ : IsRoot c m b₂) (hv₁ : m.content b₁ = some v₁)
    (hv₂ : m.content b₂ = some v₂) (h : b₁ ≠ b₂) (a : Nat) : occ a v₁ + occ a v₂ ≤ owners c m a := by
  have var_ : ∀ {id v}, c.isRoot id → m.content (.var id) = some v → ownersIn c m a id = occ a v := by
    intro id v hr hv; simp only [Mem.content] at hv; simp [ownersIn, hr, hv]
  have obj_ : ∀ {b v}, m.content (.obj b) = some v → ownersAt m a b = occ a v := by
    intro b v hv
    simp only [Mem.content, Option.map_eq_some_iff] at hv
    obtain ⟨o, ho, rfl⟩ := hv
    simp [ownersAt, ho]
  unfold owners
  cases b₁ with
  | var i => cases b₂ with
    | var j =>
      have := two_le_sum (ownersIn c m a) (Ctx.isRoot_lt h₁) (Ctx.isRoot_lt h₂) (by intro e; exact h (by rw [e]))
      rw [var_ h₁ hv₁, var_ h₂ hv₂] at this; omega
    | obj j =>
      have h3 := le_sum (ownersIn c m a) (Ctx.isRoot_lt h₁)
      have h4 := le_sum (ownersAt m a) h₂
      rw [var_ h₁ hv₁] at h3; rw [obj_ hv₂] at h4; omega
  | obj i => cases b₂ with
    | var j =>
      have h3 := le_sum (ownersIn c m a) (Ctx.isRoot_lt h₂)
      have h4 := le_sum (ownersAt m a) h₁
      rw [var_ h₂ hv₂] at h3; rw [obj_ hv₁] at h4; omega
    | obj j =>
      have := two_le_sum (ownersAt m a) h₁ h₂ (by intro e; exact h (by rw [e]))
      rw [obj_ hv₁, obj_ hv₂] at this; omega

theorem Counts.there (_ : Counts c m extra) {a : Nat} (hc : 0 < m.count a) : ∃ o, m.heap a = some o := by
  unfold Mem.count at hc
  cases ho : m.heap a with
  | none => simp [ho] at hc
  | some o => exact ⟨o, rfl⟩

theorem Counts.inside (h : Counts c m extra) {a : Nat} {o : Obj} (ho : m.heap a = some o) : a < m.size := by
  by_cases ha : a < m.size
  · exact ha
  · rw [h.fresh a (by omega)] at ho; cases ho

/-! ## The monad of the machine -/

theorem run_ok {α β : Type} {x : Run α} {f : α → Run β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem run_error {α β : Type} {x : Run α} {f : α → Run β} {e : Fault} (h : (x >>= f) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => cases h; exact .inl rfl
  | ok a => exact .inr ⟨a, rfl, h⟩

theorem run_pure {α : Type} {a b : α} (h : (pure a : Run α) = .ok b) : a = b := by cases h; rfl
theorem run_no_error {α : Type} {a : α} {e : Fault} (h : (pure a : Run α) = .error e) : False := by cases h

/-! ## Values at places -/

theorem at_ok {loc : Loc} {v : V} (h : m.at? loc = .ok v) : ∃ w, m.content loc.base = some w ∧ w.get loc.path = some v := by
  unfold Mem.at? at h
  split at h
  · cases h
  · split at h
    · rename_i w hw _ v' hv; cases h; exact ⟨w, hw, hv⟩
    · cases h

theorem at_of {loc : Loc} {v w : V} (hw : m.content loc.base = some w) (hv : w.get loc.path = some v) : m.at? loc = .ok v := by
  simp [Mem.at?, hw, hv, pure, Except.pure]

theorem follow_append (m : Mem) (alone : Bool) (loc : Loc) (p q : List Step) :
    m.follow alone loc (p ++ q) = (m.follow alone loc p).bind fun loc => m.follow alone loc q := by
  induction p generalizing loc with
  | nil => rfl
  | cons s p ih =>
    cases s with
    | field n => simpa [Mem.follow] using ih _
    | inside =>
      simp only [List.cons_append, Mem.follow, bind, Except.bind]
      cases m.at? loc with
      | error e => rfl
      | ok v =>
        cases v with
        | ref a =>
          dsimp only
          split
          · rfl
          · exact ih _
        | num | tag | code | addr | view | nil | cons => rfl
    | value | part | element => rfl

/-- Whether the owners are looked at makes no difference, if nothing is wrong. -/
theorem follow_weaken {loc loc' : Loc} {p : List Step} (h : m.follow true loc p = .ok loc') : m.follow false loc p = .ok loc' := by
  induction p generalizing loc with
  | nil => exact h
  | cons s p ih =>
    cases s with
    | field n => simp only [Mem.follow] at h ⊢; exact ih h
    | inside =>
      simp only [Mem.follow, bind, Except.bind] at h ⊢
      cases hv : m.at? loc with
      | error e => simp [hv] at h
      | ok v =>
        rw [hv] at h
        cases v with
        | ref a =>
          dsimp only at h ⊢
          split at h
          · cases h
          · simpa using ih h
        | num | tag | code | addr | view | nil | cons => cases h
    | value | part | element => cases h

/-- A place in a variable or object that is there, whose pointers lead to objects that are there. -/
def Fine (m : Mem) (base : Base) : Prop := ∃ v, m.content base = some v ∧ ∀ a, 0 < occ a v → ∃ o, m.heap a = some o

theorem Counts.fine (h : Counts c m extra) {base : Base} {v : V} (hr : IsRoot c m base) (hv : m.content base = some v) : Fine m base := by
  refine ⟨v, hv, fun a ha => h.there ?_⟩
  have := ownersOf_le hr hv a
  have := h.count a
  omega

theorem Counts.fineObj (h : Counts c m extra) {a : Nat} {o : Obj} (ho : m.heap a = some o) : Fine m (.obj a) :=
  h.fine (c := c) (v := o.val) (h.inside ho) (by simp [Mem.content, ho])

/-- Following pointers never leads to memory that was released. -/
theorem follow_fine (h : Counts c m extra) {loc : Loc} (hf : Fine m loc.base) (p : List Step) :
    ∀ loc', m.follow false loc p = .ok loc' → Fine m loc'.base := by
  induction p generalizing loc with
  | nil => simp [Mem.follow, pure, Except.pure]; exact hf
  | cons s p ih =>
    cases s with
    | field n => simpa [Mem.follow] using ih (loc := ⟨loc.base, loc.path ++ [n]⟩) hf
    | inside =>
      simp only [Mem.follow, bind, Except.bind]
      obtain ⟨w, hw, ho⟩ := hf
      cases hv : m.at? loc with
      | error e => intro _ h'; cases h'
      | ok v =>
        cases v with
        | ref a =>
          obtain ⟨w', hw', hg⟩ := at_ok hv
          rw [hw] at hw'; cases hw'
          have ha : 0 < occ a w := by have := occ_get hg a; simp [occ] at this; omega
          obtain ⟨o, hoa⟩ := ho a ha
          simpa using ih (loc := ⟨.obj a, []⟩) (h.fineObj hoa)
        | num | tag | code | addr | view | nil | cons => intro _ h'; cases h'
    | value | part | element => intro _ h'; cases h'

/-- What is there can be looked at: at most, a value has another shape than its type says. -/
theorem at_fine {loc : Loc} (hf : Fine m loc.base) : m.at? loc ≠ .error .memory := by
  obtain ⟨v, hv, _⟩ := hf
  unfold Mem.at?
  rw [hv]
  dsimp only
  split <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem field_data {v w : V} {n : Nat} (h : v.isData = true) (hf : v.field n = some w) : w.isData = true := by
  induction v generalizing n with
  | num | tag | code | addr | view | ref | nil => simp [V.field] at hf
  | cons h' t _ ih =>
    simp only [V.isData, Bool.and_eq_true] at h
    cases n with
    | zero => simp [V.field] at hf; subst hf; exact h.1
    | succ n => exact ih h.2 hf

theorem get_data {v w : V} {path : List Nat} (h : v.isData = true) (hg : v.get path = some w) : w.isData = true := by
  induction path generalizing v with
  | nil => simp [V.get] at hg; subst hg; exact h
  | cons n path ih =>
    simp only [V.get, Option.bind_eq_some_iff] at hg
    obtain ⟨part, h₁, h₂⟩ := hg
    exact ih (field_data h h₁) h₂

theorem setField_data {v w : V} {n : Nat} (h : v.isData = true) (hw : w.isData = true) : (v.setField n w).isData = true := by
  induction v generalizing n with
  | num | tag | code | addr | view | ref | nil => simpa [V.setField] using h
  | cons h' t _ ih =>
    simp only [V.isData, Bool.and_eq_true] at h
    cases n with
    | zero => simp [V.setField, V.isData, hw, h.2]
    | succ n => simp [V.setField, V.isData, h.1, ih h.2]

theorem set_data {v w : V} {path : List Nat} (h : v.isData = true) (hw : w.isData = true) : (v.set path w).isData = true := by
  induction path generalizing v with
  | nil => exact hw
  | cons n path ih =>
    simp only [V.set]
    split
    · rename_i part hp; exact setField_data h (ih (field_data h hp))
    · exact h

theorem data_addrs {v : V} (h : v.isData = true) : v.addrs = [] := by
  induction v with
  | cons h' t ih₁ ih₂ => simp only [V.isData, Bool.and_eq_true] at h; simp [V.addrs, ih₁ h.1, ih₂ h.2]
  | addr | view => cases h
  | _ => rfl

theorem data_views {v : V} (h : v.isData = true) : v.views = [] := by
  induction v with
  | cons h' t ih₁ ih₂ => simp only [V.isData, Bool.and_eq_true] at h; simp [V.views, ih₁ h.1, ih₂ h.2]
  | addr | view => cases h
  | _ => rfl

theorem isBits_spec {v : V} (h : v.isBits = true) : v.isData = true ∧ ∀ a, occ a v = 0 := by
  simp only [V.isBits, Bool.and_eq_true, List.isEmpty_iff] at h
  refine ⟨h.2, fun a => ?_⟩
  rw [← occ_refs, h.1]; simp

theorem isBits_refs {v : V} (h : v.isBits = true) : v.refs = [] := by
  simp only [V.isBits, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.1

theorem isBits_of {v : V} (h : v.isData = true) (h0 : ∀ a, occ a v = 0) : v.isBits = true := by
  simp only [V.isBits, Bool.and_eq_true, List.isEmpty_iff]
  refine ⟨?_, h⟩
  cases hr : v.refs with
  | nil => rfl
  | cons a l => have := h0 a; rw [← occ_refs, hr] at this; simp at this

/-! ## Where a place is -/

def fields (path : List Nat) : List Step := path.map .field

/-- How a path came to where it is: there are only fields after the last pointer. -/
theorem follow_split {alone : Bool} {id : Nat} {p : List Step} {loc : Loc} (h : m.follow alone ⟨.var id, []⟩ p = .ok loc) :
    (loc.base = .var id ∧ p = fields loc.path) ∨
    (∃ q a before, loc.base = .obj a ∧ p = q ++ .inside :: fields loc.path ∧ m.follow alone ⟨.var id, []⟩ q = .ok before ∧
      m.at? before = .ok (.ref a) ∧ (alone = true → m.count a = 1)) := by
  induction hn : p.length generalizing p loc with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp hn
    subst this
    simp [Mem.follow, pure, Except.pure] at h; subst h
    exact .inl ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨q, s, rfl⟩ : ∃ q s, p = q ++ [s] := by
      rcases List.eq_nil_or_concat p with rfl | ⟨q, s, rfl⟩
      · simp at hn
      · exact ⟨q, s, by simp⟩
    rw [follow_append] at h
    cases hq : m.follow alone ⟨.var id, []⟩ q with
    | error e => simp [hq, Except.bind] at h
    | ok before =>
      simp only [hq, Except.bind] at h
      cases s with
      | field k =>
        simp [Mem.follow, pure, Except.pure] at h; subst h
        rcases ih hq (by simp at hn; exact hn) with ⟨h₁, h₂⟩ | ⟨q', a, b', h₁, h₂, h₃, h₄, h₅⟩
        · exact .inl ⟨h₁, by simp [fields, h₂]⟩
        · exact .inr ⟨q', a, b', h₁, by simp [fields, h₂], h₃, h₄, h₅⟩
      | inside =>
        simp only [Mem.follow, bind, Except.bind] at h
        cases hv : m.at? before with
        | error e => simp [hv] at h
        | ok v =>
          rw [hv] at h
          cases v with
          | ref a =>
            dsimp only at h
            split at h
            · cases h
            · rename_i hc
              simp [pure, Except.pure] at h; subst h
              refine .inr ⟨q, a, before, rfl, by simp [fields], hq, hv, ?_⟩
              intro ha; subst ha
              simpa using hc
          | num | tag | code | addr | view | nil | cons => cases h
      | value | part | element => cases h

theorem root_of_follow (h : Counts c m extra) {alone : Bool} {id : Nat} (hid : c.isRoot id) {p : List Step} {loc : Loc} {v : V}
    (hf : m.follow alone ⟨.var id, []⟩ p = .ok loc) (hv : m.at? loc = .ok v) : IsRoot c m loc.base := by
  rcases follow_split hf with ⟨h₁, _⟩ | ⟨_, a, _, h₁, _⟩
  · rw [h₁]; exact hid
  · obtain ⟨w, hw, _⟩ := at_ok hv
    rw [h₁] at hw ⊢
    simp only [Mem.content, Option.map_eq_some_iff] at hw
    obtain ⟨o, ho, _⟩ := hw
    exact h.inside ho

/-- Two places that hold a pointer to an object with one owner are the same. -/
theorem same_place (h : Counts c m extra) {a : Nat} (ha : m.count a = 1) {l₁ l₂ : Loc} (r₁ : IsRoot c m l₁.base) (r₂ : IsRoot c m l₂.base)
    (h₁ : m.at? l₁ = .ok (.ref a)) (h₂ : m.at? l₂ = .ok (.ref a)) : l₁ = l₂ := by
  obtain ⟨v₁, hv₁, hg₁⟩ := at_ok h₁
  obtain ⟨v₂, hv₂, hg₂⟩ := at_ok h₂
  have o₁ : 1 ≤ occ a v₁ := by have := occ_get hg₁ a; simpa [occ] using this
  have o₂ : 1 ≤ occ a v₂ := by have := occ_get hg₂ a; simpa [occ] using this
  have hc := h.count a
  by_cases hb : l₁.base = l₂.base
  · have : v₁ = v₂ := by rw [hb, hv₂] at hv₁; exact (Option.some.inj hv₁).symm
    subst this
    have hle := ownersOf_le r₁ hv₁ a
    have := one_way hg₁ hg₂ (by omega)
    cases l₁; cases l₂; simp_all
  · have := ownersOf_two r₁ r₂ hv₁ hv₂ hb a
    omega

/-- If a place has everything on the way for itself, then any other place in the same variable or object has taken the same way there. -/
theorem same_way (h : Counts c m extra) {i j : Nat} (hi : c.isRoot i) (hj : c.isRoot j) {p q : List Step} {l₁ l₂ : Loc}
    (h₁ : m.follow true ⟨.var i, []⟩ p = .ok l₁) (h₂ : m.follow false ⟨.var j, []⟩ q = .ok l₂) (hb : l₁.base = l₂.base) :
    i = j ∧ ∃ way, p = way ++ fields l₁.path ∧ q = way ++ fields l₂.path := by
  induction hn : p.length using Nat.strongRecOn generalizing p q l₁ l₂ with
  | ind n ih =>
    rcases follow_split h₁ with ⟨b₁, e₁⟩ | ⟨p', a, before₁, b₁, e₁, f₁, r₁, c₁⟩ <;>
    rcases follow_split h₂ with ⟨b₂, e₂⟩ | ⟨q', a', before₂, b₂, e₂, f₂, r₂, _⟩
    · rw [b₁, b₂] at hb; cases hb
      exact ⟨rfl, [], by simpa using e₁, by simpa using e₂⟩
    · rw [b₁, b₂] at hb; cases hb
    · rw [b₁, b₂] at hb; cases hb
    · rw [b₁, b₂] at hb; cases hb
      have := same_place h (c₁ rfl) (root_of_follow h hi f₁ r₁) (root_of_follow h hj f₂ r₂) r₁ r₂
      subst this
      obtain ⟨hij, way, e₃, e₄⟩ := ih p'.length (by subst hn; rw [e₁]; simp) f₁ f₂ rfl rfl
      refine ⟨hij, p' ++ [.inside], by simp [e₁], ?_⟩
      rw [e₂, e₃, e₄]; simp

/-! ## Relations between paths -/

def simple (p : List Step) : Prop := ∀ s ∈ p, s = .inside ∨ ∃ n, s = .field n

theorem follow_simple {alone : Bool} {loc l : Loc} {p : List Step} (h : m.follow alone loc p = .ok l) : simple p := by
  induction p generalizing loc with
  | nil => intro s hs; cases hs
  | cons s p ih =>
    intro x hx
    cases s with
    | field n => rcases List.mem_cons.mp hx with rfl | hx
                 · exact .inr ⟨n, rfl⟩
                 · exact ih (by simpa [Mem.follow] using h) x hx
    | inside =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl rfl
      · simp only [Mem.follow, bind, Except.bind] at h
        split at h
        · cases h
        · split at h
          · split at h
            · cases h
            · exact ih h x hx
          · cases h
    | value | part | element => cases h

theorem relation_append (w p q : List Step) : relation (w ++ p) (w ++ q) = relation p q := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [relation, ih]

theorem relation_prefix (p q : List Step) : relation p (p ++ q) = .contains := by
  have := relation_append p [] q
  simpa [relation] using this

theorem relation_isPart (p : List Step) (s : Step) (q : List Step) : relation (p ++ s :: q) p = .isPart := by
  have := relation_append p (s :: q) []
  simpa [relation] using this

/-- For two simple paths, it is always clear how they are related. -/
theorem relation_cases {p q : List Step} (h : relation p q = .contains) (hp : simple p) (hq : simple q) : p <+: q := by
  induction p generalizing q with
  | nil => exact List.nil_prefix
  | cons s p ih =>
    cases q with
    | nil => simp [relation] at h
    | cons t q =>
      have hp' : simple p := fun x hx => hp x (by simp [hx])
      have hq' : simple q := fun x hx => hq x (by simp [hx])
      rcases hp s (by simp) with rfl | ⟨m, rfl⟩ <;> rcases hq t (by simp) with rfl | ⟨n, rfl⟩
      · simp [relation] at h
        simpa using ih h hp' hq'
      · simp [relation] at h
      · simp [relation] at h
      · by_cases hmn : m = n
        · subst hmn; simp [relation] at h; simpa using ih h hp' hq'
        · simp [relation, hmn] at h

theorem prefix_fields {a b : List Nat} (h : a <+: b) : fields a <+: fields b := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨fields r, by simp [fields]⟩

/-! ## Changes -/

/-- `m'` is like `m`, except for what is at a place. -/
structure Changed (m m' : Mem) (loc : Loc) (new : V) : Prop where
  same : ∀ base, base ≠ loc.base → m'.content base = m.content base
  here : ∀ v, m.content loc.base = some v → m'.content loc.base = some (v.set loc.path new)
  nothing : ∀ {v}, m.content loc.base = none → m'.content loc.base = some v → False

/-- A place that has nothing in common with the one that changes looks the same afterwards. -/
theorem at_change {m' : Mem} {loc l : Loc} {new v : V} (hc : Changed m m' loc new) (h : l.base = loc.base → Apart loc.path l.path) (hv : m.at? l = .ok v) :
    m'.at? l = .ok v := by
  obtain ⟨w, hw, hg⟩ := at_ok hv
  by_cases hb : l.base = loc.base
  · rw [hb] at hw
    exact at_of (by rw [hb]; exact hc.here w hw) (by rw [get_set_apart (h hb)]; exact hg)
  · exact at_of (by rw [hc.same _ hb]; exact hw) hg

/-- If nothing that is read on the way to a place is a part of what changes, the place is still where it was, with the same value. -/
theorem follow_again {m' : Mem} {j : Nat} {q : List Step} {loc l : Loc} {new v : V} (hc : Changed m m' loc new)
    (hq : m.follow false ⟨.var j, []⟩ q = .ok l) (hv : m.at? l = .ok v)
    (ha : ∀ (q₁ q₂ : List Step) (l₁ : Loc), q = q₁ ++ q₂ → (q₂ = [] ∨ ∃ r, q₂ = .inside :: r) →
      m.follow false ⟨.var j, []⟩ q₁ = .ok l₁ → l₁.base = loc.base → Apart loc.path l₁.path) :
    m'.follow false ⟨.var j, []⟩ q = .ok l ∧ m'.at? l = .ok v := by
  have again : ∀ (q₂ q₁ : List Step) (l₁ : Loc), q = q₁ ++ q₂ → m.follow false ⟨.var j, []⟩ q₁ = .ok l₁ →
      m.follow false l₁ q₂ = .ok l → m'.follow false l₁ q₂ = .ok l := by
    intro q₂
    induction q₂ with
    | nil => intro q₁ l₁ _ _ h; exact h
    | cons s q₂ ih =>
      intro q₁ l₁ e hf hl
      have step : ∀ l₂, m.follow false l₁ [s] = .ok l₂ → m.follow false ⟨.var j, []⟩ (q₁ ++ [s]) = .ok l₂ := by
        intro l₂ hs; rw [follow_append, hf]; exact hs
      cases s with
      | field n =>
        simp only [Mem.follow] at hl ⊢
        exact ih (q₁ ++ [.field n]) _ (by simp [e]) (step _ rfl) hl
      | inside =>
        have ha := fun w (hw : m.at? l₁ = .ok w) => at_change hc (ha q₁ (.inside :: q₂) l₁ e (.inr ⟨q₂, rfl⟩) hf) hw
        simp only [Mem.follow, bind, Except.bind] at hl ⊢
        cases hv : m.at? l₁ with
        | error e => simp [hv] at hl
        | ok w =>
          rw [ha w hv]
          rw [hv] at hl
          cases w with
          | ref a =>
            simp only [Bool.false_and] at hl ⊢
            exact ih (q₁ ++ [.inside]) ⟨.obj a, []⟩ (by simp [e])
              (step _ (by simp [Mem.follow, bind, Except.bind, hv, pure, Except.pure])) hl
          | num | tag | code | addr | view | nil | cons => cases hl
      | value | part | element => cases hl
  exact ⟨again q [] _ rfl rfl hq, at_change hc (ha q [] l (by simp) (.inl rfl) hq) hv⟩

/-- The place that changes has everything on the way for itself. Whatever is apart from it stays as it is. -/
theorem follow_change (h : Counts c m extra) {m' : Mem} {i j : Nat} (hi : c.isRoot i) (hj : c.isRoot j) {p q : List Step}
    {loc l : Loc} {new old v : V} (hp : m.follow true ⟨.var i, []⟩ p = .ok loc) (hc : Changed m m' loc new)
    (hold : m.at? loc = .ok old) (hq : m.follow false ⟨.var j, []⟩ q = .ok l) (hv : m.at? l = .ok v) (hr : i = j → ¬ q <+: p ∧ ¬ p <+: q) :
    m'.follow false ⟨.var j, []⟩ q = .ok l ∧ m'.at? l = .ok v := by
  apply follow_again hc hq hv
  intro q₁ q₂ l₁ hq₁ hq₂ hf hb
  obtain ⟨hij, way, e₁, e₂⟩ := same_way h hi hj hp hf hb.symm
  have hr := hr hij
  have split : ∀ a b : List Nat, fields (a ++ b) = fields a ++ fields b := by simp [fields]
  constructor
  · rintro ⟨r, hr'⟩
    exact hr.2 ⟨fields r ++ q₂, by rw [hq₁, e₁, e₂, ← hr', split]; simp⟩
  · rintro ⟨r, hr'⟩
    rcases hq₂ with rfl | ⟨t, rfl⟩
    · exact hr.1 ⟨fields r, by rw [hq₁, e₁, e₂, ← hr', split]; simp⟩
    · cases r with
      | nil => exact hr.2 ⟨.inside :: t, by rw [hq₁, e₁, e₂, ← hr']; simp⟩
      | cons n r =>
        -- There would be a pointer in the middle of the fields that lead to what changes.
        rw [hq₁, follow_append, hf] at hq
        simp only [Except.bind, Mem.follow, bind] at hq
        cases hu : m.at? l₁ with
        | error e => rw [hu] at hq; cases hq
        | ok u =>
          rw [hu] at hq
          cases u with
          | ref a =>
            obtain ⟨x, hx, hg⟩ := at_ok hu
            obtain ⟨y, hy, hg'⟩ := at_ok hold
            rw [hb] at hx; rw [hx] at hy; cases hy
            rw [← hr', get_append, hg] at hg'
            simp [V.get, V.field] at hg'
          | num | tag | code | addr | view | nil | cons => cases hq

/-- The same for a pointer that is on the way to what changes. -/
theorem follow_before (h : Counts c m extra) {m' : Mem} {i : Nat} (hi : c.isRoot i) {p q r : List Step}
    {loc l : Loc} {new v : V} (hp : m.follow true ⟨.var i, []⟩ p = .ok loc) (hc : Changed m m' loc new)
    (hq : m.follow false ⟨.var i, []⟩ q = .ok l) (hv : m.at? l = .ok v) (hr : p = q ++ .inside :: r) :
    m'.follow false ⟨.var i, []⟩ q = .ok l ∧ m'.at? l = .ok v := by
  apply follow_again hc hq hv
  intro q₁ q₂ l₁ hq₁ _ hf hb
  obtain ⟨_, way, e₁, e₂⟩ := same_way h hi hi hp hf hb.symm
  -- After the last pointer on the way to `p`, there are only fields.
  exfalso
  rw [hr, hq₁, e₂, List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at e₁
  have : Step.inside ∈ fields loc.path := by rw [← e₁]; simp
  simp [fields] at this

end Mir
