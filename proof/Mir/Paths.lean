import Mir.Lemmas

/-!
Following paths through memory. The main result is `follow_change`: when everything on the way to a place has a single owner, a change there
cannot be seen from any place that is apart from it.
-/

namespace Mir
open V

/-- What the functions have that wait for this one. Their variables come after its own, so that number `n` of them is `locals.length + n`. -/
structure Outer where
  count : Nat
  /-- The variables that own something. -/
  root : Nat → Bool
  /-- How everything was when this function was called. Their variables start at 0 there. -/
  mem : Mem
  /-- What they know to have no other owners. -/
  alone : Nat → List Step → Prop
  /-- What they have lent to the functions that they called, who can change it. There is nothing in these places until then. -/
  hole : Nat → List Step → Prop

/-- A function that was called by others. -/
structure Ctx extends Context where
  outer : Outer
  /-- What this function has lent. Only while it waits. -/
  own : Nat → List Step → Prop

instance : Coe Ctx Context := ⟨Ctx.toContext⟩

variable (c : Ctx)

/-- How many variables a function has. -/
abbrev Context.width (c : Context) : Nat := c.function.locals.length

/-- What belongs to somebody: the variables that own something or can change what was lent to them, also those of the callers, and all objects. -/
def Ctx.isRoot (id : Nat) : Prop :=
  if id < c.width then (c.var id).kind ≠ .borrowed else id < c.width + c.outer.count ∧ c.outer.root (id - c.width) = true

instance (id : Nat) : Decidable (c.isRoot id) := by unfold Ctx.isRoot; infer_instance

theorem Ctx.isRoot_own {c : Ctx} {id : Nat} (h : id < c.width) (hk : (c.var id).kind ≠ .borrowed) : c.isRoot id := by
  unfold Ctx.isRoot; rw [if_pos h]; exact hk

theorem Ctx.isRoot_lt {c : Ctx} {id : Nat} (h : c.isRoot id) : id < c.width + c.outer.count := by
  unfold Ctx.isRoot at h
  split at h
  · omega
  · exact h.1

theorem Ctx.isRoot_outer {c : Ctx} {r : Nat} (h : r < c.outer.count) (hr : c.outer.root r = true) : c.isRoot (c.width + r) := by
  unfold Ctx.isRoot; rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact ⟨by omega, hr⟩

def ownersIn (m : Mem) (a : Nat) (id : Nat) : Nat := if c.isRoot id then ((m.loc id).map (occ a)).getD 0 else 0
def ownersAt (m : Mem) (a : Nat) (b : Nat) : Nat := ((m.heap b).map fun o => occ a o.val).getD 0

/-- How many owners an object has in this function and on the heap. -/
def owners (m : Mem) (a : Nat) : Nat :=
  sum (c.width + c.outer.count) (ownersIn c m a) + sum m.size (ownersAt m a) + m.pending.count a

def IsRoot (m : Mem) : Base → Prop
  | .var id => c.isRoot id
  | .obj a => a < m.size

/-- Each object counts its owners. `extra` are those that are somewhere else. -/
structure Counts (m : Mem) (extra : Nat → Nat) : Prop where
  fresh : ∀ a, m.size ≤ a → m.heap a = none
  count : ∀ a, m.count a = owners c m a + extra a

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

/-! ## Values at places -/

theorem at_ok {loc : Loc} {v : V} (h : m.at? loc = .ok v) : ∃ w, m.content loc.base = some w ∧ w.get loc.path = some v := by
  unfold Mem.at? at h
  split at h
  · cases h
  · split at h
    · rename_i w hw _ v' hv; cases h; exact ⟨w, hw, hv⟩
    · split at h <;> cases h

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
        | num | tag | code | lent | nil | cons => rfl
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
        | num | tag | code | lent | nil | cons => cases h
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
        | num | tag | code | lent | nil | cons => intro _ h'; cases h'
    | value | part | element => intro _ h'; cases h'

theorem hits_spec {v : V} {path : List Nat} (h : v.hits path = true) : ∃ before n after, path = before ++ n :: after ∧ v.get before = some .lent := by
  induction path generalizing v with
  | nil => simp [hits] at h
  | cons n path ih =>
    simp only [hits, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact ⟨[], n, path, rfl, rfl⟩
    · cases hf : v.field n with
      | none => rw [hf] at h; cases h
      | some part =>
        rw [hf] at h
        obtain ⟨before, k, after, rfl, h'⟩ := ih h
        exact ⟨n :: before, k, after, rfl, by simp [V.get, hf, h']⟩

/-- What can go wrong when somebody looks at a place that is there: only that something around it is lent. -/
theorem at_fine {loc : Loc} (hf : Fine m loc.base) (h : m.at? loc = .error .memory) :
    ∃ before n after, loc.path = before ++ n :: after ∧ m.at? ⟨loc.base, before⟩ = .ok .lent := by
  obtain ⟨w, hw, _⟩ := hf
  unfold Mem.at? at h
  rw [hw] at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hh
      obtain ⟨before, n, after, h₁, h₂⟩ := hits_spec hh
      exact ⟨before, n, after, h₁, at_of hw h₂⟩
    · cases h

theorem whole_cons (h t : V) : (cons h t).whole = (h.whole && (decide (t = .lent) || t.whole)) := by
  cases t <;> simp [V.whole]

theorem whole_spec {v : V} (h : v.whole = false) : ∃ path, v.get path = some .lent := by
  induction v with
  | num | tag | code | ref | nil => simp [V.whole] at h
  | lent => exact ⟨[], rfl⟩
  | cons x t ih₁ ih₂ =>
    rw [whole_cons, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · obtain ⟨path, hp⟩ := ih₁ h; exact ⟨0 :: path, by simpa [V.get, V.field] using hp⟩
    · cases t with
      | lent => simp at h
      | num | tag | code | ref | nil => simp [V.whole] at h
      | cons y t =>
        obtain ⟨path, hp⟩ := ih₂ (by simpa using h)
        cases path with
        | nil => simp [V.get] at hp
        | cons n path => exact ⟨(n + 1) :: path, by simpa [V.get, V.field] using hp⟩

theorem get_whole {v w : V} {path : List Nat} (h : v.whole = true) (hg : v.get path = some w) : w.whole = true := by
  have field_ : ∀ {v w : V} {n : Nat}, v.whole = true → v.field n = some w → w.whole = true := by
    intro v
    induction v with
    | num | tag | code | lent | ref | nil => intro w n _ h; simp [V.field] at h
    | cons x t _ ih =>
      intro w n h hf
      rw [whole_cons, Bool.and_eq_true] at h
      cases n with
      | zero => simp [V.field] at hf; subst hf; exact h.1
      | succ n =>
        simp only [V.field] at hf
        cases t with
        | num | tag | code | lent | ref | nil => simp [V.field] at hf
        | cons y t => exact ih (by simpa using h.2) hf
  induction path generalizing v with
  | nil => simp [V.get] at hg; subst hg; exact h
  | cons n path ih =>
    simp only [V.get, Option.bind_eq_some_iff] at hg
    obtain ⟨part, h₁, h₂⟩ := hg
    exact ih (field_ h h₁) h₂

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
          | num | tag | code | lent | nil | cons => cases h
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

/-- The same place, if `w` variables come before. -/
def Loc.shift (w : Nat) (l : Loc) : Loc := match l.base with
  | .var i => ⟨.var (w + i), l.path⟩
  | .obj _ => l

/-! ## Relations between paths -/

def simple (p : List Step) : Prop := ∀ s ∈ p, s = .inside ∨ ∃ n, s = .field n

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

theorem set_lent {v new : V} {p q : List Nat} (hw : new.whole = true) (h : (v.set p new).get q = some .lent) : v.get q = some .lent := by
  induction p generalizing v q with
  | nil => have := get_whole hw h; simp [V.whole] at this
  | cons n p ih =>
    simp only [V.set] at h
    cases hf : v.field n with
    | none => rw [hf] at h; exact h
    | some part =>
      rw [hf] at h
      cases q with
      | nil =>
        have h : v.setField n (part.set p new) = .lent := by simpa [V.get] using h
        cases v with
        | cons x t => cases n <;> simp [V.setField] at h
        | num | tag | code | lent | ref | nil => simp [V.field] at hf
      | cons k q =>
        simp only [V.get, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨w, h₁, h₂⟩ := h
        by_cases hk : k = n
        · subst hk
          rw [field_setField hf] at h₁; cases h₁
          exact ⟨part, hf, ih h₂⟩
        · rw [field_setField_other hk] at h₁; exact ⟨w, h₁, h₂⟩

/-- Nothing is missing after something whole was put into a place, except for what was missing before. -/
theorem changed_lent {m' : Mem} {loc l : Loc} {new old : V} (hc : Changed m m' loc new) (hold : m.at? loc = .ok old) (hw : new.whole = true)
    (h : m'.at? l = .ok .lent) : m.at? l = .ok .lent := by
  obtain ⟨w, hw', hg⟩ := at_ok h
  by_cases hb : l.base = loc.base
  · obtain ⟨x, hx, _⟩ := at_ok hold
    rw [hb, hc.here x hx] at hw'; cases hw'
    exact at_of (by rw [hb]; exact hx) (set_lent hw hg)
  · rw [hc.same _ hb] at hw'; exact at_of hw' hg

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
          | num | tag | code | lent | nil | cons => cases hl
      | value | part | element => cases hl
  exact ⟨again q [] _ rfl rfl hq, at_change hc (ha q [] l (by simp) (.inl rfl) hq) hv⟩

/-- The place that changes has everything on the way for itself. Whatever is apart from it stays as it is. -/
theorem follow_change (h : Counts c m extra) {m' : Mem} {i j : Nat} (hi : c.isRoot i) (hj : c.isRoot j) {p q : List Step}
    {loc l : Loc} {new v : V} (hp : m.follow true ⟨.var i, []⟩ p = .ok loc) (hc : Changed m m' loc new)
    (hq : m.follow false ⟨.var j, []⟩ q = .ok l) (hv : m.at? l = .ok v) (hr : i = j → relation q p = .disjoint) :
    m'.follow false ⟨.var j, []⟩ q = .ok l ∧ m'.at? l = .ok v := by
  apply follow_again hc hq hv
  intro q₁ q₂ l₁ hq₁ hq₂ hf hb
  obtain ⟨hij, way, e₁, e₂⟩ := same_way h hi hj hp hf hb.symm
  have hr := hr hij
  have split : ∀ a b : List Nat, fields (a ++ b) = fields a ++ fields b := by simp [fields]
  constructor
  · rintro ⟨r, hr'⟩
    rw [hq₁, e₁, e₂, ← hr', split, List.append_assoc, relation_append, List.append_assoc] at hr
    cases hs : fields r ++ q₂ with
    | nil =>
      rw [hs] at hr
      have := relation_prefix (fields loc.path) []
      simp at this hr
      rw [this] at hr; cases hr
    | cons s t => rw [hs, relation_isPart] at hr; cases hr
  · rintro ⟨r, hr'⟩
    rw [hq₁, e₁, e₂, ← hr', split, List.append_assoc, relation_append, relation_append] at hr
    rcases hq₂ with rfl | ⟨t, rfl⟩
    · simp [relation] at hr
    · cases r with
      | nil => simp [fields, relation] at hr
      | cons n r => simp [fields, relation] at hr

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
