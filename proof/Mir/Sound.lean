import Mir.Places

/-!
The invariant: what the checker knows about the variables is true about the memory.

An address is the end of a path from a variable that owns something, a `Way`. Everything that anybody relies on is about ways: what has no other owners, which case
a value has, where the bits of a borrowed variable come from, and which places somebody can change. `Interest` has all of that. A change is fine if it is at a way
that is `free`, and `Respects` says that a memory still has everything of interest. It does not matter who has changed it, and with how many steps.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-! ## Ways -/

/-- `b` is at `a`, or a part of it. -/
def Way.le (a b : Way) : Prop := a.root = b.root ∧ a.path <+: b.path

def Way.more (a : Way) (p : List Step) : Way := ⟨a.root, a.path ++ p⟩

/-- Two ways that have nothing in common. -/
def Sep (a b : Way) : Prop := ¬ a.le b ∧ ¬ b.le a

@[simp] theorem Way.more_root (a : Way) (p : List Step) : (a.more p).root = a.root := rfl
@[simp] theorem Way.more_path (a : Way) (p : List Step) : (a.more p).path = a.path ++ p := rfl
@[simp] theorem Way.more_nil (a : Way) : a.more [] = a := by simp [Way.more]
theorem Way.more_more (a : Way) (p q : List Step) : (a.more p).more q = a.more (p ++ q) := by simp [Way.more]

theorem Way.le_refl (a : Way) : a.le a := ⟨rfl, List.prefix_refl _⟩
theorem Way.le.le_trans {a b d : Way} (h₁ : a.le b) (h₂ : b.le d) : a.le d := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
theorem Way.le_more (a : Way) (p : List Step) : a.le (a.more p) := ⟨rfl, List.prefix_append _ _⟩
theorem Way.le_iff {a b : Way} : a.le b ↔ ∃ p, b = a.more p := by
  constructor
  · rintro ⟨h, p, hp⟩; exact ⟨p, by cases a; cases b; simp_all [Way.more]⟩
  · rintro ⟨p, rfl⟩; exact a.le_more p
theorem Way.le.antisymm {a b : Way} (h₁ : a.le b) (h₂ : b.le a) : a = b := by
  obtain ⟨p, rfl⟩ := Way.le_iff.mp h₁
  obtain ⟨q, hq⟩ := Way.le_iff.mp h₂
  have : (p ++ q) = [] := by
    have := congrArg Way.path hq
    simpa [Way.more] using this
  simp at this; simp [this.1]

/-- Two starts of the same way. -/
theorem Way.le.or {a b d : Way} (h₁ : a.le d) (h₂ : b.le d) : a.le b ∨ b.le a := by
  rcases List.prefix_or_prefix_of_prefix h₁.2 h₂.2 with h | h
  · exact .inl ⟨h₁.1.trans h₂.1.symm, h⟩
  · exact .inr ⟨h₂.1.trans h₁.1.symm, h⟩

theorem Way.more_le_more {a : Way} {p q : List Step} : (a.more p).le (a.more q) ↔ p <+: q := by
  simp [Way.le, List.prefix_append_right_inj]

theorem Sep.symm {a b : Way} (h : Sep a b) : Sep b a := ⟨h.2, h.1⟩
theorem Sep.mono {a b a' b' : Way} (h : Sep a b) (ha : a.le a') (hb : b.le b') : Sep a' b' := by
  constructor
  · intro h'; rcases Way.le.or (ha.le_trans h') hb with h' | h'
    · exact h.1 h'
    · exact h.2 h'
  · intro h'; rcases Way.le.or (hb.le_trans h') ha with h' | h'
    · exact h.2 h'
    · exact h.1 h'
theorem not_sep {a b : Way} (h : ¬ Sep a b) : a.le b ∨ b.le a := by
  by_cases h₁ : a.le b
  · exact .inl h₁
  · by_cases h₂ : b.le a
    · exact .inr h₂
    · exact absurd ⟨h₁, h₂⟩ h
theorem sep_roots {a b : Way} (h : a.root ≠ b.root) : Sep a b := ⟨fun h' => h h'.1, fun h' => h h'.1.symm⟩

/-- There is a pointer to an object at the end of a path, and all objects on the way, including that one, have a single owner. -/
def Sole (m : Mem) (w : Way) : Prop :=
  (∃ a, Holds m (home w.root) w.path (.ref a)) ∧ ∀ q r b, w.path ++ [.inside] = q ++ .inside :: r → Holds m (home w.root) q (.ref b) → m.count b = 1

/-- What nobody has the address of. -/
def NoTag (v : V) : Prop := ∀ t, v ≠ .tag t

/-- `m'` still has everything of interest. -/
structure Respects (I : Interest) (m m' : Mem) : Prop where
  none_ : ∀ i, i < I.below → m.loc i = none → m'.loc i = none
  loc : ∀ i, I.isVar i → I.root i = false → m'.loc i = m.loc i
  some_ : ∀ i, I.isVar i → (m'.loc i).isSome = (m.loc i).isSome
  data : ∀ i v, I.isVar i → I.root i = true → m.loc i = some v → v.isData = true → ∃ v', m'.loc i = some v' ∧ v'.isData = true
  bits : ∀ i v, I.isVar i → I.bits i → m.loc i = some v → v.isBits = true → ∃ v', m'.loc i = some v' ∧ v'.isBits = true
  still : ∀ w e v, I.still w → Holds m (home w.root) (w.path ++ e) v → Holds m' (home w.root) (w.path ++ e) v
  way : ∀ w l v, I.way w → m.follow true (home w.root) w.path = .ok l → m.at? l = .ok v → v.isData = true → NoTag v →
    m'.follow true (home w.root) w.path = .ok l ∧ ∃ v', m'.at? l = .ok v' ∧ v'.isData = true ∧ NoTag v'
  alone : ∀ w, I.alone w → Sole m w → Sole m' w
  tag : ∀ w t, I.tag w → Holds m (home w.root) (w.path ++ [.field 0]) (.tag t) → Holds m' (home w.root) (w.path ++ [.field 0]) (.tag t)

theorem Respects.refl (I : Interest) (m : Mem) : Respects I m m :=
  ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ => rfl, fun _ v _ _ h h' => ⟨v, h, h'⟩, fun _ v _ _ h h' => ⟨v, h, h'⟩, fun _ _ _ _ h => h,
    fun _ _ v _ h h' h₁ h₂ => ⟨h, v, h', h₁, h₂⟩, fun _ _ h => h, fun _ _ _ h => h⟩

theorem Respects.trans {I : Interest} {m₁ m₂ m₃ : Mem} (h₁ : Respects I m₁ m₂) (h₂ : Respects I m₂ m₃) : Respects I m₁ m₃ where
  none_ i hi h := h₂.none_ i hi (h₁.none_ i hi h)
  loc i hi hr := (h₂.loc i hi hr).trans (h₁.loc i hi hr)
  some_ i hi := (h₂.some_ i hi).trans (h₁.some_ i hi)
  data i v hi hr hv hd := by obtain ⟨v', h, h'⟩ := h₁.data i v hi hr hv hd; exact h₂.data i v' hi hr h h'
  bits i v hi hr hv hd := by obtain ⟨v', h, h'⟩ := h₁.bits i v hi hr hv hd; exact h₂.bits i v' hi hr h h'
  still w e v hw h := h₂.still w e v hw (h₁.still w e v hw h)
  way w l v hw hf hv hd ht := by
    obtain ⟨h, v', h₃, h₄, h₅⟩ := h₁.way w l v hw hf hv hd ht
    exact h₂.way w l v' hw h h₃ h₄ h₅
  alone w hw h := h₂.alone w hw (h₁.alone w hw h)
  tag w t hw h := h₂.tag w t hw (h₁.tag w t hw h)

/-- Whether a change at a way disturbs nobody. -/
structure Interest.Free (I : Interest) (w : Way) : Prop where
  facts : ∀ a, I.alone a ∨ I.tag a → ¬ w.le a
  still : ∀ a, I.still a → Sep w a
  way : ∀ a, I.way a → a.le w ∨ Sep w a

theorem Interest.Free.more {I : Interest} {w : Way} (h : I.Free w) {w' : Way} (hw : w.le w') : I.Free w' where
  facts a ha h' := h.facts a ha (hw.le_trans h')
  still a ha := (h.still a ha).mono hw (Way.le_refl a)
  way a ha := (h.way a ha).elim (fun h => .inl (h.le_trans hw)) fun h => .inr (h.mono hw (Way.le_refl a))

/-- A smaller interest. -/
structure Interest.Within (I J : Interest) : Prop where
  isVar : ∀ i, I.isVar i → J.isVar i
  below : I.below ≤ J.below
  root : ∀ i, I.isVar i → I.root i = J.root i
  alone : ∀ w, I.alone w → J.alone w
  tag : ∀ w, I.tag w → J.tag w
  still : ∀ w, I.still w → J.still w
  way : ∀ w, I.way w → J.way w
  bits : ∀ i, I.isVar i → I.bits i → J.bits i

theorem Respects.within {I J : Interest} (h : Respects J m m') (hw : I.Within J) : Respects I m m' where
  none_ i hi := h.none_ i (Nat.lt_of_lt_of_le hi hw.below)
  loc i hi hr := h.loc i (hw.isVar i hi) (by rw [← hw.root i hi]; exact hr)
  some_ i hi := h.some_ i (hw.isVar i hi)
  data i v hi hr := h.data i v (hw.isVar i hi) (by rw [← hw.root i hi]; exact hr)
  bits i v hi hr := h.bits i v (hw.isVar i hi) (hw.bits i hi hr)
  still w e v hi := h.still w e v (hw.still w hi)
  way w l v hi := h.way w l v (hw.way w hi)
  alone w hi := h.alone w (hw.alone w hi)
  tag w t hi := h.tag w t (hw.tag w hi)

theorem Interest.Free.within {I J : Interest} {w : Way} (h : J.Free w) (hw : I.Within J) : I.Free w where
  facts a ha := h.facts a (ha.imp (hw.alone a) (hw.tag a))
  still a ha := h.still a (hw.still a ha)
  way a ha := h.way a (hw.way a ha)

/-! ## Who uses what -/

/-- An address, and whether there are only bits. -/
abbrev Address := Base × List Nat × Bool

/-- A way that leads to an address. -/
def Points (c : Ctx) (m : Mem) (w : Way) (a : Address) : Prop := c.isRoot w.root ∧ m.follow true (home w.root) w.path = .ok ⟨a.1, a.2.1⟩

theorem same_loc (h : Counts c m extra) {w w' : Way} {l : Loc} (hw : c.isRoot w.root) (hw' : c.isRoot w'.root)
    (h₁ : m.follow true (home w.root) w.path = .ok l) (h₂ : m.follow false (home w'.root) w'.path = .ok l) : w = w' := by
  obtain ⟨hr, way, e₁, e₂⟩ := same_way h hw hw' h₁ h₂ rfl
  cases w; cases w'; simp_all

theorem Points.unique (h : Counts c m extra) {w w' : Way} {a : Address} (h₁ : Points c m w a) (h₂ : Points c m w' a) : w = w' :=
  same_loc h h₁.1 h₂.1 h₁.2 (follow_weaken h₂.2)

/-- A variable has the address of something. -/
def Has (c : Ctx) (m : Mem) (x : Nat) (w : Way) : Prop := ∃ v a, m.loc (c.slot x) = some v ∧ a ∈ v.addrs ∧ Points c m w a

/-- The place that the parts of a variable are at: its own one, or where a pointer leads. -/
inductive Starts (c : Ctx) (m : Mem) (x : Nat) : Way → Prop where
  | own : (c.var x).kind = .owned → Starts c m x ⟨c.slot x, []⟩
  | pointer {w} : c.isPointer x = true → Has c m x w → Starts c m x w

/-- What a variable comes from: something in the place of another one, or in what another function changes. -/
def From (s : State) (isChange : Bool) (x : Nat) (w : Way) (y : Nat) (hasParts : Bool) (b : Way) : Prop :=
  Sep w b ∨ b.le w ∧ ∃ z k p, Star s x z ∧ (z, ⟨k, ⟨some y, p⟩⟩) ∈ s.loans ∧ (isChange = true → k ≠ .like) ∧
    (hasParts = true → ∃ q, Fits anyIndex p q ∧ (b.more q).le w ∧ (k = .like → z = x → w = b.more q))

/-- What borrowed variables see, and functions that others have. -/
def sourcesOf (c : Context) (x : Nat) (v : V) : List V := (if (c.var x).kind ≠ .owned ∧ c.isPointer x = false then [v] else []) ++ v.views

/-- The way that a place stands for now. -/
structure Spot (c : Ctx) (m : Mem) (q : Place) (x : Nat) (b : Way) (p : List Step) : Prop where
  root : q.root = some x
  starts : Starts c m x b
  fits : Fits (c.now m) q.path p

/-- Whether nothing on the way to a place has another case than the place says. -/
def Real (c : Ctx) (m : Mem) (q : Place) (before : List Step) : Prop :=
  q.root.isSome = true ∧ ∀ x o, q.root = some x → m.start c x = .ok o → ¬ Wrong c m o x before

/-- Something is known about this place, or about a value in it. -/
def IsFact (c : Ctx) (m : Mem) (s : State) (q : Place) (before : List Step) : Prop :=
  q ∈ s.alone ∧ before = q.path ∨ q ∈ s.cases.map (·.1) ∧ before <+: q.path ∧ Real c m q before

theorem IsFact.mem {q : Place} {before : List Step} (h : IsFact c m s q before) : q ∈ s.alone ∨ q ∈ s.cases.map (·.1) := h.imp And.left And.left

theorem IsFact.prefix {q : Place} {before : List Step} (h : IsFact c m s q before) : before <+: q.path := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h, _⟩
  · exact List.prefix_refl _
  · exact h

/-- What has no other owners, as far as this function knows. -/
def IsAlone (c : Ctx) (m : Mem) (s : State) (w : Way) : Prop := ∃ q ∈ s.alone, ∃ x b p, Spot c m q x b p ∧ w = b.more p

/-- Where a value is whose case is known, or that has such a value in it. -/
def IsTag (c : Ctx) (m : Mem) (s : State) (w : Way) : Prop :=
  ∃ f ∈ s.cases, ∃ before, before <+: f.1.path ∧ Real c m f.1 before ∧ ∃ x b p, Spot c m ⟨f.1.root, before⟩ x b p ∧ w = b.more p

/-- Where a value comes from that has another owner. That stays as it is for as long as the variable is used. -/
structure Source (c : Ctx) (m : Mem) (s : State) (x : Nat) (v : V) (w : Way) : Prop where
  root : c.isRoot w.root
  usable : c.off ≤ w.root → Usable s (w.root - c.off)
  holds : Holds m (home w.root) w.path v
  own : ∀ y, Usable s y → (c.var y).kind = .owned → From s false x w y true ⟨c.slot y, []⟩
  others : ∀ y b, Usable s y → y ≠ x → Has c m y b → From s false x w y (c.isPointer y) b
  self : ∀ b, Has c m x b → Sep w b
  /-- Another owner of it is not in the way of who knows that there are none. -/
  alone : ∀ a, c.outer.alone a ∨ IsAlone c m s a → ¬ w.le a
  outer : ∀ a, c.outer.way a → a.le w ∨ Sep w a

/-- What is known about a place is not in the way of others who can change something. -/
def Apt (c : Ctx) (m : Mem) (s : State) (x : Nat) (b w : Way) : Prop :=
  ∀ y b', Usable s y → y ≠ x → Has c m y b' → b'.le w → c.isPointer x = true ∧ From s true x b y (c.isPointer y) b'

/-- Everything that this function and its callers rely on. -/
def Ctx.interest (c : Ctx) (m : Mem) (s : State) : Interest where
  isVar i := i < c.off ∧ c.outer.isVar i ∨ c.off ≤ i ∧ i < c.top ∧ ((i - c.off) ∈ s.live ∨ c.isOwner (i - c.off) = false)
  below := c.top
  root i := decide (c.isRoot i)
  alone w := c.outer.alone w ∨ IsAlone c m s w
  tag w := c.outer.tag w ∨ IsTag c m s w
  still w := c.outer.still w ∨ (∃ x v u, Usable s x ∧ m.loc (c.slot x) = some v ∧ u ∈ sourcesOf c x v ∧ Source c m s x u w) ∨
    -- Functions, and the numbers of elements.
    ∃ x v, Usable s x ∧ (c.var x).kind = .owned ∧ m.loc (c.slot x) = some v ∧ w = ⟨c.slot x, []⟩ ∧
      (v.isData = false ∨ ∃ q before, IsFact c m s q before ∧ .element (.var x) ∈ before)
  way w := c.outer.way w ∨ ∃ x, Usable s x ∧ Has c m x w
  bits i := c.outer.bits i ∧ i < c.off ∨ c.off ≤ i ∧ (c.var (i - c.off)).kind = .owned ∧ c.counted (c.var (i - c.off)).ty = false

/-- The same without variables that have no value. -/
def Ctx.core (c : Ctx) (m : Mem) (s : State) : Interest := { c.interest m s with below := c.off, isVar := fun i => i < c.off ∧ c.outer.isVar i ∨ c.off ≤ i ∧ (i - c.off) ∈ s.live }

/-- An address that somebody can use. -/
structure Open (c : Ctx) (m : Mem) (s : State) (a : Address) (w : Way) : Prop where
  points : Points c m w a
  usable : c.off ≤ w.root → Usable s (w.root - c.off)
  content : ∃ v, m.at? ⟨a.1, a.2.1⟩ = .ok v ∧ v.isData = true ∧ NoTag v
  /-- It never leads into a function that changes something. -/
  data : ∀ v, m.loc w.root = some v → v.isData = true
  var : w.root < c.off → c.outer.isVar w.root
  bits : (c.outer.bits w.root ∧ w.root < c.off ∨ c.off ≤ w.root ∧ c.counted (c.var (w.root - c.off)).ty = false) → a.2.2 = true
  free : c.outer.Free w

/-- What the interest of the callers is about. -/
structure Interest.Rooted (I : Interest) (off : Nat) : Prop where
  isVar : ∀ i, I.isVar i → i < off
  below : I.below ≤ off
  alone : ∀ w, I.alone w → w.root < off ∧ I.root w.root = true
  tag : ∀ w, I.tag w → w.root < off ∧ I.root w.root = true
  still : ∀ w, I.still w → w.root < off ∧ I.root w.root = true
  way : ∀ w, I.way w → w.root < off ∧ I.root w.root = true

structure Inv₀ (c : Ctx) (extra : Nat → Nat) (m : Mem) (s : State) : Prop where
  counts : Counts c m extra
  tidy : Tidy s
  bound : ∀ id, id ∈ s.live → id < c.width
  some_ : ∀ id, id ∈ s.live → ∃ v, m.loc (c.slot id) = some v
  bits : ∀ id v, id ∈ s.live → c.isPointer id = false → c.counted (c.var id).ty = false → m.loc (c.slot id) = some v → v.isBits = true
  pointer : ∀ id, Usable s id → c.isPointer id = true → ∃ b k f, m.loc (c.slot id) = some (.addr b k f)
  /-- The checker knows which functions change something, and which can have something of others in them. -/
  data : ∀ id v, Usable s id → c.isPointer id = false → m.loc (c.slot id) = some v → (v.isData = true ∨ (c.var id).isLent = true ∧ v.addrs = []) ∨ ∃ p, (id, ⟨.changes, p⟩) ∈ s.loans
  around : Respects c.outer c.mem m
  rooted : c.outer.Rooted c.off
  opens : ∀ id v a, Usable s id → m.loc (c.slot id) = some v → a ∈ v.addrs → ∃ w, Open c m s a w
  /-- Two variables only have addresses with something in common if one comes from the other. -/
  own : ∀ x w y, Usable s x → Usable s y → Has c m x w → (c.var y).kind = .owned → From s true x w y true ⟨c.slot y, []⟩
  pairs : ∀ x w y b, Usable s x → Usable s y → x ≠ y → Has c m x w → Has c m y b →
    From s true x w y (c.isPointer y) b ∨ From s true y b x (c.isPointer x) w ∧ w.le b
  self : ∀ x v, Usable s x → m.loc (c.slot x) = some v → v.addrs.Pairwise fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w'
  sources : ∀ x v u, Usable s x → m.loc (c.slot x) = some v → u ∈ sourcesOf c x v → u.refs = [] ∨ ∃ w, Source c m s x u w
  alone : ∀ q ∈ s.alone, ∃ x b p, Spot c m q x b p ∧ Sole m (b.more p)
  cases : ∀ f ∈ s.cases, ∀ x l, f.1.root = some x → m.start c x = .ok l → CaseOk c m l x f.1.path f.2
  apt : ∀ q before, IsFact c m s q before → ∀ x b p, Spot c m ⟨q.root, before⟩ x b p → Apt c m s x b (b.more p)
  /-- Nobody has the address of a number that says which element something is known about. -/
  numbers : ∀ q before, IsFact c m s q before → ∀ j, .element (.var j) ∈ before → ∀ x w, Usable s x → Has c m x w → w.root ≠ c.slot j
  /-- Nobody can put anything that is counted into a variable of a caller with only bits. -/
  outerBits : ∀ i v, c.outer.isVar i → c.outer.bits i → m.loc i = some v → v.isBits = true
  /-- Where a pointer leads that can be the result. -/
  given : ∀ x w, Usable s x → c.isPointer x = true → Has c m x w → (∃ a, c.lent a ∧ a.le w) ∨ c.off ≤ w.root

structure Inv (c : Ctx) (extra : Nat → Nat) (m : Mem) (s : State) : Prop extends Inv₀ c extra m s where
  /-- An owner without a value has really given it up. -/
  dead : ∀ id, id < c.width → c.isOwner id = true → id ∉ s.live → m.loc (c.slot id) = none
  allBits : ∀ id v, id < c.width → c.isPointer id = false → c.counted (c.var id).ty = false → m.loc (c.slot id) = some v → v.isBits = true

/-! ## To know less -/

theorem From.weaken {f g : Bool} {x y : Nat} {w b : Way} (h : From s f x w y g b) (hw : Weaker₀ s s') (hl : Linked s') (hx : Usable s' x) :
    From s' f x w y g b := by
  rcases h with h | ⟨hle, z, k, p, h₁, h₂, h₃, h₄⟩
  · exact .inl h
  · obtain ⟨h₅, h₆⟩ := h₁.weaken hw hl hx
    exact .inr ⟨hle, z, k, p, h₅, hw.loans _ _ h₆ h₂, h₃, h₄⟩

/-- What somebody comes from can still be used. -/
theorem root_usable {f : Bool} {x r : Nat} {w : Way} (h : From s f x w r true ⟨c.slot r, []⟩) (hr : c.slot r = w.root) (hw : Weaker₀ s s') (hl : Linked s')
    (hx : Usable s' x) : Usable s' r := by
  rcases h with h | ⟨_, z, k, p, h₁, h₂, _⟩
  · exact absurd ⟨hr, List.nil_prefix⟩ h.2
  · obtain ⟨_, h₃⟩ := h₁.weaken hw hl hx
    exact hl _ _ _ h₃ (hw.loans _ _ h₃ h₂) rfl

theorem slot_sub {i : Nat} (h : c.off ≤ i) : c.slot (i - c.off) = i := by simp only [Site.slot]; omega

theorem root_kind {i : Nat} (h : c.isRoot i) (ho : c.off ≤ i) : (c.var (i - c.off)).kind = .owned := by
  rcases h with h | h
  · exact h.2.2
  · omega

theorem Source.weaken {x : Nat} {v : V} {w : Way} (h : Source c m s x v w) (hw : Weaker₀ s s') (hl : Linked s') (hx : Usable s' x) : Source c m s' x v w where
  root := h.root
  usable hr := root_usable (h.own _ (h.usable hr) (root_kind h.root hr)) (slot_sub hr) hw hl hx
  holds := h.holds
  own y hy hk := (h.own y (hw.usable y hy) hk).weaken hw hl hx
  others y b hy hn hb := (h.others y b (hw.usable y hy) hn hb).weaken hw hl hx
  self := h.self
  alone a ha := h.alone a (ha.imp (fun h => h) fun ⟨q, hq, h⟩ => ⟨q, hw.alone q hq, h⟩)
  outer := h.outer

theorem Apt.weaken {x : Nat} {b w : Way} (h : Apt c m s x b w) (hw : Weaker₀ s s') (hl : Linked s') (hx : Usable s' x) : Apt c m s' x b w :=
  fun y b' hy hn hb hle => (h y b' (hw.usable y hy) hn hb hle).imp (fun h => h) fun h => h.weaken hw hl hx

theorem Tidy.fact {q : Place} {x : Nat} (h : Tidy s) (hq : q ∈ s.alone ∨ q ∈ s.cases.map (·.1)) (hx : q.root = some x) : Usable s x :=
  h.valid q hq x (mentions_root hx)

theorem _root_.Mir.Weaker₀.fact {q : Place} (hw : Weaker₀ s s') (hq : q ∈ s'.alone ∨ q ∈ s'.cases.map (·.1)) : q ∈ s.alone ∨ q ∈ s.cases.map (·.1) := by
  rcases hq with hq | hq
  · exact .inl (hw.alone q hq)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq; exact .inr (List.mem_map.mpr ⟨f, hw.cases f hf, rfl⟩)

theorem _root_.Mir.Weaker₀.isFact {q : Place} {before : List Step} (hw : Weaker₀ s s') (hq : IsFact c m s' q before) : IsFact c m s q before :=
  hq.imp (fun h => ⟨hw.alone q h.1, h.2⟩) fun h => ⟨by obtain ⟨f, hf, e⟩ := List.mem_map.mp h.1; exact List.mem_map.mpr ⟨f, hw.cases f hf, e⟩, h.2⟩

/-- To know less is always fine. -/
theorem Inv₀.weaken (h : Inv₀ c extra m s) (hw : Weaker₀ s s') (ht : Tidy s') : Inv₀ c extra m s' where
  counts := h.counts
  tidy := ht
  bound id hl := h.bound id (hw.live id hl)
  some_ id hl := h.some_ id (hw.live id hl)
  bits id v hl := h.bits id v (hw.live id hl)
  pointer id hu := h.pointer id (hw.usable id hu)
  data id v hu hk hv := (h.data id v (hw.usable id hu) hk hv).imp (fun h => h) fun ⟨p, hp⟩ => ⟨p, hw.loans _ _ hu hp⟩
  around := h.around
  rooted := h.rooted
  opens id v a hu hv ha := by
    obtain ⟨w, ho⟩ := h.opens id v a (hw.usable id hu) hv ha
    exact ⟨w, ho.points, fun hr => root_usable (h.own id w _ (hw.usable id hu) (ho.usable hr) ⟨v, a, hv, ha, ho.points⟩ (root_kind ho.points.1 hr)) (slot_sub hr) hw ht.linked hu,
      ho.content, ho.data, ho.var, ho.bits, ho.free⟩
  own x w y hx hy hh hk := (h.own x w y (hw.usable x hx) (hw.usable y hy) hh hk).weaken hw ht.linked hx
  pairs x w y b hx hy hn hh hb := (h.pairs x w y b (hw.usable x hx) (hw.usable y hy) hn hh hb).imp
    (fun h => h.weaken hw ht.linked hx) (fun h => ⟨h.1.weaken hw ht.linked hy, h.2⟩)
  self x v hx := h.self x v (hw.usable x hx)
  sources x v u hx hv hu := (h.sources x v u (hw.usable x hx) hv hu).imp (fun h => h) fun ⟨w, h⟩ => ⟨w, h.weaken hw ht.linked hx⟩
  alone q hq := by
    obtain ⟨x, b, p, hk, hs⟩ := h.alone q (hw.alone q hq)
    exact ⟨x, b, p, hk, hs⟩
  cases f hf := h.cases f (hw.cases f hf)
  apt q before hq x b p hs := (h.apt q before (hw.isFact hq) x b p hs).weaken hw ht.linked (ht.fact hq.mem hs.root)
  numbers q before hq j hj x w hx hh := h.numbers q before (hw.isFact hq) j hj x w (hw.usable x hx) hh
  outerBits := h.outerBits
  given x w hx := h.given x w (hw.usable x hx)

theorem Inv.weaken (h : Inv c extra m s) (hw : Weaker c s s') (ht : Tidy s') : Inv c extra m s' :=
  ⟨h.toInv₀.weaken hw.toWeaker₀ ht, fun id hb ho hl => h.dead id hb ho fun hs => hl (hw.owners id ho hs), h.allBits⟩

theorem Inv.less (h : Inv c extra m s) (hl : Less c s s') : Inv c extra m s' := h.weaken hl.toWeaker (hl.tidy h.tidy)

/-! ## Others change something -/

theorem slot_inj {c : Site} {i j : Nat} (h : c.slot i = c.slot j) : i = j := by simp only [Site.slot] at h; omega

theorem slot_lt {id : Nat} (h : id < c.width) : c.slot id < c.top := by simp only [Site.slot, Site.top]; omega

theorem Ctx.isRoot_slot_iff {c : Ctx} {id : Nat} (h : id < c.width) : c.isRoot (c.slot id) ↔ (c.var id).kind = .owned :=
  ⟨Ctx.isRoot_slot, Ctx.isRoot_own h⟩

/-- Variables that own nothing have the same value. -/
theorem Respects.same (h : Respects (c.core m s) m m') {x : Nat} (hx : x ∈ s.live) (hk : (c.var x).kind ≠ .owned) : m'.loc (c.slot x) = m.loc (c.slot x) := by
  refine h.loc _ (.inr ⟨by simp [Site.slot], by simpa [Site.slot] using hx⟩) ?_
  simp only [Ctx.core, Ctx.interest, decide_eq_false_iff_not]
  exact fun hr => hk (Ctx.isRoot_slot hr)

theorem holds_start {i : Nat} {v : V} : Holds m (home i) [] v ↔ m.loc i = some v := by
  constructor
  · rintro ⟨_, ⟨⟩, h⟩
    obtain ⟨w, hw, hg⟩ := at_ok h
    simp only [Mem.content, V.get, Option.some.injEq] at hw hg
    rw [hw, hg]
  · intro h; exact Holds.start h

/-- Whatever a variable has besides data is still there. -/
theorem Respects.value (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {x : Nat} (hx : Usable s x) {v : V} (hv : m'.loc (c.slot x) = some v)
    (hd : v.isData = false) : m.loc (c.slot x) = some v := by
  by_cases hk : (c.var x).kind = .owned
  · obtain ⟨u, hu⟩ := hi.some_ x hx.1
    cases hud : u.isData with
    | true =>
      obtain ⟨v', h₁, h₂⟩ := h.data _ u (.inr ⟨by simp [Site.slot], by simpa [Site.slot] using hx.1⟩)
        (by simpa [Ctx.core, Ctx.interest] using Ctx.isRoot_own (hi.bound x hx.1) hk) hu hud
      rw [hv] at h₁; cases h₁; rw [hd] at h₂; cases h₂
    | false =>
      have := h.still ⟨c.slot x, []⟩ [] u (.inr (.inr ⟨x, u, hx, hk, hu, rfl, .inl hud⟩)) (holds_start.mpr hu)
      have := holds_start.mp this
      rw [hv] at this; cases this; exact hu
  · rw [← h.same hx.1 hk]; exact hv

theorem not_data {v : V} {a : Address} (h : a ∈ v.addrs) : v.isData = false := by
  cases hd : v.isData with
  | false => rfl
  | true => rw [data_addrs hd] at h; cases h

/-- An address still leads to the same place, and the other way around. -/
theorem Respects.points (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra')
    {x : Nat} (hx : Usable s x) {v : V} (hv : m.loc (c.slot x) = some v) {a : Address} (ha : a ∈ v.addrs) {w : Way} : Points c m' w a ↔ Points c m w a := by
  obtain ⟨w', ho⟩ := hi.opens x v a hx hv ha
  obtain ⟨u, hu, hd, ht⟩ := ho.content
  have forward : Points c m' w' a := ⟨ho.points.1, (h.way w' _ u (.inr ⟨x, hx, v, a, hv, ha, ho.points⟩) ho.points.2 hu hd ht).1⟩
  constructor
  · intro hp; cases forward.unique hcounts hp; exact ho.points
  · intro hp; cases ho.points.unique hi.counts hp; exact forward

theorem Respects.has (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra')
    {x : Nat} (hx : Usable s x) {w : Way} : Has c m' x w ↔ Has c m x w := by
  constructor
  · rintro ⟨v, a, hv, ha, hp⟩
    have hv' := h.value hi hx hv (not_data ha)
    exact ⟨v, a, hv', ha, (h.points hi hcounts hx hv' ha).mp hp⟩
  · rintro ⟨v, a, hv, ha, hp⟩
    refine ⟨v, a, ?_, ha, (h.points hi hcounts hx hv ha).mpr hp⟩
    by_cases hk : (c.var x).kind = .owned
    · exact holds_start.mp (h.still ⟨c.slot x, []⟩ [] v (.inr (.inr ⟨x, v, hx, hk, hv, rfl, .inl (not_data ha)⟩)) (holds_start.mpr hv))
    · rw [h.same hx.1 hk]; exact hv

theorem Respects.starts (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra')
    {x : Nat} (hx : Usable s x) {w : Way} : Starts c m' x w ↔ Starts c m x w := by
  constructor <;> intro hs <;> cases hs with
  | own hk => exact .own hk
  | pointer hp hh => first | exact .pointer hp ((h.has hi hcounts hx).mp hh) | exact .pointer hp ((h.has hi hcounts hx).mpr hh)

theorem indexed_iff {place : Place} {j : Nat} : place.isIndexedBy j = true ↔ .element (.var j) ∈ place.path := by simp [Place.isIndexedBy]

/-- The numbers of elements are the same. -/
theorem Respects.number (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {q : Place} {before : List Step} (hq : IsFact c m s q before) {j : Nat}
    (hj : .element (.var j) ∈ before) : m'.loc (c.slot j) = m.loc (c.slot j) := by
  have hu : Usable s j := hi.tidy.valid q hq.mem j (by simp [Place.mentions, Place.isIndexedBy, hq.prefix.subset hj])
  by_cases hk : (c.var j).kind = .owned
  · obtain ⟨v, hv⟩ := hi.some_ j hu.1
    rw [hv]
    exact holds_start.mp (h.still ⟨c.slot j, []⟩ [] v (.inr (.inr ⟨j, v, hu, hk, hv, rfl, .inr ⟨q, before, hq, hj⟩⟩)) (holds_start.mpr hv))
  · exact h.same hu.1 hk

theorem now_iff {q : List Step} {p : List Step} (h : ∀ j, .element (.var j) ∈ q → m'.loc (c.slot j) = m.loc (c.slot j)) : Fits (c.now m') q p ↔ Fits (c.now m) q p := by
  have same : ∀ i n, .element i ∈ q → (c.now m' i n ↔ c.now m i n) := by
    intro i n hi
    unfold Site.now
    cases i with
    | const => rfl
    | var j => simp only [Mem.index, h j hi]
  exact ⟨fun hf => hf.mono fun i n hi => (same i n hi).mp, fun hf => hf.mono fun i n hi => (same i n hi).mpr⟩

theorem Respects.spot (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra')
    {q : Place} {before : List Step} (hq : IsFact c m s q before) {x : Nat} {b : Way} {p : List Step} :
    Spot c m' ⟨q.root, before⟩ x b p ↔ Spot c m ⟨q.root, before⟩ x b p := by
  have numbers : ∀ j, .element (.var j) ∈ before → m'.loc (c.slot j) = m.loc (c.slot j) := fun j hj => h.number hi hq hj
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, (h.starts hi hcounts (hi.tidy.fact hq.mem h₁)).mp h₂, (now_iff numbers).mp h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, (h.starts hi hcounts (hi.tidy.fact hq.mem h₁)).mpr h₂, (now_iff numbers).mpr h₃⟩

theorem Respects.apt (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra')
    {x : Nat} {b w : Way} (ha : Apt c m s x b w) : Apt c m' s x b w :=
  fun y b' hy hn hb hle => ha y b' hy hn ((h.has hi hcounts hy).mp hb) hle

/-- What is in a value without pointers only depends on the value. -/
theorem bits_same {i : Nat} {p : List Step} {v w : V} (hv : m.loc i = some v) (hv' : m'.loc i = some v) (h0 : ∀ a, occ a v = 0) (h : Holds m (home i) p w) :
    Holds m' (home i) p w := by
  obtain ⟨l, hf, hl⟩ := h
  have same : ∀ k, m'.at? ⟨.var i, k⟩ = m.at? ⟨.var i, k⟩ := by intro k; simp [Mem.at?, Mem.content, hv, hv']
  have key : ∀ (p : List Step) (k : List Nat), m.follow false ⟨.var i, k⟩ p = .ok l → m'.follow false ⟨.var i, k⟩ p = .ok l ∧ l.base = .var i := by
    intro p
    induction p with
    | nil => intro k h; refine ⟨h, ?_⟩; simp [Mem.follow, pure, Except.pure] at h; subst h; rfl
    | cons s p ih =>
      intro k h
      cases s with
      | field n => exact ih _ h
      | inside =>
        obtain ⟨a, ha, _⟩ := follow_inside h
        obtain ⟨x, hx, hg⟩ := at_ok ha
        simp only [Mem.content, hv, Option.some.injEq] at hx; subst hx
        have := occ_get hg a
        simp [occ, h0 a] at this
      | value | part | element => cases h
  obtain ⟨h₁, h₂⟩ := key p [] hf
  obtain ⟨base, k⟩ := l
  dsimp only at h₂; subst h₂
  exact ⟨_, h₁, by rw [same]; exact hl⟩

/-- A variable has the same value as a place. So whatever is further on is also there. -/
theorem Holds.untrans {o : Loc} {j : Nat} {p q : List Step} {v w : V} (h₁ : Holds m o p v) (h₂ : m.loc j = some v) (h₃ : Holds m o (p ++ q) w) : Holds m (home j) q w := by
  obtain ⟨l, hf, hv⟩ := h₁
  obtain ⟨l', hf', hw⟩ := h₃
  rw [follow_append, hf] at hf'
  obtain ⟨x, hx, hg⟩ := at_ok hv
  have same : ∀ (k : List Nat) (u : V), m.at? ⟨l.base, l.path ++ k⟩ = .ok u → m.at? ⟨.var j, k⟩ = .ok u := by
    intro k u hu
    obtain ⟨y, hy, hgy⟩ := at_ok hu
    dsimp only at hy hgy
    rw [hx] at hy; cases hy
    exact at_of (w := v) (by simp [Mem.content, h₂]) (by simpa [get_append, hg] using hgy)
  have key : ∀ (q : List Step) (k : List Nat), m.follow false ⟨l.base, l.path ++ k⟩ q = .ok l' → ∃ l'', m.follow false ⟨.var j, k⟩ q = .ok l'' ∧ m.at? l'' = .ok w := by
    intro q
    induction q with
    | nil => intro k h; simp [Mem.follow, pure, Except.pure] at h; subst h; exact ⟨_, rfl, same k w hw⟩
    | cons s q ih =>
      intro k h
      cases s with
      | field n => simp only [Mem.follow] at h ⊢; exact ih (k ++ [n]) (by simpa using h)
      | inside =>
        obtain ⟨a, ha, h⟩ := follow_inside h
        exact ⟨l', by simp only [Mem.follow, bind, Except.bind]; rw [same k _ ha]; simpa using h, hw⟩
      | value | part | element => cases h
  exact key q [] (by simpa using hf')

/-- From the start of a variable, the same places can be reached as from the variable that owns them. -/
theorem holds_from {o : Loc} {w : Way} (hf : m.follow false (home w.root) w.path = .ok o) {p : List Step} {v : V} :
    Holds m o p v ↔ Holds m (home w.root) (w.path ++ p) v := by
  have : ∀ l, m.follow false (home w.root) (w.path ++ p) = .ok l ↔ m.follow false o p = .ok l := by intro l; rw [follow_append, hf]; rfl
  constructor
  · rintro ⟨l, h₁, h₂⟩; exact ⟨l, (this l).mpr h₁, h₂⟩
  · rintro ⟨l, h₁, h₂⟩; exact ⟨l, (this l).mp h₁, h₂⟩

/-- Where a variable starts is where its way leads. -/
theorem start_way (hi : Inv₀ c extra m s) {x : Nat} (hx : Usable s x) (hk : (c.var x).kind = .owned ∨ c.isPointer x = true) :
    ∃ b l, Starts c m x b ∧ m.start c x = .ok l ∧ c.isRoot b.root ∧ m.follow true (home b.root) b.path = .ok l := by
  cases hp : c.isPointer x with
  | true =>
    obtain ⟨base, k, f, hv⟩ := hi.pointer x hx hp
    obtain ⟨w, ho⟩ := hi.opens x _ (base, k, f) hx hv (by simp [V.addrs])
    exact ⟨w, ⟨base, k⟩, .pointer hp ⟨_, _, hv, by simp [V.addrs], ho.points⟩, by simp [Mem.start, hp, hv, pure, Except.pure], ho.points.1, ho.points.2⟩
  | false =>
    have hk : (c.var x).kind = .owned := by rcases hk with h | h
                                            · exact h
                                            · rw [hp] at h; cases h
    exact ⟨⟨c.slot x, []⟩, home (c.slot x), .own hk, by simp [Mem.start, hp, pure, Except.pure], Ctx.isRoot_own (hi.bound x hx.1) hk, rfl⟩

theorem Starts.unique (hi : Inv₀ c extra m s) {x : Nat} (hx : Usable s x) {a b : Way} (ha : Starts c m x a) (hb : Starts c m x b) : a = b := by
  have not_both : (c.var x).kind = .owned → c.isPointer x = true → False := by intro h h'; simp [Context.isPointer, h] at h'
  cases ha with
  | own hk => cases hb with
    | own => rfl
    | pointer hp => exact (not_both hk hp).elim
  | pointer hp h₁ => cases hb with
    | own hk => exact (not_both hk hp).elim
    | pointer _ h₂ =>
      obtain ⟨base, k, f, hv⟩ := hi.pointer x hx hp
      obtain ⟨v, a', h₃, h₄, h₅⟩ := h₁
      obtain ⟨v', a'', h₆, h₇, h₈⟩ := h₂
      rw [hv] at h₃ h₆; cases h₃; cases h₆
      simp only [V.addrs, List.mem_singleton] at h₄ h₇; subst h₄; subst h₇
      exact h₅.unique hi.counts h₈

/-- What a borrowed variable leads to is still there. -/
theorem Respects.view (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {x : Nat} (hx : Usable s x) (hk : (c.var x).kind ≠ .owned) (hp : c.isPointer x = false)
    {p : List Step} {w : V} (hh : Holds m (home (c.slot x)) p w) : Holds m' (home (c.slot x)) p w := by
  obtain ⟨v, hv⟩ := hi.some_ x hx.1
  have hv' : m'.loc (c.slot x) = some v := by rw [h.same hx.1 hk]; exact hv
  have hs : v ∈ sourcesOf c x v := by simp [sourcesOf, hk, hp]
  rcases hi.sources x v v hx hv hs with h0 | ⟨b, hb⟩
  · exact bits_same hv hv' (fun a => by rw [← occ_refs, h0]; simp) hh
  · have hstill := h.still b p w (.inr (.inl ⟨x, v, v, hx, hv, hs, hb⟩)) (hb.holds.trans hv hh)
    have := h.still b [] v (.inr (.inl ⟨x, v, v, hx, hv, hs, hb⟩)) (by simpa using hb.holds)
    exact Holds.untrans (by simpa using this) hv' hstill

theorem kinds (c : Context) (x : Nat) : ((c.var x).kind = .owned ∨ c.isPointer x = true) ∨ ((c.var x).kind ≠ .owned ∧ c.isPointer x = false) := by
  by_cases h : (c.var x).kind = .owned
  · exact .inl (.inl h)
  · cases hp : c.isPointer x with
    | true => exact .inl (.inr rfl)
    | false => exact .inr ⟨h, rfl⟩

theorem Respects.source (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra')
    {x : Nat} (hx : Usable s x) {v u : V} (hv : m.loc (c.slot x) = some v) (hu : u ∈ sourcesOf c x v) {w : Way} (hs : Source c m s x u w) :
    Source c m' s x u w where
  root := hs.root
  usable := hs.usable
  holds := by simpa using h.still w [] u (.inr (.inl ⟨x, v, u, hx, hv, hu, hs⟩)) (by simpa using hs.holds)
  own := hs.own
  others y b hy hn hb := hs.others y b hy hn ((h.has hi hcounts hy).mp hb)
  self b hb := hs.self b ((h.has hi hcounts hx).mp hb)
  alone a ha := hs.alone a (ha.imp (fun h => h) fun ⟨q, hq, x, b, p, h₁, h₂⟩ =>
    ⟨q, hq, x, b, p, (h.spot hi hcounts (.inl ⟨hq, rfl⟩)).mp h₁, h₂⟩)
  outer := hs.outer

theorem Respects.start (h : Respects (c.core m s) m m') (_ : Inv₀ c extra m s) {x : Nat} (hx : Usable s x) {o : Loc} : m'.start c x = .ok o ↔ m.start c x = .ok o := by
  cases hp : c.isPointer x with
  | true =>
    have hk : (c.var x).kind ≠ .owned := by intro h; simp [Context.isPointer, h] at hp
    simp [Mem.start, hp, h.same hx.1 hk]
  | false => simp [Mem.start, hp]

/-- The case of a value is still the same, as far as somebody relies on it. -/
theorem Respects.tagIs (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra') {q : Place} (hq : q ∈ s.cases.map (·.1))
    {before : List Step} (hb : before <+: q.path) (hreal : Real c m q before) {x : Nat} (hr : q.root = some x) {l : Loc} (hl : m.start c x = .ok l) {t : Int}
    (ht : TagIs c m l before t) : TagIs c m' l before t := by
  obtain ⟨p, hfit, hh⟩ := ht
  have hfact : IsFact c m s q before := .inr ⟨hq, hb, hreal⟩
  have hx := hi.tidy.fact hfact.mem hr
  refine ⟨p, (now_iff fun j hj => h.number hi hfact hj).mpr hfit, ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
  rcases kinds c x with hk | ⟨hk, hp⟩
  · obtain ⟨b, l', h₁, h₂, h₃, h₄⟩ := start_way hi hx hk
    rw [hl] at h₂; cases h₂
    have h₅ := (holds_from (follow_weaken h₄)).mp hh
    have h₆ := h.tag (b.more p) t (.inr ⟨f, hf, before, hb, hreal, x, b, p, ⟨hr, h₁, hfit⟩, rfl⟩) (by simpa using h₅)
    have h₇ : m'.follow false (home b.root) b.path = .ok l := by
      cases h₁ with
      | own hk =>
        have : c.isPointer x = false := by simp [Context.isPointer, hk]
        simp only [Mem.start, this, Bool.false_eq_true, if_false, pure, Except.pure, Except.ok.injEq] at hl
        rw [← hl]; rfl
      | pointer hp hh' =>
        obtain ⟨v, a, hv, ha, hpt⟩ := hh'
        have h₈ := ((h.points hi hcounts hx hv ha).mpr hpt).2
        have h₉ := hpt.2; rw [h₄] at h₉; cases h₉
        exact follow_weaken h₈
    exact (holds_from h₇).mpr (by simpa using h₆)
  · have : l = home (c.slot x) := by simpa [Mem.start, hp, pure, Except.pure] using hl.symm
    subst this
    exact h.view hi hx hk hp hh

/-- The first place on the way that has another case. -/
theorem Wrong.first {o : Loc} {x : Nat} {path : List Step} (h : Wrong c m o x path) : ∃ p k n r ty t k', path = p ++ .value k n :: r ∧ typeAt c (c.var x).ty p = some ty ∧
    TagIs c m o p t ∧ caseOf c ty t = some k' ∧ k' ≠ k ∧ Seen c m o x p ∧ ¬ Wrong c m o x p := by
  induction hn : path.length using Nat.strongRecOn generalizing path with
  | ind len ih =>
    obtain ⟨p, k, n, r, ty, t, k', rfl, h₁, h₂, h₃, h₄, h₅⟩ := h
    by_cases hw : Wrong c m o x p
    · obtain ⟨p', k₁, n₁, r', ty', t', k₂, rfl, h'⟩ := ih p.length (by subst hn; simp) hw rfl
      exact ⟨p', k₁, n₁, r' ++ .value k n :: r, ty', t', k₂, by simp, h'⟩
    · exact ⟨p, k, n, r, ty, t, k', rfl, h₁, h₂, h₃, h₄, h₅, hw⟩

theorem Respects.wrong (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra') {q : Place} (hq : q ∈ s.cases.map (·.1))
    {before : List Step} (hb : before <+: q.path) {x : Nat} (hr : q.root = some x) {l : Loc} (hl : m.start c x = .ok l) (hw : Wrong c m l x before) : Wrong c m' l x before := by
  obtain ⟨p, k, n, r, ty, t, k', rfl, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hw.first
  have real : ∀ {p'}, p' <+: p → Real c m q p' := by
    rintro p' ⟨e, rfl⟩; refine ⟨by simp [hr], fun x' o hr' ho hw' => ?_⟩
    rw [hr] at hr'; cases hr'; rw [hl] at ho; cases ho
    exact h₆ (hw'.more e)
  have hpq : p <+: q.path := (List.prefix_append _ _).trans hb
  refine ⟨p, k, n, r, ty, t, k', rfl, h₁, h.tagIs hi hcounts hq hpq (real (List.prefix_refl _)) hr hl h₂, h₃, h₄, fun p' ty₂ r' e => ?_⟩
  obtain ⟨ty', t', k₂, e₁, e₂, e₃⟩ := h₅ p' ty₂ r' e
  have hp' : p' <+: p := ⟨_, e.symm⟩
  exact ⟨ty', t', k₂, e₁, h.tagIs hi hcounts hq (hp'.trans hpq) (real hp') hr hl e₂, e₃⟩

/-- The same for facts about cases only. -/
theorem Respects.real (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra') {q : Place} {before : List Step}
    (hq : q ∈ s.cases.map (·.1)) (hb : before <+: q.path) (hr : Real c m' q before) : Real c m q before := ⟨hr.1, fun x o hroot ho hw =>
  hr.2 x o hroot ((h.start hi (hi.tidy.fact (.inr hq) hroot)).mpr ho) (h.wrong hi hcounts hq hb hroot ho hw)⟩

theorem Respects.fact (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra') {q : Place} {before : List Step}
    (hq : IsFact c m' s q before) : IsFact c m s q before := by
  exact hq.imp (fun h => h) fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h.real hi hcounts h₁ h₂ h₃⟩

theorem Respects.caseOk (h : Respects (c.core m s) m m') (hi : Inv₀ c extra m s) {extra' : Nat → Nat} (hcounts : Counts c m' extra') {q : Place} (hq : q ∈ s.cases.map (·.1))
    {x : Nat} (hr : q.root = some x) {l : Loc} (hl : m.start c x = .ok l) {possible : List Nat} (hc : CaseOk c m l x q.path possible) : CaseOk c m' l x q.path possible := by
  by_cases hw : Wrong c m l x q.path
  · obtain ⟨p, k, n, r, ty, t, k', e, h₁, h₂, h₃, h₄, h₅⟩ := h.wrong hi hcounts hq (List.prefix_refl _) hr hl hw
    exact .elsewhere e h₁ h₂ h₃ h₄ h₅
  · have real : ∀ {p'}, p' <+: q.path → Real c m q p' := by
      rintro p' ⟨e, he⟩; refine ⟨by simp [hr], fun x' o hr' ho hw' => ?_⟩
      rw [hr] at hr'; cases hr'; rw [hl] at ho; cases ho
      exact hw (by rw [← he]; exact hw'.more e)
    cases hc with
    | elsewhere e h₁ h₂ h₃ h₄ h₅ => exact absurd ⟨_, _, _, _, _, _, _, e, h₁, h₂, h₃, h₄, h₅⟩ hw
    | here h₁ h₂ h₃ h₄ h₅ =>
      refine .here h₁ (h.tagIs hi hcounts hq (List.prefix_refl _) (real (List.prefix_refl _)) hr hl h₂) h₃ h₄ fun p' ty₂ r' e => ?_
      obtain ⟨ty', t', k₂, e₁, e₂, e₃⟩ := h₅ p' ty₂ r' e
      have hp' : p' <+: q.path := ⟨_, e.symm⟩
      exact ⟨ty', t', k₂, e₁, h.tagIs hi hcounts hq hp' (real hp') hr hl e₂, e₃⟩

/-- **Whatever respects what a function relies on leaves everything true that it knows.** -/
theorem Inv₀.keep (hi : Inv₀ c extra m s) (h : Respects (c.core m s) m m') {extra' : Nat → Nat} (hcounts : Counts c m' extra') : Inv₀ c extra' m' s where
  counts := hcounts
  tidy := hi.tidy
  bound := hi.bound
  some_ id hl := by
    have := h.some_ (c.slot id) (.inr ⟨by simp [Site.slot], by simpa [Site.slot] using hl⟩)
    obtain ⟨v, hv⟩ := hi.some_ id hl
    rw [hv] at this
    exact Option.isSome_iff_exists.mp this
  bits id v hl hp hcnt hv := by
    by_cases hk : (c.var id).kind = .owned
    · have hvar : (c.core m s).isVar (c.slot id) := .inr ⟨by simp [Site.slot], by simpa [Site.slot] using hl⟩
      obtain ⟨u, hu⟩ := hi.some_ id hl
      obtain ⟨v', h₁, h₂⟩ := h.bits _ u hvar (.inr ⟨by simp [Site.slot], by simpa [Site.slot] using hk, by simpa [Site.slot] using hcnt⟩) hu (hi.bits id u hl hp hcnt hu)
      rw [hv] at h₁; cases h₁; exact h₂
    · rw [h.same hl hk] at hv; exact hi.bits id v hl hp hcnt hv
  pointer id hu hp := by
    have hk : (c.var id).kind ≠ .owned := by intro h; simp [Context.isPointer, h] at hp
    rw [h.same hu.1 hk]; exact hi.pointer id hu hp
  data id v hu hp hv := by
    cases hd : v.isData with
    | true => exact .inl (.inl rfl)
    | false =>
      have := hi.data id v hu hp (h.value hi hu hv hd)
      rw [hd] at this; exact this
  around := hi.around.trans (h.within ⟨fun i hi' => .inl ⟨hi.rooted.isVar i hi', hi'⟩, hi.rooted.below, fun i hi' => by
    have := hi.rooted.isVar i hi'
    have hnot : ¬ c.off ≤ i := by omega
    by_cases hr : c.outer.root i = true
    · rw [hr]; simp [Ctx.core, Ctx.interest, Ctx.isRoot, this, hr]
    · rw [Bool.not_eq_true] at hr; rw [hr]; simp [Ctx.core, Ctx.interest, Ctx.isRoot, hnot, hr], fun w hw => .inl hw, fun w hw => .inl hw, fun w hw => .inl hw, fun w hw => .inl hw, fun i h₁ h₂ => .inl ⟨h₂, hi.rooted.isVar i h₁⟩⟩)
  rooted := hi.rooted
  opens x v a hx hv ha := by
    have hv' := h.value hi hx hv (not_data ha)
    obtain ⟨w, ho⟩ := hi.opens x v a hx hv' ha
    have hp := (h.points hi hcounts hx hv' ha).mpr ho.points
    obtain ⟨u, hu, hd, ht⟩ := ho.content
    have hway := h.way w _ u (.inr ⟨x, hx, v, a, hv', ha, ho.points⟩) ho.points.2 hu hd ht
    refine ⟨w, hp, ho.usable, hway.2, ?_, ho.var, ho.bits, ho.free⟩
    intro r hr
    have hsome : ∃ r₀, m.loc w.root = some r₀ := by
      cases hr₀ : m.loc w.root with
      | some r₀ => exact ⟨r₀, rfl⟩
      | none =>
        exfalso
        have hf := follow_weaken ho.points.2
        rcases follow_split hf with ⟨h₁, _⟩ | ⟨q, a', before, _, _, h₃, h₄, _⟩
        · obtain ⟨x', hx', _⟩ := at_ok hu
          dsimp only at h₁ hx'
          rw [h₁] at hx'; simp [Mem.content, hr₀] at hx'
        · have key : ∀ (q : List Step) (k : List Nat) l u, m.follow false ⟨.var w.root, k⟩ q = .ok l → m.at? l ≠ .ok u := by
            intro q
            induction q with
            | nil =>
              intro k l u hq hl
              simp [Mem.follow, pure, Except.pure] at hq; subst hq
              obtain ⟨_, hy, _⟩ := at_ok hl; simp [Mem.content, hr₀] at hy
            | cons st q ih =>
              intro k l u hq hl
              cases st with
              | field n => exact ih _ l u hq hl
              | inside =>
                obtain ⟨_, hy, _⟩ := follow_inside hq
                obtain ⟨_, hy, _⟩ := at_ok hy; simp [Mem.content, hr₀] at hy
              | value | part | element => cases hq
          exact key q [] _ _ h₃ h₄
    obtain ⟨r₀, hr₀⟩ := hsome
    have hvar : (c.core m s).isVar w.root := by
      by_cases ho' : c.off ≤ w.root
      · exact .inr ⟨ho', (ho.usable ho').1⟩
      · exact .inl ⟨by omega, ho.var (by omega)⟩
    obtain ⟨r', h₁, h₂⟩ := h.data _ r₀ hvar (by simpa [Ctx.core, Ctx.interest] using ho.points.1) hr₀ (ho.data r₀ hr₀)
    rw [hr] at h₁; cases h₁; exact h₂
  own x w y hx hy hh hk := hi.own x w y hx hy ((h.has hi hcounts hx).mp hh) hk
  pairs x w y b hx hy hn hh hb := hi.pairs x w y b hx hy hn ((h.has hi hcounts hx).mp hh) ((h.has hi hcounts hy).mp hb)
  self x v hx hv := by
    cases hd : v.isData with
    | true => rw [data_addrs hd]; exact .nil
    | false =>
      have hv' := h.value hi hx hv hd
      refine (hi.self x v hx hv').imp_of_mem ?_
      intro a a' ha ha' hs w w' h₁ h₂
      exact hs w w' ((h.points hi hcounts hx hv' ha).mp h₁) ((h.points hi hcounts hx hv' ha').mp h₂)
  sources x v u hx hv hu := by
    have hv' : m.loc (c.slot x) = some v := by
      by_cases hk : (c.var x).kind = .owned
      · refine h.value hi hx hv ?_
        cases hd : v.isData with
        | false => rfl
        | true => simp [sourcesOf, hk, data_views hd] at hu
      · rw [← h.same hx.1 hk]; exact hv
    exact (hi.sources x v u hx hv' hu).imp (fun h => h) fun ⟨w, hw⟩ => ⟨w, h.source hi hcounts hx hv' hu hw⟩
  alone q hq := by
    obtain ⟨x, b, p, h₁, h₂⟩ := hi.alone q hq
    exact ⟨x, b, p, (h.spot hi hcounts (.inl ⟨hq, rfl⟩)).mpr h₁, h.alone _ (.inr ⟨q, hq, x, b, p, h₁, rfl⟩) h₂⟩
  cases f hf x l hr hl := by
    have hx := hi.tidy.fact (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩)) hr
    have hl' := (h.start hi hx).mp hl
    exact h.caseOk hi hcounts (List.mem_map.mpr ⟨f, hf, rfl⟩) hr hl' (hi.cases f hf x l hr hl')
  apt q before hq x b p hs := by
    have hq := h.fact hi hcounts hq
    exact h.apt hi hcounts (hi.apt q before hq x b p ((h.spot hi hcounts hq).mp hs))
  numbers q before hq j hj x w hx hh := hi.numbers q before (h.fact hi hcounts hq) j hj x w hx ((h.has hi hcounts hx).mp hh)
  outerBits i v hv hb hl := by
    have hlt := hi.rooted.isVar i hv
    have hvar : (c.core m s).isVar i := .inl ⟨hlt, hv⟩
    have hsome := h.some_ i hvar
    rw [hl] at hsome
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hsome ▸ rfl : (m.loc i).isSome = true)
    obtain ⟨v', h₁, h₂⟩ := h.bits i u hvar (.inl ⟨hb, hlt⟩) hu (hi.outerBits i u hv hb hu)
    rw [hl] at h₁; cases h₁; exact h₂
  given x w hx hp hh := hi.given x w hx hp ((h.has hi hcounts hx).mp hh)

theorem core_within (c : Ctx) (m : Mem) (s : State) (h : ∀ id ∈ s.live, id < c.width) : (c.core m s).Within (c.interest m s) :=
  ⟨fun i hi => hi.imp (fun h => h) fun ⟨h₁, h₂⟩ => ⟨h₁, by have := h _ h₂; simp only [Site.top]; omega, .inl h₂⟩, Nat.le_add_right _ _,
    fun _ _ => rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h⟩

/-- The same for whoever changes nothing in variables without a value. -/
theorem Inv.respected (hi : Inv c extra m s) (h : Respects (c.interest m s) m m') {extra' : Nat → Nat} (hcounts : Counts c m' extra') : Inv c extra' m' s := by
  refine ⟨hi.toInv₀.keep (h.within (core_within c m s hi.bound)) hcounts, fun id hb ho hl => h.none_ _ (slot_lt hb) (hi.dead id hb ho hl), fun id v hb hp hcnt hv => ?_⟩
  have hvar : (c.interest m s).isVar (c.slot id) := .inr ⟨by simp [Site.slot], slot_lt hb, .inr (by simp [Site.slot, Context.isOwner, hcnt])⟩
  have hsome := h.some_ _ hvar
  rw [hv] at hsome
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hsome ▸ rfl : (m.loc (c.slot id)).isSome = true)
  have hu' := hi.allBits id u hb hp hcnt hu
  by_cases hk : (c.var id).kind = .owned
  · obtain ⟨v', h₁, h₂⟩ := h.bits _ u hvar (.inr ⟨by simp [Site.slot], by simpa [Site.slot] using hk, by simpa [Site.slot] using hcnt⟩) hu hu'
    rw [hv] at h₁; cases h₁; exact h₂
  · have := h.loc _ hvar (by simp only [Ctx.interest, decide_eq_false_iff_not]; exact fun hr => hk (Ctx.isRoot_slot hr))
    rw [this, hu] at hv; cases hv; exact hu'

end Mir
