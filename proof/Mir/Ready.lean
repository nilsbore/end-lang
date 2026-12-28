import Mir.Made

/-!
What the condition says that functions which change something have to fulfill when they are used: everything that is lent in a call is there for whoever gets it alone.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

theorem isShut_ok {place : Place} (h : isShut s place = true) : Shut c s place := by
  simp only [isShut, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.any_eq_false_iff_get] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨fun q hq => ⟨(h₁ q hq).1, fun id hid => ?_⟩, fun f hf => ⟨(h₂ f hf).1, fun id hid => ?_⟩, fun x loan hl hk hu => ?_⟩
  · have := (h₁ q hq).2; simpa [hid] using this
  · have := (h₂ f hf).2; simpa [hid] using this
  · have := h₃ _ hl
    simpa [hk, hu.1, hu.2] using this

/-- A part of a place that nobody else has is one as well. -/
theorem overlaps_more {a b : Place} (t : List Step) (h : a.overlaps b = false) : Place.overlaps ⟨a.root, a.path ++ t⟩ b = false := by
  simp only [Place.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq, Classical.not_not, bare_append] at h ⊢
  exact h.imp (fun h => h) fun h => relation_more _ h

/-- The place is one of these, or a part of one. -/
def Under (places : List Place) (p : Place) : Prop := ∃ q ∈ places, ∃ t, p = ⟨q.root, q.path ++ t⟩

theorem Under.self {places : List Place} {p : Place} (h : p ∈ places) : Under places p := ⟨p, h, [], by simp⟩

theorem Under.apart {xs ys : List Place} (h : ∀ x ∈ xs, ∀ y ∈ ys, x.overlaps y = false) {p q : Place} (hp : Under xs p) (hq : Under ys q) : p.overlaps q = false := by
  obtain ⟨x, hx, t, rfl⟩ := hp
  obtain ⟨y, hy, u, rfl⟩ := hq
  exact overlaps_symm (overlaps_more u (overlaps_symm (overlaps_more t (h x hx y hy))))

theorem apartFrom_ok {xs ys : List Place} (h : apartFrom xs ys = true) : ∀ x ∈ xs, ∀ y ∈ ys, x.overlaps y = false := by
  simpa [apartFrom] using h

theorem groups_cons {first : List Place} {rest : List (List Place)} (h : groups (first :: rest) = true) :
    (∀ g ∈ rest, ∀ x ∈ first, ∀ y ∈ g, x.overlaps y = false) ∧ (∀ place others, first = place :: others → ∀ y ∈ others, place.overlaps y = false) ∧ groups rest = true := by
  simp only [groups, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun g hg => apartFrom_ok (h.1.1 g hg), fun place others he y hy => ?_, h.2⟩
  subst he
  exact apartFrom_ok h.1.2 place (by simp) y hy

/-- The places that an argument lends. -/
def Arg.lends (c : Context) (made : Made) (arg : Arg) : List Place := (arg.plain c made).mut?.toList ++ (arg.along c made).map (·.2)

theorem takes_lent {id : Nat} {made : Made} (hm : MadeOk c s made) (hlent : c.isLentVar id = true) : made id = [] := by
  cases h : made id with
  | nil => rfl
  | cons p l =>
    have := (hm id (by rw [h]; nofun)).2.1
    rw [lentVar_kind hlent] at this; cases this

theorem changing_mem {id : Nat} {p : Place} : p ∈ s.changing id ↔ (id, (⟨.changes, p⟩ : Loan)) ∈ s.loans := by
  simp only [State.changing, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, ⟨k, q⟩⟩, ⟨h, rfl, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨_, ⟨h, rfl, rfl⟩, rfl⟩

/-- What a function takes along is what the condition is about. -/
theorem takes_ok {made : Made} (hm : MadeOk c s made) {place : Place} (htakes : takesAlong c made place = true) {ty : Nat} (hread : Mir.read c s place = .ok ty) :
    ∃ id, place = ⟨some id, []⟩ ∧ Usable s id ∧ (c.var id).kind ≠ .borrowed ∧ mayTake c s place = true ∧
      taken c s place = place :: (if c.isLentVar id then [] else s.changing id) ∧
      (∀ p ∈ made id, p.2 ∈ (if c.isLentVar id then [] else s.changing id)) ∧ ((made id).map (·.2)).Pairwise fun a b => a.overlaps b = false := by
  obtain ⟨id, _, hroot, hu, _⟩ := read_ok hread
  obtain ⟨root, path⟩ := place
  dsimp only at hroot; subst hroot
  simp only [takesAlong, Bool.and_eq_true, List.isEmpty_iff, Option.any_some, Bool.or_eq_true, Bool.not_eq_true'] at htakes
  obtain ⟨rfl, hor⟩ := htakes
  have hmay : c.isLentVar id = false → made id ≠ [] := by
    intro h hn; rw [h, hn] at hor; simp at hor
  by_cases hlent : c.isLentVar id = true
  · have hno := takes_lent hm hlent
    have : mayTake c s ⟨some id, []⟩ = true := by simp [mayTake, hlent]
    refine ⟨id, rfl, hu, by rw [lentVar_kind hlent]; nofun, this, by simp [taken, this, hlent], fun p hp => by rw [hno] at hp; simp at hp, by rw [hno]; exact .nil⟩
  · have hlent : c.isLentVar id = false := by simpa using hlent
    have hne := hmay hlent
    obtain ⟨_, hk, h₃⟩ := hm id hne
    obtain ⟨h₄, h₅⟩ := h₃ hu
    have hin : ∀ p ∈ made id, p.2 ∈ s.changing id := fun p hp => changing_mem.mpr (h₄ p hp)
    have : mayTake c s ⟨some id, []⟩ = true := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
      have hne' : s.changing id ≠ [] := List.ne_nil_of_mem (hin p hp)
      simp [mayTake, hne']
    exact ⟨id, rfl, hu, by rw [hk]; nofun, this, by simp [taken, this, hlent], fun p hp => by simpa [hlent] using hin p hp, h₅⟩

/-- Everything that an argument lends is something that the condition is about. -/
theorem lends_ok {made : Made} (hm : MadeOk c s made) {arg : Arg} (hread : ∀ p, arg.lend? = some p → ∃ ty, Mir.read c s p = .ok ty)
    (hwithin : ∀ place others, arg.taken c s = place :: others → ∀ y ∈ others, place.overlaps y = false) :
    (∀ p ∈ arg.lends c made, p ∈ arg.taken c s) ∧ (arg.lends c made).Pairwise fun a b => a.overlaps b = false := by
  cases arg with
  | own | borrow => exact ⟨fun p h => by simp [Arg.lends, Arg.plain, Arg.mut?, Arg.along] at h, by simp [Arg.lends, Arg.plain, Arg.mut?, Arg.along]⟩
  | «mut» place => exact ⟨fun p h => by simpa [Arg.lends, Arg.plain, Arg.mut?, Arg.along, Arg.taken] using h, by simp [Arg.lends, Arg.plain, Arg.mut?, Arg.along]⟩
  | lend place =>
    obtain ⟨ty, hr⟩ := hread place rfl
    by_cases ht : takesAlong c made place = true
    · obtain ⟨id, rfl, hu, _, _, h₁, h₂, h₃⟩ := takes_ok hm ht hr
      have e : (Arg.lend ⟨some id, []⟩).lends c made = ⟨some id, []⟩ :: (made id).map (·.2) := by simp [Arg.lends, Arg.plain, Arg.along, ht, Arg.mut?]
      have h₂' : ∀ p ∈ (made id).map (·.2), p ∈ (if c.isLentVar id then [] else s.changing id) := by
        intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h₂ q hq
      rw [e]
      refine ⟨fun p hp => ?_, .cons (fun q hq => hwithin _ _ h₁ q (h₂' q hq)) h₃⟩
      show p ∈ taken c s ⟨some id, []⟩
      rw [h₁]
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h₂' p hp)
    · have e : (Arg.lend place).lends c made = [] := by simp [Arg.lends, Arg.plain, Arg.along, ht, Arg.mut?]
      rw [e]; exact ⟨fun _ h => by simp at h, .nil⟩

theorem flatMap_perm {α β : Type} (f g : α → List β) (l : List α) : (l.flatMap f ++ l.flatMap g).Perm (l.flatMap fun x => f x ++ g x) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine .append_left _ ?_
    refine List.perm_append_comm_assoc _ _ _ |>.trans ?_
    exact .append_left _ ih

theorem lends_perm (c : Context) (made : Made) (args : List Arg) (others : List Place) :
    List.Perm (List.filterMap (fun arg : Arg => arg.mut?) (args.map (fun arg : Arg => arg.plain c made) ++
      ((args.flatMap (fun arg : Arg => arg.along c made)).map (fun p => p.2) ++ others).map Arg.mut)) (others ++ args.flatMap (fun arg : Arg => arg.lends c made)) := by
  have h₁ : (args.map (·.plain c made)).filterMap (·.mut?) = args.flatMap fun arg => (arg.plain c made).mut?.toList := by
    induction args with
    | nil => rfl
    | cons arg args ih =>
      simp only [List.map_cons, List.filterMap_cons, List.flatMap_cons]
      cases (arg.plain c made).mut? <;> simp [ih]
  have h₂ : ∀ l : List Place, (l.map Arg.mut).filterMap (·.mut?) = l := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simpa only [List.map_cons, List.filterMap_cons, Arg.mut?, List.cons.injEq, true_and] using ih
  have h₃ : (args.flatMap (·.along c made)).map (·.2) = args.flatMap fun arg => (arg.along c made).map (·.2) := List.map_flatMap
  rw [List.filterMap_append, h₁, h₂, h₃, ← List.append_assoc]
  exact List.perm_append_comm.trans (.append_left _ (flatMap_perm _ _ _))

/-- What `isReady` says. `after` is what is known when all arguments are there. -/
structure Ready (c : Context) (after : State) (callee : Option Place) (args : List Arg) (read : List Place) : Prop where
  groups : groups (callee.elim [] (taken c after) :: args.map (·.taken c after)) = true
  free : ∀ g ∈ (callee.elim [] (taken c after) :: args.map (·.taken c after)), ∀ p ∈ g, (∃ ty, Mir.write c after p = .ok ty) ∧ Shut c after p ∧
    (∀ r ∈ read, p.overlaps r = false) ∧ ∀ place, callee = some place → mayTake c after place = false → p.overlaps place = false
  callee : ∀ place, callee = some place → ∃ ty, Mir.read c after place = .ok ty
  lent : ∀ place, Arg.lend place ∈ args → ∃ ty, Mir.read c after place = .ok ty

theorem isOk_ok {α : Type} {r : Checked α} (h : r.isOk = true) : ∃ x, r = .ok x := by
  cases r with
  | ok x => exact ⟨x, rfl⟩
  | error => simp [Except.isOk, Except.toBool] at h

theorem isReady_ok {callee : Option Place} {args : List Arg} {params : List Param} (h : isReady c s callee args params = true) {after : State} {changed read : List Place}
    (hc : Mir.arguments c (callee.elim s fun place => (touch c s place .read).shared place) args params = .ok (after, changed, read)) : Ready c after callee args read := by
  simp only [isReady, hc, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨h₂, fun g hg p hp => ?_, fun place hpl => ?_, fun place hpl => ?_⟩
  · obtain ⟨⟨h₄, h₅⟩, h₆⟩ := h₃ p (List.mem_flatten.mpr ⟨g, hg, hp⟩)
    have h₆ := apartFrom_ok h₆ p (by simp)
    refine ⟨isOk_ok h₄, isShut_ok h₅, fun r hr => h₆ r (by simp [hr]), fun place hpl hno => h₆ place ?_⟩
    subst hpl; simp [hno]
  · subst hpl; exact isOk_ok (h₁ place (by simp)).2
  · exact isOk_ok (h₁ place (List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨_, hpl, rfl⟩)))).2

/-- Everything that `handOver_sound` needs. `first` is what the function itself lends, or what else belongs to it. -/
theorem Ready.places {after : State} {callee : Option Place} {args pre : List Arg} {read : List Place} (h : Ready c after callee args read) {made : Made}
    (hm : MadeOk c after made) {others : List Place}
    (hunder : ∀ p ∈ others ++ pre.flatMap (·.lends c made), Under (callee.elim [] (taken c after)) p ∧ CanLend c after p ∧ Shut c after p ∧ ∀ id, p.root = some id → (c.var id).kind ≠ .borrowed)
    (hpairs : (others ++ pre.flatMap (·.lends c made)).Pairwise fun a b => a.overlaps b = false) {all : List Arg}
    (hall : all = (pre ++ args).map (·.plain c made) ++ (((pre ++ args).flatMap (·.along c made)).map (·.2) ++ others).map .mut) :
    (∀ place, Arg.mut place ∈ all → CanLend c after place ∧ Shut c after place ∧ ∀ id, place.root = some id → (c.var id).kind ≠ .borrowed) ∧
      (all.filterMap (·.mut?)).Pairwise (fun a b => a.overlaps b = false) ∧
      (∀ place, Arg.mut place ∈ all → place ∈ others ++ pre.flatMap (·.lends c made) ∨ ∃ arg ∈ args, place ∈ arg.taken c after) := by
  have hargs : ∀ arg ∈ args, (∀ p ∈ arg.lends c made, p ∈ arg.taken c after) ∧ (arg.lends c made).Pairwise fun a b => a.overlaps b = false := by
    intro arg harg
    refine lends_ok hm (fun p hp => ?_) ?_
    · cases arg <;> cases hp
      exact h.lent _ harg
    · have : ∀ {gs : List (List Place)}, Mir.groups gs = true → ∀ g ∈ gs, ∀ place others, g = place :: others → ∀ y ∈ others, place.overlaps y = false := by
        intro gs
        induction gs with
        | nil => intro _ g hg; simp at hg
        | cons first rest ih =>
          intro hgs g hg
          obtain ⟨_, h₂, h₃⟩ := groups_cons hgs
          rcases List.mem_cons.mp hg with rfl | hg
          · exact h₂
          · exact ih h₃ g hg
      exact this h.groups _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨arg, harg, rfl⟩))
  obtain ⟨hcross, _, hrest⟩ := groups_cons h.groups
  have hperm : (all.filterMap (·.mut?)).Perm ((others ++ pre.flatMap (·.lends c made)) ++ args.flatMap (·.lends c made)) := by
    rw [hall]
    have := lends_perm c made (pre ++ args) others
    have e : others ++ (pre ++ args).flatMap (·.lends c made) = (others ++ pre.flatMap (·.lends c made)) ++ args.flatMap (·.lends c made) := by
      rw [List.flatMap_append, List.append_assoc]
    rwa [e] at this
  have hmem : ∀ place, Arg.mut place ∈ all → place ∈ others ++ pre.flatMap (·.lends c made) ∨ ∃ arg ∈ args, place ∈ arg.taken c after := by
    intro place hin
    have : place ∈ all.filterMap (·.mut?) := List.mem_filterMap.mpr ⟨_, hin, rfl⟩
    rcases List.mem_append.mp (hperm.mem_iff.mp this) with h' | h'
    · exact .inl h'
    · obtain ⟨arg, ha, hp⟩ := List.mem_flatMap.mp h'
      exact .inr ⟨arg, ha, (hargs arg ha).1 _ hp⟩
  refine ⟨fun place hin => ?_, ?_, hmem⟩
  · rcases hmem place hin with h' | ⟨arg, ha, hp⟩
    · exact (hunder place h').2
    · obtain ⟨hw, hs, _⟩ := h.free _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨arg, ha, rfl⟩)) place hp
      refine ⟨.inl hw, hs, fun id hid => ?_⟩
      obtain ⟨ty, hw⟩ := hw
      unfold Mir.write at hw
      rw [hid] at hw
      exact (ok_if hw).1
  · refine (List.Perm.pairwise_iff (fun h => overlaps_symm h) hperm).mpr (List.pairwise_append.mpr ⟨hpairs, ?_, fun p hp q hq => ?_⟩)
    · -- The arguments among each other.
      have key : ∀ l : List Arg, (∀ arg ∈ l, arg ∈ args) → Mir.groups (l.map (·.taken c after)) = true → (l.flatMap (·.lends c made)).Pairwise fun a b => a.overlaps b = false := by
        intro l
        induction l with
        | nil => intro _ _; exact .nil
        | cons arg l ih =>
          intro hl hg
          obtain ⟨g₁, _, g₃⟩ := groups_cons hg
          rw [List.flatMap_cons]
          refine List.pairwise_append.mpr ⟨(hargs arg (hl arg (by simp))).2, ih (fun x hx => hl x (by simp [hx])) g₃, fun p hp q hq => ?_⟩
          obtain ⟨other, ho, hq⟩ := List.mem_flatMap.mp hq
          exact g₁ _ (List.mem_map.mpr ⟨other, ho, rfl⟩) p ((hargs arg (hl arg (by simp))).1 p hp) q ((hargs other (hl other (by simp [ho]))).1 q hq)
      exact key args (fun _ h => h) hrest
    · obtain ⟨arg, ha, hq⟩ := List.mem_flatMap.mp hq
      exact Under.apart (hcross _ (List.mem_map.mpr ⟨arg, ha, rfl⟩)) (hunder p hp).1 (.self ((hargs arg ha).1 q hq))

/-- Whatever the arguments lend has nothing to do with the function itself. -/
theorem Ready.apart {after : State} {place : Place} {args : List Arg} {read : List Place} (h : Ready c after (some place) args read) {arg : Arg} (harg : arg ∈ args)
    {p : Place} (hp : p ∈ arg.taken c after) : p.overlaps place = false := by
  cases hmay : mayTake c after place with
  | false => exact (h.free _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨arg, harg, rfl⟩)) p hp).2.2.2 place rfl hmay
  | true =>
    obtain ⟨hcross, _⟩ := groups_cons h.groups
    exact overlaps_symm (hcross _ (List.mem_map.mpr ⟨arg, harg, rfl⟩) place (by simp [taken, hmay]) p hp)

end Mir
