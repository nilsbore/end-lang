import Mir.Statements

/-!
`unique` copies what is on the heap if it has other owners. Everything that is known stays true, also about what is in it: a variable that has
borrowed a part has the same bits as that part of the copy.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

theorem follow_fields (m : Mem) (alone : Bool) (loc : Loc) (k : List Nat) :
    m.follow alone loc (fields k) = .ok ⟨loc.base, loc.path ++ k⟩ := by
  induction k generalizing loc with
  | nil => simp [fields, Mem.follow, pure, Except.pure]
  | cons n k ih =>
    show m.follow alone ⟨loc.base, loc.path ++ [n]⟩ (fields k) = _
    rw [ih]; simp

/-- The way to a place that has changed is still the same. -/
theorem still_way (h : Counts c m extra) {id : Nat} (hid : c.isRoot id) {p : List Step} {loc : Loc} {old new : V}
    (hf : m.follow true ⟨.var id, []⟩ p = .ok loc) (hv : m.at? loc = .ok old) (hc : Changed m m' loc new) : Holds m' id p new := by
  refine ⟨loc, ?_, ?_⟩
  · rcases follow_split hf with ⟨h₁, h₂⟩ | ⟨q, a, before, h₁, h₂, h₃, h₄, _⟩
    · rw [h₂, follow_fields]; cases loc; simp at h₁ ⊢; exact h₁.symm
    · obtain ⟨e₁, e₂⟩ := follow_before h hid hf hc (follow_weaken h₃) h₄ h₂
      rw [h₂, follow_append, e₁]
      simp only [Except.bind, Mem.follow, bind, e₂, Bool.false_and, Bool.false_eq_true, if_false]
      rw [follow_fields]; cases loc; simp at h₁ ⊢; exact h₁.symm
  · obtain ⟨w, hw, hg⟩ := at_ok hv
    exact at_of (hc.here w hw) (get_set hg new)

/-- After a pointer was replaced by one to a copy, what was behind it is found in the copy. -/
theorem behind_copy (h : Counts c m extra) {id : Nat} (hid : c.isRoot id) {p r : List Step} {loc : Loc} {a b : Nat} {val w : V}
    (hf : m.follow true ⟨.var id, []⟩ p = .ok loc) (hv : m.at? loc = .ok (.ref a)) (ha : m.content (.obj a) = some val)
    (hb : m.content (.obj b) = some val) (hne : loc.base ≠ .obj b) (hc : Changed m m' loc (.ref b))
    (hw : Holds m id (p ++ .inside :: r) w) : Holds m' id (p ++ .inside :: r) w := by
  obtain ⟨l, hl, hlv⟩ := hw
  have hsplit : ∀ (n : Mem) (q : List Step) (l₀ : Loc) (d : Nat), n.follow false ⟨.var id, []⟩ p = .ok l₀ → n.at? l₀ = .ok (.ref d) →
      n.follow false ⟨.var id, []⟩ (p ++ .inside :: q) = n.follow false ⟨.obj d, []⟩ q := by
    intro n q l₀ d h₁ h₂
    rw [follow_append, h₁]
    simp [Except.bind, Mem.follow, bind, h₂]
  -- Nothing behind the pointer leads back to where that is.
  have away : ∀ (r₁ : List Step) (l₁ : Loc), m.follow false ⟨.obj a, []⟩ r₁ = .ok l₁ → l₁.base ≠ loc.base := by
    intro r₁ l₁ h₁ hbase
    have h₂ : m.follow false ⟨.var id, []⟩ (p ++ .inside :: r₁) = .ok l₁ := by rw [hsplit m r₁ loc a (follow_weaken hf) hv]; exact h₁
    obtain ⟨_, way, e₁, e₂⟩ := same_way h hid hid hf h₂ hbase.symm
    rw [e₁, List.append_assoc, List.append_cancel_left_eq] at e₂
    have : Step.inside ∈ fields l₁.path := by rw [← e₂]; simp
    simp [fields] at this
  rw [hsplit m r loc a (follow_weaken hf) hv] at hl
  obtain ⟨loc', hf', hv'⟩ := still_way h hid hf hv hc
  -- As long as there are only fields, both paths are in the two copies. After the next pointer, they are the same.
  have later : ∀ (r₂ r₁ : List Step) (l₁ : Loc), m.follow false ⟨.obj a, []⟩ r₁ = .ok l₁ → m.follow false l₁ r₂ = .ok l →
      m'.follow false l₁ r₂ = .ok l := by
    intro r₂
    induction r₂ with
    | nil => intro _ _ _ h; exact h
    | cons s r₂ ih =>
      intro r₁ l₁ h₁ h₂
      cases s with
      | field n =>
        simp only [Mem.follow] at h₂ ⊢
        exact ih (r₁ ++ [.field n]) _ (by rw [follow_append, h₁]; rfl) h₂
      | inside =>
        have hsame : m'.at? l₁ = m.at? l₁ := by unfold Mem.at?; rw [hc.same _ (away r₁ l₁ h₁)]
        simp only [Mem.follow, bind, Except.bind] at h₂ ⊢
        rw [hsame]
        cases hu : m.at? l₁ with
        | error e => rw [hu] at h₂; cases h₂
        | ok u =>
          rw [hu] at h₂
          cases u with
          | ref d =>
            simp only [Bool.false_and] at h₂ ⊢
            exact ih (r₁ ++ [.inside]) ⟨.obj d, []⟩ (by rw [follow_append, h₁]; simp [Except.bind, Mem.follow, bind, hu, pure, Except.pure]) h₂
          | num | tag | code | lent | nil | cons => cases h₂
      | value | part | element => cases h₂
  have hbv : m'.content (.obj b) = some val := by rw [hc.same _ (Ne.symm hne), hb]
  have first : ∀ (r₂ : List Step) (k : List Nat), m.follow false ⟨.obj a, k⟩ r₂ = .ok l →
      ∃ l', m'.follow false ⟨.obj b, k⟩ r₂ = .ok l' ∧ m'.at? l' = .ok w := by
    intro r₂
    induction r₂ with
    | nil =>
      intro k h₂
      simp [Mem.follow, pure, Except.pure] at h₂; subst h₂
      refine ⟨⟨.obj b, k⟩, rfl, ?_⟩
      obtain ⟨x, hx, hg⟩ := at_ok hlv
      rw [ha] at hx; cases hx
      exact at_of hbv hg
    | cons s r₂ ih =>
      intro k h₂
      cases s with
      | field n => simp only [Mem.follow] at h₂ ⊢; exact ih _ h₂
      | inside =>
        simp only [Mem.follow, bind, Except.bind] at h₂ ⊢
        cases hu : m.at? ⟨.obj a, k⟩ with
        | error e => rw [hu] at h₂; cases h₂
        | ok u =>
          rw [hu] at h₂
          obtain ⟨x, hx, hg⟩ := at_ok hu
          rw [ha] at hx; cases hx
          rw [at_of (m := m') (loc := ⟨.obj b, k⟩) hbv hg]
          cases u with
          | ref d =>
            simp only [Bool.false_and] at h₂ ⊢
            have h₃ : m.follow false ⟨.obj a, []⟩ (fields k ++ [.inside]) = .ok ⟨.obj d, []⟩ := by
              rw [follow_append, follow_fields]; simp [Except.bind, Mem.follow, bind, hu, pure, Except.pure]
            have h₄ := later r₂ _ _ h₃ (by simpa using h₂)
            refine ⟨l, by simpa using h₄, ?_⟩
            have h₅ : m.follow false ⟨.obj a, []⟩ ((fields k ++ [.inside]) ++ r₂) = .ok l := by
              rw [follow_append, h₃]; simpa [Except.bind] using h₂
            have : m'.at? l = m.at? l := by unfold Mem.at?; rw [hc.same _ (away _ l h₅)]
            rw [this]; exact hlv
          | num | tag | code | lent | nil | cons => cases h₂
      | value | part | element => cases h₂
  obtain ⟨l', h₁, h₂⟩ := first r [] hl
  exact ⟨l', by rw [hsplit m' r loc' b hf' hv']; exact h₁, h₂⟩

/-- To know that a place has no other owners, if nothing has borrowed what is around it. -/
theorem Inv.addAlone (h : Inv c extra m s) {place : Place} {id : Nat} (hroot : place.root = some id) (hid : id < c.width) (hlive : id ∈ s.live)
    (hk : (c.var id).kind ≠ .borrowed) {p : List Step} (hfit : Fits m.now place.path p) (hsole : Sole m id p)
    (hfree : ∀ x r path, Usable s x → (x, ⟨.like, ⟨some r, path⟩⟩) ∈ s.loans → Place.contains ⟨some r, path⟩ place = false) :
    Inv c extra m { s with alone := place :: s.alone } := by
  refine ⟨⟨h.counts, h.bound, h.owned, h.pointers, h.dead, h.bits, fun x hu hkx => ?_, h.around, fun q hq => ?_, h.cases⟩, h.holes⟩
  · obtain ⟨v, hv, hc⟩ := h.borrowed x hu hkx
    refine ⟨v, hv, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ h₃
    | place r path p h₁ h₂ h₃ h₄ h₅ h₆ =>
      refine .place r path p h₁ h₂ h₃ h₄ h₅ fun q hq => ?_
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hfree x r path hu h₁
      · exact h₆ q hq
    | left r p h₁ h₂ h₃ h₄ h₅ h₆ =>
      refine .left r p h₁ h₂ h₃ (fun q hq => ?_) h₅ h₆
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hroot]; rintro ⟨⟩; exact h₃ hlive
      · exact h₄ q hq
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨id, p, hroot, hid, hk, hfit, hsole⟩
    · exact h.alone q hq

/-- There is a pointer wherever a path goes on behind one. -/
theorem on_the_way {id : Nat} {p q r : List Step} {l : Loc} (hf : m.follow false ⟨.var id, []⟩ p = .ok l) (e : p = q ++ .inside :: r) :
    ∃ b, Holds m id q (.ref b) := by
  rw [e, follow_append] at hf
  cases hl : m.follow false ⟨.var id, []⟩ q with
  | error e' => rw [hl] at hf; cases hf
  | ok l' =>
    rw [hl] at hf
    simp only [Except.bind, Mem.follow, bind] at hf
    cases hv : m.at? l' with
    | error e' => rw [hv] at hf; cases hf
    | ok w =>
      rw [hv] at hf
      cases w with
      | ref b => exact ⟨b, l', hl, hv⟩
      | num | tag | code | lent | nil | cons => cases hf

/-- What was followed with `alone` has one owner each time. -/
theorem follow_counts {id : Nat} {p : List Step} {l : Loc} (hf : m.follow true ⟨.var id, []⟩ p = .ok l) :
    ∀ q r b, p = q ++ .inside :: r → Holds m id q (.ref b) → m.count b = 1 := by
  rintro q r b rfl ⟨l', hl', hv⟩
  rw [follow_append] at hf
  cases hq : m.follow true ⟨.var id, []⟩ q with
  | error e => rw [hq] at hf; cases hf
  | ok l₁ =>
    rw [hq] at hf
    have := follow_weaken hq
    rw [hl'] at this; cases this
    simp only [Except.bind, Mem.follow, bind, hv] at hf
    split at hf
    · cases hf
    · rename_i hc; simpa using hc

theorem unique_sound (h : Inv c extra m s) (hs : Simple c) {place : Place} (n : Nat → Int)
    (hc : Mir.op c s (.unique place) = .ok s') :
    (∀ e, m.op c n (.unique place) = .error e → e ≠ .memory) ∧ ∀ m', m.op c n (.unique place) = .ok m' → Inv c extra m' s' := by
  simp only [Mir.op] at hc
  obtain ⟨ty, hw, h₂⟩ := ok_bind hc
  obtain ⟨_, _, h₃⟩ := ok_bind h₂
  obtain ⟨id, hroot, hk, hu, hlerr, hlok⟩ := write_sound h (fun id _ => hs.free id _) hw
  have hid : c.isRoot id := Ctx.isRoot_own (h.bound id hu.1) hk
  obtain ⟨x, hx⟩ := h.owned id hu.1 hk
  simp only [Mem.op, bind, Except.bind]
  cases hloc : m.locate c true place with
  | error e => exact ⟨fun e' h' => (by cases h'; exact hlerr e hloc), fun _ h' => by cases h'⟩
  | ok loc =>
    obtain ⟨hfine, p, hfit, hl'⟩ := hlok loc hloc
    have hsp := hfit.simple
    have hl := follow_weaken hl'
    dsimp only
    cases hv : m.at? loc with
    | error e =>
      refine ⟨fun e' h' => ?_, fun _ h' => by cases h'⟩
      cases h'
      refine (use_sound h hu (hs.free id place.path) hfit.any hl hfine).1 e ?_
      simp only [Mem.use, hv, bind, Except.bind]
    | ok u =>
      cases u with
      | num | tag | code | nil | cons => exact ⟨fun e' h' => (by cases h'; nofun), fun _ h' => by cases h'⟩
      | lent =>
        exfalso
        obtain ⟨p', hown, _⟩ := (h.clear (fun r p ho => absurd ho (hs.none r p)) hu hl hv rfl).1 (List.prefix_refl _)
        exact hs.none _ _ hown
      | ref a =>
        dsimp only
        have hholds : Holds m id p (.ref a) := ⟨loc, hl, hv⟩
        have halone := follow_counts hl'
        obtain ⟨o, ho⟩ := hholds.there h.counts hid a (by simp [occ])
        have hcount : m.count a = o.count := by simp [Mem.count, ho]
        rw [ho]
        dsimp only
        have hinto : m.follow false ⟨.var id, []⟩ (p ++ [.inside]) = .ok ⟨.obj a, []⟩ := by
          rw [follow_append, hl]; simp [Except.bind, Mem.follow, bind, hv, pure, Except.pure]
        have hwhole : o.val.whole = true := by
          cases hw : o.val.whole with
          | true => rfl
          | false =>
            exfalso
            obtain ⟨k, hg⟩ := whole_spec hw
            obtain ⟨p', hown, _⟩ := (h.clear (fun r p ho => absurd ho (hs.none r p)) hu hinto
              (l₀ := ⟨.obj a, k⟩) (at_of (w := o.val) (by simp [Mem.content, ho]) hg) rfl).2 List.nil_prefix
            exact hs.none _ _ hown
        simp only [hwhole, Bool.not_true, Bool.false_eq_true, if_false]
        -- What the checker knows afterwards, without the place itself.
        obtain ⟨hweak, hconf⟩ := touch_spec (c := c) s place .alone
        have hweak' := hweak.trans (weaker_shared _ place)
        have hfree : ∀ x r path, Usable ((touch c s place .alone).shared place) x → (x, ⟨.like, ⟨some r, path⟩⟩) ∈ s.loans →
            Place.contains ⟨some r, path⟩ place = false := by
          intro x r path hux hmem
          simpa [Loan.conflicts] using hconf x _ hmem hux
        have hfree' : ∀ x r path, Usable ((touch c s place .alone).shared place) x →
            (x, ⟨.like, ⟨some r, path⟩⟩) ∈ ((touch c s place .alone).shared place).loans → Place.contains ⟨some r, path⟩ place = false :=
          fun x r path hux hmem => hfree x r path hux (invalidate_loans _ _ _ _ hmem)
        by_cases hone : o.count = 1
        · simp only [hone, if_true]
          refine ⟨fun e h' => (by cases h'), fun m' h' => ?_⟩
          cases h'
          split at h₃
          · have := ok_pure h₃; subst this; exact h
          · obtain ⟨_, hlive, h₃⟩ := ok_bind h₃
            have hlive : id ∈ ((touch c s place .alone).shared place).live := by simpa [hroot] using ok_unless hlive
            have := ok_pure h₃; subst this
            refine (h.weaken hweak').addAlone hroot (h.bound id hu.1) hlive hk hfit ⟨⟨a, hholds⟩, fun q r b e hb => ?_⟩ hfree'
            rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
            · have : p = q := by simpa using e
              subst this
              have := hholds.unique hb; cases this; omega
            · refine halone q r' b ?_ hb
              have e' : p ++ [Step.inside] = (q ++ .inside :: r') ++ [y] := by simpa using e
              exact (List.append_inj' e' rfl).1
        · simp only [hone, if_false]
          have hnot : place ∉ s.alone := by
            intro hmem
            obtain ⟨i, p', hi, _, _, hfit', hsole⟩ := h.alone place hmem
            rw [hroot] at hi; cases hi
            obtain ⟨a', ha'⟩ := hsole.1
            have : p = p' := hfit.unique hfit' hholds ha'
            subst this
            have := hsole.2 p [] a rfl hholds
            omega
          rw [if_neg (by simpa using hnot)] at h₃
          obtain ⟨_, hlive, h₃⟩ := ok_bind h₃
          have hlive : id ∈ ((touch c s place .alone).shared place).live := by simpa [hroot] using ok_unless hlive
          have := ok_pure h₃; subst this
          -- The value is what is behind the pointer.
          have hbehind : Holds m id (p ++ [.inside]) o.val := by
            refine ⟨⟨.obj a, []⟩, ?_, by simp [Mem.at?, Mem.content, ho, V.get, pure, Except.pure]⟩
            rw [follow_append, hl]; simp [Except.bind, Mem.follow, bind, hv, pure, Except.pure]
          have hinside : ∀ q i, Sole m i q → c.isRoot i → (i = id → ¬ p ++ [.inside] <+: q) → ∀ q₁ r b,
              q ++ [.inside] = q₁ ++ .inside :: r → Holds m i q₁ (.ref b) → occ b o.val = 0 := by
            intro q i hsole hri hno q₁ r b e hb
            by_cases hob : 0 < occ b o.val
            · obtain ⟨hii, hpre⟩ := sole_apart h.counts hri hid hsole e hb hbehind hob
              exact absurd (hpre.trans (prefix_of_split e)) (hno hii)
            · omega
          obtain ⟨m₁, hm₁, hcontent, hcount₁, hsize₁, hpend₁, hloc₁, hfresh₁⟩ :=
            retain_effect (l := o.val.refs) (Counts.there_refs fun b hb => (hbehind.there h.counts hid b hb)) h.counts.fresh
          have hI₁ : Inv c (fun b => extra b + occ b o.val) m₁ ((touch c s place .alone).shared place) := by
            refine (h.weaken hweak').more hs ⟨by rw [hsize₁]; exact hfresh₁, fun b => ?_⟩ hcontent ?_
            · rw [hcount₁, h.counts.count, owners_content hcontent hsize₁ hpend₁, occ_refs]; omega
            · intro i q hq q₁ r b e hb
              obtain ⟨hri, _, hsole⟩ := (h.weaken hweak').known hq
              rw [hcount₁, occ_refs, hinside q i hsole hri (fun hii hpre => ?_) q₁ r b e hb]
              · rfl
              · rcases hq with ⟨known, hin, hr, _, hfit', _⟩ | ⟨hi, _⟩
                · have := contains_of_prefix (p := place) (q := known) (by rw [hroot, hr, hii]) hfit hfit' ((List.prefix_append _ _).trans hpre)
                  rw [shared_alone hin] at this; cases this
                · have := h.bound id hu.1; omega
          have hI₂ := hI₁.alloc hs hwhole
          obtain ⟨_, hmore, hsameheap, hnew⟩ := alloc_effect hI₁.counts
          rw [hm₁]
          dsimp only
          have hall : ∀ base w, m.content base = some w → (m₁.alloc o.val).1.content base = some w :=
            fun base w hw => hmore base w (by rw [hcontent]; exact hw)
          have hsize₂ : (m₁.alloc o.val).2 = m.size := hsize₁
          have hlocs : ∀ j, (m₁.alloc o.val).1.loc j = m.loc j := fun j => by show m₁.loc j = _; rw [hloc₁]
          have hfit₂ : Fits (m₁.alloc o.val).1.now place.path p := hfit.still fun j _ _ => hlocs j
          -- The way to the place is the same, and still nobody else has it.
          have hway : ∀ q r b, p = q ++ .inside :: r → Holds (m₁.alloc o.val).1 id q (.ref b) → (m₁.alloc o.val).1.count b = 1 := by
            intro q r b e hb
            obtain ⟨b', hb'⟩ := on_the_way hl e
            have := (hb'.more hall).unique hb; cases this
            have hsole : Sole m id q := ⟨⟨b, hb'⟩, fun q' r' d e' hd => halone q' (r' ++ r) d (by
              have : p = (q ++ [.inside]) ++ r := by simp [e]
              rw [this, e']; simp) hd⟩
            have h₀ := hinside q id hsole hid (fun _ hpre => by have := hpre.length_le; rw [e] at this; simp at this; omega) q [] b rfl hb'
            obtain ⟨d, hd⟩ := hb'.there h.counts hid b (by simp [occ])
            have hlt := h.counts.inside hd
            have h₁ : (m₁.alloc o.val).1.count b = m₁.count b := by simp only [Mem.count]; rw [hsameheap b (by rw [hsize₁]; exact hlt)]
            rw [h₁, hcount₁, occ_refs, h₀]
            exact halone q r b e hb'
          obtain ⟨hf₂', _⟩ := follow_keep (m' := (m₁.alloc o.val).1) (fun _ => True) (fun b v _ => hall b v) (fun _ _ _ _ => trivial)
            (loc := ⟨.var id, []⟩) trivial hl
          have hft : (m₁.alloc o.val).1.follow true ⟨.var id, []⟩ p = .ok loc := by rw [follow_same hway, hf₂']
          have hv₂ := at_keep (m' := (m₁.alloc o.val).1) (fun _ => True) (fun b v _ => hall b v) (l := loc) trivial hv
          have hhere : Holds (m₁.alloc o.val).1 id p (.ref a) := ⟨loc, hf₂', hv₂⟩
          have hbase := root_of_follow hI₂.counts hid hf₂' hv₂
          have hne : loc.base ≠ .obj (m₁.alloc o.val).2 := by
            have := root_of_follow h.counts hid hl hv
            intro hb
            rw [hb, hsize₂] at this
            exact absurd this (Nat.lt_irrefl _)
          obtain ⟨m₃, hput, hchanged, howners, hcount₃, hsize₃, hpend₃, hfresh₃, hother, hsome⟩ :=
            put_effect (c := c) (new := .ref (m₁.alloc o.val).2) hI₂.counts.fresh hbase hv₂
          rw [hput]
          refine ⟨fun e h' => (by cases h'), fun m' h' => ?_⟩
          cases h'
          have hca : (m₁.alloc o.val).1.content (.obj a) = some o.val := hall _ _ (by simp [Mem.content, ho])
          have hcb : (m₁.alloc o.val).1.content (.obj (m₁.alloc o.val).2) = some o.val := by
            show ((m₁.alloc o.val).1.heap m₁.size).map (·.val) = _
            rw [hnew]; rfl
          -- Whatever is not on the way to the pointer is still there.
          have stay : ∀ {r q w}, c.isRoot r → simple q → (r = id → relation q p = .disjoint ∨ ∃ x t, q = p ++ x :: t) → Holds (m₁.alloc o.val).1 r q w → Holds m₃ r q w := by
            intro r q w hr hsq hcase hh
            by_cases hri : r = id
            · subst hri
              rcases hcase rfl with hd | ⟨st, t, e⟩
              · obtain ⟨l, hf, hlv⟩ := hh
                obtain ⟨e₁, e₂⟩ := follow_change hI₂.counts hid hr hft hchanged hf hlv (fun _ => hd)
                exact ⟨l, e₁, e₂⟩
              · -- It is behind the pointer that was replaced.
                have hst : st = .inside := by
                  rcases hsq st (by rw [e]; simp) with rfl | ⟨j, rfl⟩
                  · rfl
                  · exfalso
                    obtain ⟨l, hf, hlv⟩ := hh
                    rw [e, follow_append, hf₂'] at hf
                    exact no_fields (base := loc.base) (k := loc.path) hv₂ j [] t hf hlv
                subst hst
                rw [e] at hh ⊢
                exact behind_copy hI₂.counts hid hft hv₂ hca hcb hne hchanged hh
            · obtain ⟨l, hf, hlv⟩ := hh
              obtain ⟨e₁, e₂⟩ := follow_change hI₂.counts hid hr hft hchanged hf hlv (fun h' => absurd h'.symm hri)
              exact ⟨l, e₁, e₂⟩
          have hnumber : ∀ n, (m₁.alloc o.val).1.loc id ≠ some (.num n) := by
            intro n hn
            rcases follow_split hl with ⟨h₁, h₂⟩ | ⟨q, b, _, _, h₂, h₃, h₄, _⟩
            · obtain ⟨y, hy, hg⟩ := at_ok hv₂
              rw [h₁] at hy; simp only [Mem.content, hn, Option.some.injEq] at hy; subst hy
              cases hpath : loc.path <;> simp [hpath, V.get, V.field] at hg
            · have := holds_bits (m := (m₁.alloc o.val).1) hn (fun _ => rfl) hhere a
              simp [occ] at this
          have hI₀ := changed_inv (m' := m₃) hI₂ hlive (h.bound id hu.1) hk hsp hft hv₂ hchanged howners hcount₃ hsize₃ hpend₃ hfresh₃ hother hsome
            (fun hcc => by
              have := holds_bits hx (h.bits id x (h.bound id hu.1) hcc hx) hholds a
              simp [occ] at this)
            (Weaker.refl _)
            (fun q hq q' hr hfit' hpre => by
              have := contains_of_prefix (p := place) (q := q) (by rw [hroot, hr]) hfit₂ hfit' hpre
              rw [shared_alone hq] at this; cases this)
            (fun _ _ _ => hnumber)
            (fun f hf hr before q t hb hfit' hh => by
              have hsimple : simple (q ++ [Step.field 0]) := (hfit'.append (.field (n := 0) .nil)).simple
              refine stay hid hsimple (fun _ => ?_) hh
              rcases paths_cases hsimple hsp hh hhere with hd | ⟨t', ht⟩ | hp
              · exact .inl hd
              · exfalso
                cases t' with
                | nil => simp at ht; subst ht; have := hhere.unique hh; cases this
                | cons x t' => exact tag_end (fun y hy => hsp y (by rw [← ht]; simp only [List.mem_append]; exact .inr hy)) hh (by rw [ht]; exact hhere)
              · exact .inr hp)
            (fun y r path p₀ q v w huy hmem hfit' hr hv₀ hh => by
              have hno := hfree' y r path huy hmem
              by_cases hri : r = id
              · have hcase : relation p₀ p = .disjoint ∨ ∃ s t, p₀ = p ++ s :: t := by
                  subst hri
                  rcases paths_cases hfit'.simple hsp hv₀ hhere with hd | hpre | hp
                  · exact .inl hd
                  · have := contains_of_prefix (p := ⟨some r, path⟩) (q := place) hroot.symm hfit' hfit₂ hpre
                    rw [hno] at this; cases this
                  · exact .inr hp
                rcases hcase with hd | ⟨st, t, e⟩
                · obtain ⟨l, hf, hlv⟩ := hh
                  obtain ⟨e₁, e₂⟩ := follow_change hI₂.counts hid hr hft hchanged hf hlv fun _ => relation_more q hd
                  exact ⟨l, e₁, e₂⟩
                · subst hri
                  have hst : st = .inside := by
                    rcases hfit'.simple st (by rw [e]; simp) with rfl | ⟨j, rfl⟩
                    · rfl
                    · exfalso
                      obtain ⟨l, hf, hlv⟩ := hv₀
                      rw [e, follow_append, hf₂'] at hf
                      exact no_fields (base := loc.base) (k := loc.path) hv₂ j [] t hf hlv
                  subst hst
                  rw [e, List.append_assoc, List.cons_append] at hh ⊢
                  exact behind_copy hI₂.counts hid hft hv₂ hca hcb hne hchanged hh
              · obtain ⟨l, hf, hlv⟩ := hh
                obtain ⟨e₁, e₂⟩ := follow_change hI₂.counts hid hr hft hchanged hf hlv (fun h' => absurd h'.symm hri)
                exact ⟨l, e₁, e₂⟩)
          have hI₃ : Inv c _ m₃ ((touch c s place .alone).shared place) :=
            ⟨hI₀, hI₂.holesKeep hs hI₀.around fun l hl => changed_lent hchanged hv₂ rfl hl⟩
          have hnewplace : Holds m₃ id p (.ref (m₁.alloc o.val).2) := still_way hI₂.counts hid hft hv₂ hchanged
          have hsole₃ : Sole m₃ id p := by
            refine ⟨⟨_, hnewplace⟩, fun q r b e hb => ?_⟩
            rw [hcount₃]
            rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
            · have : p = q := by simpa using e
              subst this
              have := hnewplace.unique hb; cases this
              simp only [Mem.count]
              show (match (m₁.alloc o.val).1.heap m₁.size with | some o => o.count | none => 0) = 1
              rw [hnew]
            · have e' : p = q ++ .inside :: r' := by
                have e' : p ++ [Step.inside] = (q ++ .inside :: r') ++ [y] := by simpa using e
                exact (List.append_inj' e' rfl).1
              obtain ⟨b', hb'⟩ := on_the_way hf₂' e'
              have hb₃ := hb'
              obtain ⟨l, hlq, hlv⟩ := hb'
              obtain ⟨e₁, e₂⟩ := follow_before hI₂.counts hid hft hchanged hlq hlv e'
              have := (show Holds m₃ id q (.ref b') from ⟨l, e₁, e₂⟩).unique hb; cases this
              exact hway q r' b e' hb₃
          have hfit₃ : Fits m₃.now place.path p := hfit₂.still fun j _ ⟨n, hn⟩ => by
            refine hother j fun hb => ?_
            rcases follow_split hl with ⟨h₁, _⟩ | ⟨_, b, _, h₁, _⟩
            · rw [h₁] at hb; cases hb; exact hnumber n hn
            · rw [h₁] at hb; cases hb
          exact (hI₃.addAlone hroot (h.bound id hu.1) hlive hk hfit₃ hsole₃ hfree').giveUp hs (v := .ref a)

end Mir
