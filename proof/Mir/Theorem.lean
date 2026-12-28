import Mir.Calls

/-!
The result: a program whose functions the checker accepts never does anything wrong with memory, whatever its numbers and conditions are, and
every function gives up everything that it owns.
-/

namespace Mir
open V

variable {c : Ctx} {m : Mem} {s s' : State} {extra : Nat → Nat}

theorem op_sound (h : Inv c extra m s) (hs : Simple c) {o : Op} (hp : o.isSimple = true) (n : Nat → Int) (hc : Mir.op c s o = .ok s') :
    (∀ e, m.op c n o = .error e → e ≠ .memory) ∧ ∀ m', m.op c n o = .ok m' → Inv c extra m' s' := by
  cases o with
  | assign target v => exact assignment_sound h hs hp n hc
  | replace place v => exact replace_sound h hs hp n hc
  | unique place => exact unique_sound h hs n hc
  | release id => exact release_sound h hs n hc

theorem settle_lent (h : m.settle = .ok m') {l : Loc} (hl : m'.at? l = .ok .lent) : m.at? l = .ok .lent := by
  obtain ⟨w, hw, hg⟩ := at_ok hl
  refine at_of ?_ hg
  unfold Mem.settle at h
  split at h
  · cases h; exact hw
  · rename_i a rest _
    split at h
    · cases h
    · rename_i o ho
      obtain ⟨base, k⟩ := l
      cases base with
      | var j => split at h <;> cases h <;> exact hw
      | obj b =>
        by_cases hb : b = a
        · subst hb
          split at h <;> cases h
          · simp [Mem.content, Mem.setObj, Mem.setPending] at hw
          · simpa [Mem.content, Mem.setObj, Mem.setPending, ho] using hw
        · split at h <;> cases h <;> simpa [Mem.content, Mem.setObj, Mem.setPending, hb] using hw

/-- Counting those that were given up changes nothing that the checker knows about. -/
theorem settle_sound (h : Inv c extra m s) (hs : Simple c) : (∀ e, m.settle = .error e → e ≠ .memory) ∧ ∀ m', m.settle = .ok m' → Inv c extra m' s := by
  cases hp : m.pending with
  | nil =>
    simp only [Mem.settle, hp]
    exact ⟨fun e h' => (by cases h'), fun m' h' => by cases h'; exact h⟩
  | cons b rest =>
    obtain ⟨m', h₁, h₂, h₃, h₄, h₅⟩ := settle_effect h.counts hp
    rw [h₁]
    refine ⟨fun e h' => (by cases h'), fun m'' h' => ?_⟩
    cases h'
    -- What has only one owner was not given up.
    have one : ∀ {i q a}, c.isRoot i → Holds m i q (.ref a) → m.count a = 1 → m'.count a = 1 := by
      intro i q a hi hb hone
      have : a ≠ b := by
        rintro rfl
        obtain ⟨l, hf, hv⟩ := hb
        obtain ⟨w, hw, hg⟩ := at_ok hv
        have h₆ := ownersOf_le' (root_of_follow h.counts hi hf hv) hw a
        have h₇ : 1 ≤ occ a w := by have := occ_get hg a; simpa [occ] using this
        have h₈ := h.counts.count a
        have h₉ : 1 ≤ m.pending.count a := by rw [hp]; simp
        omega
      rw [h₅ a this]; exact hone
    have around : Around c m' := by
      refine h.around.keep (fun i _ => by rw [h₃]) (fun r p v _ hr => h₄ r p v hr) fun i p hi hq q r a _ hb hone => ?_
      exact one (h.known (.inr ⟨hi, hq⟩)).1 hb hone
    refine ⟨⟨h₂, h.bound, fun id hl hk => by rw [h₃]; exact h.owned id hl hk, fun id hl hk => by rw [h₃]; exact h.pointers id hl hk, fun id hb ho hl => by rw [h₃]; exact h.dead id hb ho hl,
      fun id v hl hc hv => h.bits id v hl hc (by rw [← h₃]; exact hv), ?_, around, ?_,
      h.casesKeep (fun _ h => h) (fun _ h => h) (fun _ _ _ _ => by rw [h₃]) (fun _ _ _ => by rw [h₃]) fun _ _ _ _ _ _ hfrom => h₄ _ _ _ hfrom.root⟩,
      h.holesKeep hs around fun _ => settle_lent h₁⟩
    · intro id hu hk
      obtain ⟨v, hv, hc⟩ := h.borrowed id hu hk
      refine ⟨v, by rw [h₃]; exact hv, ?_⟩
      cases hc with
      | bits h0 => exact .bits h0
      | lent r p e₁ e₂ e₃ => exact .lent r p e₁ e₂ (h₄ _ _ _ e₁ e₃)
      | place r path p e₁ e₂ e₃ e₄ e₅ e₆ => exact .place r path p e₁ e₂ e₃ e₄ (h₄ _ _ _ (Ctx.isRoot_own e₂ e₃) e₅) e₆
      | left r p e₁ e₂ e₃ e₄ e₅ e₆ => exact .left r p e₁ e₂ e₃ e₄ e₅ (h₄ _ _ _ (Ctx.isRoot_own e₁ (by rw [e₂]; nofun)) e₆)
    · intro q hq
      obtain ⟨i, p, hi, e₁, e₂, e₃, hsole⟩ := h.alone q hq
      have hr := Ctx.isRoot_own e₁ e₂
      exact ⟨i, p, hi, e₁, e₂, e₃.still fun _ _ _ => by rw [h₃], hsole.keep fun q₁ r a _ hb hone => ⟨h₄ _ _ _ hr hb, one hr hb hone⟩⟩

theorem leaveOut_spec {id : Nat} (hk : (c.var id).kind ≠ .owned) :
    (∀ x, x ∈ (leaveOut c s id).live ↔ x ∈ s.live ∧ x ≠ id) ∧ (leaveOut c s id).stale = s.stale ∧
      (∀ p ∈ (leaveOut c s id).alone, p ∈ s.alone ∧ p.root ≠ some id) ∧
      ∀ x k r p, x ≠ id → r ≠ id → (x, ⟨k, ⟨some r, p⟩⟩) ∈ s.loans → (x, ⟨k, ⟨some r, p⟩⟩) ∈ (leaveOut c s id).loans := by
  refine ⟨fun x => by simp [leaveOut, State.forget], rfl, fun p h => ⟨of_filter h, fun hr => ?_⟩, fun x k r p hx hr h => ?_⟩
  · have := (List.mem_filter.mp h).2
    simp [Place.mentions, hr] at this
  simp only [leaveOut, if_neg hk]
  refine List.mem_flatMap.mpr ⟨(x, ⟨k, ⟨some r, p⟩⟩), List.mem_filter.mpr ⟨h, by simpa using hx⟩, ?_⟩
  simp [hr]

/-- Leaving out variables that own nothing. -/
theorem Inv.leaveOut (h : Inv c extra m s) (_ : Simple c) {id : Nat} (hk : (c.var id).kind ≠ .owned) : Inv c extra m (leaveOut c s id) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := leaveOut_spec (s := s) hk
  have usable : ∀ x, Usable (Mir.leaveOut c s id) x → Usable s x ∧ x ≠ id := by
    rintro x ⟨hx, hst⟩
    exact ⟨⟨((h₁ x).mp hx).1, by rw [h₂] at hst; exact hst⟩, ((h₁ x).mp hx).2⟩
  refine ⟨⟨h.counts, fun x hx => h.bound x ((h₁ x).mp hx).1, fun x hx => h.owned x ((h₁ x).mp hx).1, h.pointers, fun x hb ho hx => ?_, h.bits, ?_, h.around, fun p hp => h.alone p (h₃ p hp).1,
    fun f hf x hr hu => h.cases f (of_filter hf) x hr (usable x hu).1⟩, h.holes⟩
  · refine h.dead x hb ho fun hxs => hx ((h₁ x).mpr ⟨hxs, ?_⟩)
    rintro rfl; rw [not_owner hk] at ho; cases ho
  · intro x hu hkx
    obtain ⟨hu', hne⟩ := usable x hu
    obtain ⟨v, hv, hc⟩ := h.borrowed x hu' hkx
    refine ⟨v, hv, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p e₁ e₂ e₃ => exact .lent r p e₁ e₂ e₃
    | place r path p e₁ e₂ e₃ e₄ e₅ e₆ =>
      by_cases hr : r = id
      · subst hr
        have hp : (c.var r).kind = .pointer := by cases hkr : (c.var r).kind <;> simp_all
        exact .left r p e₂ hp (fun h => ((h₁ r).mp h).2 rfl) (fun q hq => (h₃ q hq).2) e₄.simple e₅
      · exact .place r path p (h₄ x _ r path hne hr e₁) e₂ e₃ e₄ e₅ fun q hq => e₆ q (h₃ q hq).1
    | left r p e₁ e₂ e₃ e₄ e₅ e₆ => exact .left r p e₁ e₂ (fun h => e₃ ((h₁ r).mp h).1) (fun q hq => e₄ q (h₃ q hq).1) e₅ e₆

/-- The state at the start of a block is true as well, if the checker says that it is enough. -/
theorem enough_sound {known needed : State} (h : Inv c extra m known) (hs : Simple c) (hc : enough c known needed = .ok ()) :
    Inv c extra m needed := by
  simp only [enough] at hc
  -- First, some variables are left out.
  have hfold : ∀ (l : List Nat) (s : State), (∀ x ∈ l, (c.var x).kind ≠ .owned) → Inv c extra m s → Inv c extra m (l.foldl (Mir.leaveOut c) s) := by
    intro l
    induction l with
    | nil => intro s _ h; exact h
    | cons x l ih => intro s hl h; exact ih _ (fun y hy => hl y (by simp [hy])) (h.leaveOut hs (hl x (by simp)))
  have h' := hfold (known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id) known (by
    intro x hx
    have := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1) h
  generalize ((known.live.filter fun id => (c.var id).kind ≠ .owned && !needed.live.contains id).foldl (Mir.leaveOut c) known) = k at hc h'
  obtain ⟨_, h₁, hc⟩ := ok_bind hc
  obtain ⟨_, h₂, hc⟩ := ok_bind hc
  obtain ⟨_, _, hc⟩ := ok_bind hc
  obtain ⟨_, h₃, hc⟩ := ok_bind hc
  obtain ⟨_, h₄, hc⟩ := ok_bind hc
  obtain ⟨_, h₅, h₆⟩ := ok_bind hc
  have h₁ : ∀ x ∈ needed.live, x ∈ k.live := fun x hx => by simpa using ok_unless (ok_forAll h₁ x hx)
  have h₂ : ∀ x ∈ needed.live, x ∉ needed.stale → x ∉ k.stale := fun x hx hn => by
    have := ok_unless (ok_forAll h₂ x hx); simpa [hn] using this
  have h₃ : ∀ l ∈ k.loans, l.1 ∈ needed.live → l ∈ needed.loans := fun l hl hx => by
    have := ok_unless (ok_forAll h₃ l hl); simpa [hx] using this
  have h₄ : ∀ x ∈ k.live, c.isOwner x = true → x ∈ needed.live := fun x hx ho => by
    have := ok_unless (ok_forAll h₄ x hx); simpa [ho] using this
  have h₅ : ∀ p ∈ needed.alone, p ∈ k.alone := fun p hp => by simpa using ok_unless (ok_forAll h₅ p hp)
  have hu : ∀ x, Usable needed x → Usable k x := fun x hu => ⟨h₁ x hu.1, h₂ x hu.1 hu.2⟩
  have hI := h'.weaken (s' := { needed with cases := [] }) ⟨h₁, fun x ho hx => h₄ x hx ho, hu, fun x l hu hl => h₃ (x, l) hl hu.1, h₅, fun _ h => by simp at h⟩
  refine ⟨⟨hI.counts, hI.bound, hI.owned, hI.pointers, hI.dead, hI.bits, fun x hx hk => ?_, hI.around, hI.alone, fun f hf x hr hx => ?_⟩, hI.holes⟩
  · obtain ⟨v, hv, hc⟩ := hI.borrowed x hx hk
    refine ⟨v, hv, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p e₁ e₂ e₃ => exact .lent r p e₁ e₂ e₃
    | place r path p e₁ e₂ e₃ e₄ e₅ e₆ => exact .place r path p e₁ e₂ e₃ e₄ e₅ e₆
    | left r p e₁ e₂ e₃ e₄ e₅ e₆ => exact .left r p e₁ e₂ e₃ e₄ e₅ e₆
  · -- What is known about the case is enough, or the value cannot be there.
    have facts : ∀ f ∈ k.cases, f.1.root = some x → CaseOk c m x f.1.path f.2 := fun f hf hr => h'.cases f hf x hr (hu x hx)
    have := ok_unless (ok_forAll h₆ f hf)
    obtain ⟨⟨root, path⟩, cases₀⟩ := f
    dsimp only at hr this ⊢
    subst hr
    rcases Bool.or_eq_true _ _ ▸ this with h₇ | h₇
    · cases hl : k.cases.lookup ⟨some x, path⟩ with
      | none => rw [hl] at h₇; cases h₇
      | some found =>
        rw [hl] at h₇
        have hall : ∀ y ∈ found, y ∈ cases₀ := by simpa using h₇
        cases facts _ (mem_of_lookup hl) rfl with
        | here e₁ e₂ e₃ e₄ e₅ => exact .here e₁ e₂ e₃ (hall _ e₄) e₅
        | elsewhere e₀ e₁ e₂ e₃ e₄ e₅ => exact .elsewhere e₀ e₁ e₂ e₃ e₄ e₅
    · obtain ⟨_, _, _, _, _, _, _, e₀, e₁, e₂, e₃, e₄, e₅⟩ := excluded_wrong facts h₇
      exact .elsewhere e₀ e₁ e₂ e₃ e₄ e₅

/-- What is known after a `switch`. -/
theorem switch_sound (h : Inv c extra m s) (hs : Simple c) {yes no : Nat} {place : Place} {cases₀ : List Nat} {last : Option Op} {next : List (Nat × State)}
    (hc : ending c s last (.switch yes no place cases₀) = .ok next) :
    (∀ e, m.caseAt c place = .error e → e ≠ .memory) ∧ ∀ found, m.caseAt c place = .ok found →
      ∃ s₂, Inv c extra m s₂ ∧ (if cases₀.contains found then yes else no, s₂) ∈ next := by
  simp only [ending] at hc
  obtain ⟨ty, h₁, h₂⟩ := ok_bind hc
  obtain ⟨id, known, hroot, hu, hw⟩ := read_ok h₁
  obtain ⟨w, hw₁, ho⟩ := h.fine hu
  obtain ⟨he, hok⟩ := go_sound h hu ⟨w, hw₁, ho⟩ (hs.free id place.path) hw
  have hty := walk_type hw
  split at h₂
  · rename_i tag all hshape
    rw [hroot, Option.getD_some, hw] at h₂
    have h₂ := ok_pure h₂
    simp only [Mem.caseAt, locate_ok hroot, bind, Except.bind]
    cases hg : m.go c false ⟨.var id, []⟩ (c.var id).ty place.path with
    | error e => exact ⟨fun e' h' => (by cases h'; exact he e hg), fun _ h' => by cases h'⟩
    | ok loc =>
      have hplace : placeType c place = some ty := by simp [placeType, hroot, hty]
      simp only [hplace]
      constructor
      · intro e h'
        obtain ⟨p, hfit, hfollow⟩ := go_ok hg
        obtain ⟨huerr, huok⟩ := use_sound h hu (hs.free id place.path) hfit.any hfollow (hok loc hg)
        simp only [Mem.tag, Mem.use, bind, Except.bind] at h' huerr huok
        cases hv : m.at? loc with
        | error e' => rw [hv] at h' huerr; cases h'; exact huerr _ rfl
        | ok v =>
          rw [hv] at h' huerr
          dsimp only at h' huerr
          cases v with
          | lent => exact absurd rfl (huerr .memory (by simp [whole]; rfl))
          | num | tag | code | ref | nil | cons =>
            dsimp only at h'
            split at h'
            · split at h' <;> cases h'; nofun
            · cases h'; nofun
      · intro found hf
        obtain ⟨t, h₃, h₄⟩ := tag_is hg hf
        have facts : ∀ f ∈ s.cases, f.1.root = some id → CaseOk c m id f.1.path f.2 := fun f hf hr => h.cases f hf id hr hu
        have hin : found ∈ known.getD (List.range all.length) := by
          cases known with
          | some ks => exact known_sound facts hw hg h₃ h₄
          | none =>
            obtain ⟨_, _, _, e₁, e₂, _⟩ := caseOf_spec h₄
            rw [hshape] at e₁; cases e₁
            by_cases hlt : found < all.length
            · simpa using hlt
            · rw [List.getElem?_eq_none (by omega)] at e₂; cases e₂
        have learn : ∀ possible, found ∈ possible → Inv c extra m { s with cases := (place, possible) :: s.cases.filter (·.1 ≠ place) } := by
          intro possible hp
          refine ⟨⟨h.counts, h.bound, h.owned, h.pointers, h.dead, h.bits, fun x hx hk => ?_, h.around, h.alone, fun f hf x hr hx => ?_⟩, h.holes⟩
          · obtain ⟨v, hv, hc⟩ := h.borrowed x hx hk
            refine ⟨v, hv, ?_⟩
            cases hc with
            | bits h0 => exact .bits h0
            | lent r p e₁ e₂ e₃ => exact .lent r p e₁ e₂ e₃
            | place r path p e₁ e₂ e₃ e₄ e₅ e₆ => exact .place r path p e₁ e₂ e₃ e₄ e₅ e₆
            | left r p e₁ e₂ e₃ e₄ e₅ e₆ => exact .left r p e₁ e₂ e₃ e₄ e₅ e₆
          · rcases List.mem_cons.mp hf with rfl | hf
            · rw [hroot] at hr; cases hr
              exact .here hty h₃ h₄ hp (go_seen hg)
            · exact h.cases f (of_filter hf) x hr hx
        subst h₂
        by_cases hcon : cases₀.contains found = true
        · refine ⟨_, learn _ (List.mem_filter.mpr ⟨hin, hcon⟩), ?_⟩
          rw [if_pos hcon]; simp
        · refine ⟨_, learn ((known.getD (List.range all.length)).filter (!cases₀.contains ·)) (List.mem_filter.mpr ⟨hin, by simp only [Bool.not_eq_true] at hcon; rw [hcon]; rfl⟩), ?_⟩
          rw [if_neg hcon]; simp
  · cases h₂

/-- What contradicts itself is never true. -/
theorem no_contradiction (h : Inv c extra m s) : (s.cases.any fun (place, cases) => cases.isEmpty && (Mir.read c s place).isOk) = false := by
  cases hany : s.cases.any fun (place, cases) => cases.isEmpty && (Mir.read c s place).isOk with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨⟨place, cases₀⟩, hf, h₁⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h₁
    obtain ⟨rfl, h₂⟩ := h₁
    cases hr : Mir.read c s place with
    | error e => rw [hr] at h₂; cases h₂
    | ok ty =>
      obtain ⟨id, known, hroot, hu, hw⟩ := read_ok hr
      have facts : ∀ f ∈ s.cases, f.1.root = some id → CaseOk c m id f.1.path f.2 := fun f hf hr => h.cases f hf id hr hu
      cases facts _ hf hroot with
      | here _ _ _ h₄ _ => cases h₄
      | elsewhere e₀ e₁ e₂ e₃ e₄ e₅ => exact never_in_wrong facts hw ⟨_, _, _, _, _, _, _, e₀, e₁, e₂, e₃, e₄, e₅⟩

/-! ## Requests -/

/-- The result of somebody else becomes the value of a variable. -/
theorem finish_sound {v : V} (h : Inv c (fun a => extra a + occ a v) m s) (hs : Simple c) (hwhole : v.whole = true) {target : Nat} (hb : target < c.width)
    (hfree : c.isOwner target = true → target ∉ s.live) (hk : (c.var target).kind = .owned ∨ (c.var target).kind = .borrowed ∧ c.counted (c.var target).ty = false) :
    (∀ e, m.store c target v = .error e → e ≠ .memory) ∧ ∀ m', m.store c target v = .ok m' → Inv c extra m' (assigned c s target []) := by
  obtain ⟨h₁, h₂⟩ := store_ok (v := v) fun ho => h.dead target hb ho (hfree ho)
  refine ⟨h₁, fun m' hm => ?_⟩
  obtain ⟨rfl, hbits⟩ := h₂ m' hm
  rcases hk with hk | ⟨hk, hc⟩
  · exact assign_sound h hs hb (by rw [hk]; nofun) hwhole hfree (fun a => by simp [hk]) hbits fun h' => by rw [hk] at h'; cases h'
  · exact assign_sound h hs hb (by rw [hk]; nofun) hwhole hfree (fun a => by simp [hk, hbits hc a]) hbits fun _ => .bits (hbits hc)

/-- When everything is back, a function goes on as if it had never lent anything. -/
theorem Inv.done (h : Inv (c.lending []) extra m s) : Inv c extra m s :=
  ⟨h.toInv₀.owning c.own, fun l hl => by
    obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := h.holes l hl
    exact ⟨r, p, hh.imp (fun h' => by have h' : (⟨r, p⟩ : Home) ∈ ([] : List Home) := h'; simp at h') fun h => h, h₁, h₂, h₃⟩⟩

theorem Inv.nothing (h : Inv c extra m s) (hs : Simple c) : Inv (c.lending []) extra m s :=
  ⟨h.toInv₀.owning _, fun l hl => by
    obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := h.holes l hl
    exact ⟨r, p, hh.imp (fun h' => absurd h' (hs.none r p)) fun h => h, h₁, h₂, h₃⟩⟩

/-- After a call, what was lent comes back, and there is a result. -/
theorem resume_sound (hs : Simple c) {v : V} {homes : List (Option Home)} {back : List (Option V)} {out : List (Place × Home)} (hout : out.map (·.2) = homes.filterMap id)
    (h : Inv (c.lending (out.map (·.2))) (fun a => extra a + occ a v + (backOwners a homes back).sum) m s) (hthere : ∀ d ∈ out, There c m s d.1 d.2)
    (hpairs : (out.map (·.1)).Pairwise fun a b => a.overlaps b = false)
    (hback : ∀ (i : Nat) home, homes[i]? = some (some home) → ∃ v, back[i]? = some (some v) ∧ v.whole = true) (hwhole : v.whole = true) {target : Nat}
    (hb : target < c.width) (hfree : c.isOwner target = true → target ∉ s.live) (hk : (c.var target).kind = .owned) :
    (∀ e, m.resume c homes back target v = .error e → e ≠ .memory) ∧ ∀ m', m.resume c homes back target v = .ok m' → Inv c extra m' (assigned c s target []) := by
  obtain ⟨he, hok⟩ := fill_sound (extra := fun a => extra a + occ a v) hout h hthere hpairs hback
  simp only [Mem.resume, bind, Except.bind]
  cases hf : m.fill c homes back with
  | error e => exact ⟨fun e' h' => (by cases h'; exact he e hf), fun _ h' => by cases h'⟩
  | ok m₁ => exact finish_sound ((hok m₁ hf).1.done) hs hwhole hb hfree (.inl hk)

theorem assign_checked {target : Nat} {v : Value} (hc : Mir.op c s (.assign target v) = .ok s') : ∃ s₁ loans, Mir.value c s target v = .ok (s₁, loans) ∧
    target < c.width ∧ (c.isOwner target = true → target ∉ s₁.live) ∧ s' = assigned c s₁ target loans := by
  simp only [Mir.op] at hc
  obtain ⟨_, hb, h₁⟩ := ok_bind hc
  obtain ⟨⟨s₁, loans⟩, hv, h₂⟩ := ok_bind h₁
  obtain ⟨hfree, h₃⟩ := ok_if h₂
  obtain ⟨_, h₄⟩ := ok_if h₃
  obtain ⟨_, h₅⟩ := ok_if h₄
  exact ⟨s₁, loans, hv, by simpa using ok_unless hb, fun h' => by simpa [h'] using hfree, (ok_pure h₅).symm⟩

theorem call_checked {target : Nat} {symbol : String} {args : List Arg}
    (hc : Mir.op c s (.assign target (.call (.func symbol) args)) = .ok s') (hkind : (c.var target).kind ≠ .pointer) :
    ∃ signature s₁ changed read, c.signatures symbol = some signature ∧ Mir.arguments c s args signature.params = .ok (s₁, changed, read) ∧
      Mir.apart c s₁ changed read = .ok () ∧ (c.var target).kind = .owned ∧ signature.givesMut = false ∧ target < c.width ∧
      (c.isOwner target = true → target ∉ s₁.live) ∧ s' = assigned c s₁ target [] ∧ ((c.captures symbol).getD []).isEmpty = true := by
  obtain ⟨s₂, loans, hv, hb, hfree, hs'⟩ := assign_checked hc
  have : ∃ signature, c.signatures symbol = some signature := by
    cases h : c.signatures symbol with
    | some signature => exact ⟨signature, rfl⟩
    | none => unfold Mir.value at hv; simp only [h] at hv; obtain ⟨_, _, hv⟩ := ok_bind hv; obtain ⟨_, h', _⟩ := ok_bind hv; cases h'
  obtain ⟨signature, hsig⟩ := this
  unfold Mir.value at hv
  simp only [hsig] at hv
  obtain ⟨_, hcaptures, hv⟩ := ok_bind hv
  obtain ⟨_, h₁, h₂⟩ := ok_bind hv
  have := ok_pure h₁; subst this
  obtain ⟨⟨s₁, changed, read⟩, h₃, h₄⟩ := ok_bind h₂
  obtain ⟨_, h₅, h₆⟩ := ok_bind h₄
  obtain ⟨_, _, h₇⟩ := ok_bind h₆
  obtain ⟨_, h₈, h₉⟩ := ok_bind h₇
  obtain ⟨_, _, h₁₀⟩ := ok_bind h₉
  have h₁₁ := ok_pure h₁₀
  have h₈ := ok_unless h₈
  have hk : (c.var target).kind = .owned := by cases hk : (c.var target).kind <;> simp_all
  · have hg : signature.givesMut = false := by simpa [hk] using h₈
    simp only [hg, Bool.false_eq_true, if_false, Prod.mk.injEq] at h₁₁
    obtain ⟨rfl, rfl⟩ := h₁₁
    exact ⟨signature, s₁, changed, read, hsig, h₃, h₅, hk, hg, hb, hfree, hs', ok_unless hcaptures⟩

theorem apply_checked {target : Nat} {place : Place} {args : List Arg}
    (hc : Mir.op c s (.assign target (.call (.value place) args)) = .ok s') (hkind : (c.var target).kind ≠ .pointer) :
    ∃ (ty : Nat) (signature : Signature) (s₁ : State) (changed read : List Place), Mir.read c s place = .ok ty ∧
      Mir.arguments c ((touch c s place .read).shared place) args signature.params = .ok (s₁, changed, read) ∧
      Mir.apart c s₁ changed (place :: read) = .ok () ∧ (c.var target).kind = .owned ∧ target < c.width ∧
      (c.isOwner target = true → target ∉ s₁.live) ∧ s' = assigned c s₁ target [] := by
  obtain ⟨s₂, loans, hv, hb, hfree, hs'⟩ := assign_checked hc
  unfold Mir.value at hv
  simp only at hv
  obtain ⟨_, _, hv⟩ := ok_bind hv
  obtain ⟨ty, hr, hv⟩ := ok_bind hv
  have : ∃ signature : Signature, (pure signature >>= fun signature : Signature => do
      let (s, changed, read) ← Mir.arguments c ((touch c s place .read).shared place) args signature.params
      Mir.apart c s changed (place :: read)
      c.expect signature.result (c.var target).ty
      unless' (signature.givesMut = ((c.var target).kind = .pointer) && (c.var target).kind ≠ .borrowed) "this is the wrong kind of result"
      unless' (!signature.givesMut || !changed.isEmpty) "the pointer comes from nowhere"
      return (s, if signature.givesMut then changed.map (⟨.at, ·⟩) else []) : Checked (State × Loans)) = .ok (s₂, loans) := by
    split at hv
    · rename_i found _; exact ⟨found, hv⟩
    · obtain ⟨_, h', _⟩ := ok_bind hv; cases h'
  obtain ⟨signature, hv⟩ := this
  obtain ⟨_, h₁, h₂⟩ := ok_bind hv
  have := ok_pure h₁; subst this
  obtain ⟨⟨s₁, changed, read⟩, h₃, h₄⟩ := ok_bind h₂
  obtain ⟨_, h₅, h₆⟩ := ok_bind h₄
  obtain ⟨_, _, h₇⟩ := ok_bind h₆
  obtain ⟨_, h₈, h₉⟩ := ok_bind h₇
  obtain ⟨_, _, h₁₀⟩ := ok_bind h₉
  have h₁₁ := ok_pure h₁₀
  have h₈ := ok_unless h₈
  have hk : (c.var target).kind = .owned := by cases hk : (c.var target).kind <;> simp_all
  · have hg : signature.givesMut = false := by simpa [hk] using h₈
    simp only [hg, Bool.false_eq_true, if_false, Prod.mk.injEq] at h₁₁
    obtain ⟨rfl, rfl⟩ := h₁₁
    exact ⟨ty, signature, s₁, changed, read, hr, h₃, h₅, hk, hb, hfree, hs'⟩

theorem panic_checked {target : Nat} {args : List Arg} (hc : Mir.op c s (.assign target (.call .panic args)) = .ok s') :
    ∃ params s₁ changed read, Mir.arguments c s args params = .ok (s₁, changed, read) ∧ Mir.apart c s₁ changed read = .ok () := by
  obtain ⟨s₂, loans, hv, _⟩ := assign_checked hc
  unfold Mir.value at hv
  have : ∃ signature : Signature, ∃ more : _ → Checked _, (Mir.arguments c s args signature.params >>= fun r => Mir.apart c r.1 r.2.1 r.2.2 >>= fun _ => more r) =
      .ok (s₂, loans) := by
    cases h : c.signatures "-prelude:panic" with
    | some signature => simp only [h] at hv; obtain ⟨_, _, hv⟩ := ok_bind hv; obtain ⟨_, _, h₂⟩ := ok_bind hv; exact ⟨_, _, h₂⟩
    | none => simp only [h] at hv; obtain ⟨_, _, hv⟩ := ok_bind hv; obtain ⟨_, _, h₂⟩ := ok_bind hv; exact ⟨_, _, h₂⟩
  obtain ⟨signature, _, h₂⟩ := this
  obtain ⟨⟨s₁, changed, read⟩, h₃, h₄⟩ := ok_bind h₂
  obtain ⟨_, h₅, _⟩ := ok_bind h₄
  exact ⟨_, _, _, _, h₃, h₅⟩

theorem constant_checked {target : Nat} {symbol : String} (hc : Mir.op c s (.assign target (.constant symbol)) = .ok s') :
    ((c.var target).kind = .owned ∨ (c.var target).kind = .borrowed ∧ c.counted (c.var target).ty = false) ∧ target < c.width ∧
      (c.isOwner target = true → target ∉ s.live) ∧ s' = assigned c s target [] := by
  obtain ⟨s₂, loans, hv, hb, hfree, hs'⟩ := assign_checked hc
  simp only [Mir.value] at hv
  obtain ⟨_, h₁, h₂⟩ := ok_bind hv
  have h₁ := ok_unless h₁
  split at h₂
  · obtain ⟨_, _, h₃⟩ := ok_bind h₂
    obtain ⟨_, _, h₄⟩ := ok_bind h₃
    have := ok_pure h₄
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨by simpa using h₁, hb, hfree, hs'⟩
  · cases h₂

/-! ## Whole programs -/

variable {p : Program}

/-- A function that runs, with its callers. -/
abbrev Program.ctx (p : Program) (f : Function) (o : Outer) : Ctx := ⟨p.context f, o, fun _ _ => False⟩

theorem simple_ctx (f : Function) (o : Outer) : Simple (p.ctx f o) := ⟨fun _ _ h => h⟩

/-- The checker accepts what is left of a block. -/
def Runs (f : Context) (s : State) (ops : List Op) (last : End) : Prop :=
  ∃ s' lastOp next, Mir.ops f s ops = .ok s' ∧ ending f s' lastOp last = .ok next ∧
    -- Nothing comes after a `panic`.
    (∀ target args, lastOp = some (.assign target (.call .panic args)) → ops ≠ []) ∧ (∀ o, ops.getLast? = some o → lastOp = some o) ∧
    (∀ t ∈ next, ∃ b, f.function.blocks[t.1]? = some b ∧ enough f t.2 b.entry = .ok ()) ∧ (∀ o ∈ ops, o.isCovered = true ∧ o.keepsPointers f.function = true) ∧ last.isSimple = true

/-- What is known about the functions that wait. Each knew something before it called another one, and that stays true. The last one has called `g`. -/
inductive Waiting (p : Program) : Outer → Function → List Frame → Prop where
  | nil {o g} : o.count = 0 → (∀ i q, ¬ o.alone i q) → g.signature.params = [] → Waiting p o g []
  | cons {o symbol s m given' g} {f : Frame} {fs} {out : List (Place × Home)} : Waiting p o f.function fs → p.functions symbol = some f.function →
      Inv ((p.ctx f.function o).lending (out.map (·.2))) given' m s → (∀ d ∈ out, There (p.ctx f.function o) m s d.1 d.2) →
      out.map (·.2) = f.homes.filterMap id → (out.map (·.1)).Pairwise (fun a b => a.overlaps b = false) → Homes (p.context g) f.homes →
      f.target < (p.context f.function).width →
      ((p.context f.function).isOwner f.target = true → f.target ∉ s.live) → ((p.context f.function).var f.target).kind = .owned →
      Runs (p.context f.function) (assigned (p.context f.function) s f.target []) f.ops f.last →
      Waiting p (Ctx.outside ((p.ctx f.function o).lending (out.map (·.2))) s m) g (f :: fs)

/-- What is true about a program while it runs. -/
structure Fine' (p : Program) (extra : Nat → Nat) (k : Config) (o : Outer) (s : State) : Prop where
  known : ∃ symbol, p.functions symbol = some k.function
  inv : Inv (p.ctx k.function o) extra k.mem s
  waiting : Waiting p o k.function k.callers
  state : k.isDone = false ∧ Runs (p.context k.function) s k.ops k.last ∨
    k.isDone = true ∧ k.callers = [] ∧ k.ops = [] ∧ k.last = .return ∧ k.function.result ∈ s.live ∧
      ∀ id ∈ s.live, id = k.function.result ∨ (p.context k.function).isOwner id = false

theorem Program.Accepted.good (hp : p.Accepted) {symbol : String} {f : Function} (hf : p.functions symbol = some f) :
    Good (p.context f) ∧ f.signature.givesMut = false ∧ ∀ b ∈ f.blocks, (∀ o ∈ b.ops, o.isCovered = true ∧ o.keepsPointers f = true) ∧ b.end.isSimple = true := by
  have h := hp.covered symbol f hf
  simp only [Function.isCovered, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, _⟩, h₁⟩, h₂⟩ := h
  have hfits : (p.context f).function.fits = true := by
    have := hp.check symbol f hf
    unfold Mir.check at this
    split at this
    · cases this
    · obtain ⟨_, h, _⟩ := ok_bind this; exact ok_unless h
  have pointers : ∀ id, id < (p.context f).width → ((p.context f).var id).kind = .pointer → id < f.signature.params.length := by
    intro id hid hk
    have hid : id < f.locals.length := hid
    by_cases hlt : id < f.signature.params.length
    · exact hlt
    · exfalso
      refine h₁ (f.locals[id]) (List.mem_iff_getElem?.mpr ⟨id - f.signature.params.length, ?_⟩) ?_
      · rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega)]; simp [hid]
      · simpa [Context.var, Program.context, List.getD_eq_getElem?_getD, hid] using hk
  refine ⟨⟨hfits, pointers, ?_, fun id => hp.empty _⟩, hg, h₂⟩
  simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfits
  refine ⟨hfits.1.1.2, fun id hid => ?_⟩
  obtain ⟨⟨a₁, a₂⟩, a₃⟩ := hfits.1.2 id hid
  refine ⟨a₁, a₂, ?_⟩
  cases hk : ((p.context f).var id).kind with
  | borrowed => rfl
  | owned => exact absurd hk a₃
  | pointer => exact absurd (pointers id a₂ hk) (Nat.not_lt.mpr a₁)

theorem check_spec {f : Context} (h : Mir.check f = .ok ()) : ∃ first rest, f.function.blocks = first :: rest ∧ enough f (start f) first.entry = .ok () ∧
    forAll (fun (b, n) => (block f b).mapError (s!"block {n}: " ++ ·)) f.function.blocks.zipIdx = .ok () := by
  unfold Mir.check at h
  split at h
  · cases h
  · rename_i first rest hb
    obtain ⟨_, _, h⟩ := ok_bind h
    obtain ⟨_, h₁, h₂⟩ := ok_bind h
    exact ⟨first, rest, hb, ok_mapError h₁, h₂⟩

theorem check_blocks {f : Context} (h : Mir.check f = .ok ()) : ∀ b ∈ f.function.blocks, Mir.block f b = .ok () := by
  obtain ⟨_, _, _, _, h⟩ := check_spec h
  intro b hb
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hb
  exact ok_mapError (ok_forAll h (f.function.blocks[n], n) (by simp [List.mem_zipIdx_iff_getElem?, hn]))

/-- The checker has accepted each block. -/
theorem Program.Accepted.runs (hp : p.Accepted) {symbol : String} {f : Function} (hf : p.functions symbol = some f) {b : Block} (hb : b ∈ f.blocks) :
    Runs (p.context f) b.entry b.ops b.end := by
  have hblock := check_blocks (hp.check symbol f hf) b hb
  unfold Mir.block at hblock
  obtain ⟨s', h₁, h₂⟩ := ok_bind hblock
  obtain ⟨next, h₃, h₄⟩ := ok_bind h₂
  obtain ⟨_, _, hs⟩ := hp.good hf
  refine ⟨s', b.ops.getLast?, next, h₁, h₃, fun _ _ h h' => (by rw [h'] at h; cases h), fun _ h => h, fun t ht => ?_, (hs b hb).1, (hs b hb).2⟩
  have := ok_forAll h₄ t ht
  cases hbt : (p.context f).function.blocks[t.1]? with
  | none => simp only [hbt] at this; cases this
  | some b' => simp only [hbt] at this; exact ⟨b', rfl, ok_mapError this⟩

theorem Waiting.owns {o : Outer} {g : Function} {fs : List Frame} (h : Waiting p o g fs) : ∀ i, Mir.owns (fs.map (·.function)) i = true ↔ i < o.count ∧ o.root i = true := by
  induction h with
  | nil h => intro i; simp [Mir.owns, h]
  | @cons o symbol s m given' g f fs out _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro i
    have hroot : (p.ctx f.function o).isRoot i ↔ Mir.owns (f.function :: fs.map (·.function)) i = true := by
      unfold Ctx.isRoot Mir.owns
      by_cases hi : i < f.function.locals.length
      · rw [if_pos hi, if_pos (show i < (p.context f.function).width from hi)]; simp [Context.var, Program.context]
      · rw [if_neg hi, if_neg (show ¬ i < (p.context f.function).width from hi), ih]
        show _ ∧ _ ↔ i - (p.context f.function).width < _ ∧ _
        constructor
        · rintro ⟨h₁, h₂⟩; exact ⟨by have : ¬ i < (p.context f.function).width := hi; have h₁ : i < (p.context f.function).width + o.count := h₁; omega, h₂⟩
        · rintro ⟨h₁, h₂⟩; exact ⟨by have : ¬ i < (p.context f.function).width := hi; show i < (p.context f.function).width + o.count; omega, h₂⟩
    simp only [List.map_cons]
    rw [← hroot]
    simp only [Ctx.outside, decide_eq_true_eq]
    exact ⟨fun h => ⟨Ctx.isRoot_lt h, h⟩, fun h => h.2⟩

theorem Fine'.owns {k : Config} {o : Outer} {s : State} (h : Fine' p extra k o s) : ∀ i, k.owns i = true ↔ (p.ctx k.function o).isRoot i := by
  intro i
  unfold Config.owns Ctx.isRoot
  simp only [Mir.owns]
  by_cases hi : i < k.function.locals.length
  · rw [if_pos hi, if_pos (show i < (p.context k.function).width from hi)]; simp [Context.var, Program.context]
  · rw [if_neg hi, if_neg (show ¬ i < (p.context k.function).width from hi), h.waiting.owns]
    show i - (p.context k.function).width < _ ∧ _ ↔ _ ∧ _
    constructor
    · rintro ⟨h₁, h₂⟩; exact ⟨by have : ¬ i < (p.context k.function).width := hi; show i < _ + o.count; omega, h₂⟩
    · rintro ⟨h₁, h₂⟩; exact ⟨by have : ¬ i < (p.context k.function).width := hi; have h₁ : i < _ + o.count := h₁; omega, h₂⟩

theorem Runs.head {f : Context} {s : State} {first : Op} {rest : List Op} {last : End} (h : Runs f s (first :: rest) last) :
    ∃ s₁, Mir.op f s first = .ok s₁ ∧ ((∀ args, first.request ≠ .panic args) → Runs f s₁ rest last) ∧ first.isCovered = true ∧ first.keepsPointers f.function = true := by
  obtain ⟨s', lastOp, next, h₁, h₂, _, hlast, h₃, h₄, h₅⟩ := h
  simp only [Mir.ops] at h₁
  obtain ⟨s₁, e₁, e₂⟩ := ok_bind h₁
  refine ⟨s₁, e₁, fun hn => ⟨s', lastOp, next, e₂, h₂, ?_, fun o ho => ?_, h₃, fun o ho => h₄ o (by simp [ho]), h₅⟩, h₄ first (by simp)⟩
  · rintro target args rfl rfl
    have := hlast first (by simp)
    cases this
    exact hn args rfl
  · refine hlast o ?_
    cases rest with
    | nil => cases ho
    | cons x rest => simpa [List.getLast?_cons_cons] using ho

theorem request_call {o : Op} {target : Nat} {symbol : String} {args : List Arg} (h : o.request = .call target symbol args) :
    o = .assign target (.call (.func symbol) args) := by
  unfold Op.request at h; split at h <;> simp_all

theorem request_apply {o : Op} {target : Nat} {place : Place} {args : List Arg} (h : o.request = .apply target place args) :
    o = .assign target (.call (.value place) args) := by
  unfold Op.request at h; split at h <;> simp_all

theorem request_panic {o : Op} {args : List Arg} (h : o.request = .panic args) : ∃ target, o = .assign target (.call .panic args) := by
  unfold Op.request at h; split at h <;> simp_all

theorem request_constant {o : Op} {target : Nat} (h : o.request = .constant target) : ∃ symbol, o = .assign target (.constant symbol) := by
  unfold Op.request at h; split at h <;> simp_all

/-- Before a statement of a running function. -/
theorem Fine'.head {k : Config} {o : Outer} (h : Fine' p extra k o s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest) :
    k.isDone = false ∧ ∃ s₁, Mir.op (p.context k.function) s first = .ok s₁ ∧
      ((∀ args, first.request ≠ .panic args) → Runs (p.context k.function) s₁ rest k.last) ∧ first.isCovered = true ∧ first.keepsPointers k.function = true := by
  rcases h.state with ⟨hd, hr⟩ | ⟨_, _, h₃, _⟩
  · rw [ho] at hr; exact ⟨hd, hr.head⟩
  · rw [ho] at h₃; cases h₃

/-- What a call finds, whoever is called. -/
theorem Fine'.args {k : Config} {o : Outer} (h : Fine' p extra k o s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest)
    {target : Nat} {symbol : String} {args : List Arg} (hr : first.request = .call target symbol args) (n : Nat → Int) :
    ∃ signature s₁ read, p.signatures symbol = some signature ∧ k.isDone = false ∧ ((p.context k.function).var target).kind = .owned ∧
      target < (p.context k.function).width ∧ ((p.context k.function).isOwner target = true → target ∉ s₁.live) ∧
      Runs (p.context k.function) (assigned (p.context k.function) s₁ target []) rest k.last ∧ (∀ q ∈ read, ∃ x, q.root = some x ∧ Usable s₁ x) ∧
      (∀ e, k.mem.pass (p.context k.function) n args = .error e → e ≠ .memory) ∧ ∀ m vs homes, k.mem.pass (p.context k.function) n args = .ok (m, vs, homes) →
        ∃ out, Passed (p.ctx k.function o) extra m s₁ args signature.params read vs homes out ∧ m.pending = k.mem.pending := by
  obtain ⟨hd, s₂, hop, hruns, hcov, hkeeps⟩ := h.head ho
  have := request_call hr; subst this
  have hkind : ((p.context k.function).var target).kind ≠ .pointer := by simpa [Op.keepsPointers] using hkeeps
  obtain ⟨signature, s₁, changed, read, h₁, h₂, h₃, h₄, _, h₅, h₆, rfl, _⟩ := call_checked (c := p.ctx k.function o) hop hkind
  obtain ⟨he, hok⟩ := pass_sound (more := []) h.inv (simple_ctx _ _) (by simpa [Op.isCovered, hr] using hcov) n h₂ h₃
  refine ⟨signature, s₁, read, h₁, hd, h₄, h₅, h₆, hruns (fun _ h' => by rw [hr] at h'; cases h'), (apart_ok h₃).1, he, fun m vs homes hm => ?_⟩
  obtain ⟨out, hpassed, hpend, _⟩ := hok m vs homes hm
  exact ⟨out, hpassed, hpend⟩

/-- What a call of a value finds. -/
theorem Fine'.apply {k : Config} {o : Outer} (h : Fine' p extra k o s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest)
    {target : Nat} {place : Place} {args : List Arg} (hr : first.request = .apply target place args) (n : Nat → Int) :
    ∃ params s₁ read, k.isDone = false ∧ ((p.context k.function).var target).kind = .owned ∧
      target < (p.context k.function).width ∧ ((p.context k.function).isOwner target = true → target ∉ s₁.live) ∧
      Runs (p.context k.function) (assigned (p.context k.function) s₁ target []) rest k.last ∧
      (∀ q ∈ place :: read, ∃ x, q.root = some x ∧ Usable s₁ x) ∧
      (∀ e, k.mem.read (p.context k.function) place = .error e → e ≠ .memory) ∧
      (∀ e, k.mem.pass (p.context k.function) n args = .error e → e ≠ .memory) ∧
      ∀ m vs homes, k.mem.pass (p.context k.function) n args = .ok (m, vs, homes) → ∃ out,
        Passed (p.ctx k.function o) extra m s₁ args params read vs homes out ∧ m.pending = k.mem.pending ∧ (∀ d ∈ out, d.1.overlaps place = false) ∧
        ∀ v, k.mem.read (p.context k.function) place = .ok v → LentAs m s₁ [place] v ∧ v.whole = true ∧
          (∀ e, m.code v = .error e → e ≠ .memory) ∧ ∀ symbol captured, m.code v = .ok (symbol, captured) →
            ∃ read' : List Place, (∀ q ∈ read', (∃ x, q.root = some x ∧ Usable s₁ x) ∧ ∀ d ∈ out, d.1.overlaps q = false) ∧
              ∀ w ∈ captured, LentAs m s₁ read' w ∧ w.whole = true := by
  have hs := simple_ctx (p := p) k.function o
  obtain ⟨hd, s₂, hop, hruns, hcov, hkeeps⟩ := h.head ho
  have := request_apply hr; subst this
  have hkind : ((p.context k.function).var target).kind ≠ .pointer := by simpa [Op.keepsPointers] using hkeeps
  obtain ⟨ty, signature, s₁, changed, read, h₁, h₂, h₃, h₄, h₅, h₆, rfl⟩ := apply_checked (c := p.ctx k.function o) hop hkind
  simp only [Op.isCovered, hr, Bool.and_eq_true] at hcov
  have hw := (touch_spec (c := p.ctx k.function o) s place .read).1.trans (weaker_shared _ place)
  obtain ⟨he, hok⟩ := pass_sound (more := [place]) (h.inv.weaken hw) hs hcov.2 n h₂ h₃
  obtain ⟨x, hroot, _, hrerr, hrok⟩ := read_sound h.inv hs h₁
  have hread := (apart_ok h₃).1
  refine ⟨signature.params, s₁, read, hd, h₄, h₅, h₆, hruns (fun _ h' => by rw [hr] at h'; cases h'), hread, hrerr, he, fun m vs homes ha => ?_⟩
  obtain ⟨out, hpassed, hpend, hless, hapart, hkeep⟩ := hok m vs homes ha
  refine ⟨out, hpassed, hpend, hapart place (by simp), fun v hv => ?_⟩
  obtain ⟨x', hx', hux⟩ := hread place (by simp)
  rw [hroot] at hx'; cases hx'
  obtain ⟨⟨q, hfit, hholds⟩, _, hwhole⟩ := hrok v hv
  have hholds' := hkeep place x q v (by simp) hroot hfit.any hux hholds
  have hnot : ∀ q ∈ s₁.alone, place.contains q = false := fun q hq => shared_alone (hless.alone q hq)
  have hthere : ∀ a, 0 < occ a v → ∃ o, m.heap a = some o := by
    obtain ⟨w, hw, ho'⟩ := hpassed.inv.fine hux
    intro a ha
    obtain ⟨l, hl, hlv⟩ := hholds'
    obtain ⟨y, hy, hoy⟩ := follow_fine hpassed.inv.counts (loc := ⟨.var x, []⟩) ⟨w, hw, ho'⟩ q l hl
    obtain ⟨z, hz, hg⟩ := at_ok hlv
    rw [hy] at hz; cases hz
    exact hoy a (Nat.lt_of_lt_of_le ha (occ_get hg a))
  obtain ⟨hcerr, hcok⟩ := code_sound hpassed.inv hpassed.there (hapart place (by simp)) hroot hfit.any hux hholds' hthere hwhole hnot
  refine ⟨.inr ⟨place, by simp, x, q, hroot, hfit.any, fun _ => hholds', hnot⟩, hwhole, hcerr, fun symbol captured hc => ?_⟩
  obtain ⟨read', hroots, hlent⟩ := hcok symbol captured hc
  exact ⟨read', fun q hq => ⟨⟨x, (hroots q hq).1, hux⟩, (hroots q hq).2⟩, hlent⟩

theorem lent_more {m : Mem} {s : State} {read read' : List Place} {v : V} (h : LentAs m s read v) (hr : ∀ q ∈ read, q ∈ read') : LentAs m s read' v :=
  h.more (fun _ _ _ _ h => h) (.refl _) hr

/-- The value that is called is one more argument for those that the proof is not about. -/
theorem Passed.value {args : List Arg} {params : List Param} {read : List Place} {vs : List V} {homes : List (Option Home)} {out : List (Place × Home)}
    (h : Passed c extra m s args params read vs homes out) {place : Place} {v : V} (hapart : ∀ d ∈ out, d.1.overlaps place = false)
    (hv : LentAs m s [place] v) (hwhole : v.whole = true) :
    Passed c extra m s (.borrow (.read place) :: args) (⟨0, .borrowed, false⟩ :: params) (place :: read) (v :: vs) (none :: homes) out := by
  have hv' : LentAs m s (place :: read) v := lent_more hv fun _ h => by simp_all
  have more : ∀ {w}, LentAs m s read w → LentAs m s (place :: read) w := fun h => lent_more h fun _ h => by simp [h]
  refine ⟨by simpa [given] using h.inv, h.there, by simpa using h.same, h.pairs, fun q hq d hd => ?_, by simp [h.length], by simp [h.places], by simp [h.number],
    fun i param hi => ?_, fun arg w hw => ?_, fun w hw => ?_⟩
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hapart d hd
    · exact h.apart q hq d hd
  · cases i with
    | zero => cases hi; exact ⟨v, none, rfl, rfl, .inr (.inl ⟨rfl, fun a => by simp [given], hv', rfl, _, rfl⟩)⟩
    | succ i =>
      obtain ⟨w, home, h₁, h₂, h₃⟩ := h.kinds i param (by simpa using hi)
      refine ⟨w, home, by simpa using h₁, by simpa using h₂, ?_⟩
      rcases h₃ with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃, a₄⟩ | ⟨a₁, a₂, a₃⟩
      · exact .inl ⟨a₁, fun a => by simpa [given] using a₂ a, by simpa using a₃⟩
      · exact .inr (.inl ⟨a₁, fun a => by simpa [given] using a₂ a, more a₃, by simpa using a₄⟩)
      · exact .inr (.inr ⟨a₁, fun a => by simpa [given] using a₂ a, by simpa using a₃⟩)
  · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩ | hw
    · exact .inr hv'
    · exact (h.lent arg w hw).imp (fun h => h) more
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact hwhole
    · exact h.whole w hw

/-- No arguments at all. -/
theorem Passed.nil (h : Inv c extra m s) (hs : Simple c) : Passed c extra m s [] [] [] [] [] [] :=
  ⟨by simpa [given] using h.nothing hs, fun _ h => by simp at h, rfl, .nil, fun _ h => by simp at h, rfl, rfl, rfl, fun _ _ h => by simp at h,
    fun _ _ h => by simp at h, fun _ h => by simp at h⟩

/-- What somebody gives back who has kept a promise. -/
theorem Fine'.promised {k : Config} {o : Outer} (h : Fine' p extra k o s) (hpend : k.mem.pending = []) {args : List Arg} {params : List Param} {s₁ : State}
    {read : List Place} {vs : List V} {homes : List (Option Home)} {out : List (Place × Home)} {m m' : Mem} {result : V} {back : List (Option V)}
    (hpassed : Passed (p.ctx k.function o) extra m s₁ args params read vs homes out) (hm : m.pending = k.mem.pending)
    (hread : ∀ q ∈ read, ∃ x, q.root = some x ∧ Usable s₁ x) (hpromise : Promise k.owns args vs m m' result back) {target : Nat}
    (hb : target < (p.context k.function).width) (hfree : (p.context k.function).isOwner target = true → target ∉ s₁.live)
    (hk : ((p.context k.function).var target).kind = .owned) :
    (∀ e, m'.resume (p.context k.function) homes back target result = .error e → e ≠ .memory) ∧
      ∀ m'', m'.resume (p.context k.function) homes back target result = .ok m'' → Inv (p.ctx k.function o) extra m'' (assigned (p.context k.function) s₁ target []) := by
  obtain ⟨hI, hthere, hback⟩ := promise_sound h.owns hpassed hread (by rw [hm, hpend]) hpromise
  exact resume_sound (c := p.ctx k.function o) (simple_ctx _ _) hpassed.same hI hthere hpassed.pairs hback hpromise.whole hb hfree hk

/-- The value of a constant. -/
theorem Fine'.computed {k : Config} {o : Outer} (h : Fine' p extra k o s) (hpend : k.mem.pending = []) {m' : Mem} {v : V}
    (hpromise : Promise k.owns [] [] k.mem m' v []) : Inv (p.ctx k.function o) (fun a => extra a + occ a v) m' s := by
  have hs := simple_ctx (p := p) k.function o
  have := (promise_sound h.owns (Passed.nil h.inv hs) (fun _ h => by simp at h) hpend hpromise).1
  exact Inv.done (by simpa [backOwners] using this)

/-- When a function returns, only its result is left. -/
theorem Fine'.atReturn (hp : p.Accepted) {k : Config} {o : Outer} (h : Fine' p extra k o s) (ho : k.ops = []) (hl : k.last = .return) :
    k.function.result ∈ s.live ∧ ∀ id ∈ s.live, id = k.function.result ∨ (p.context k.function).isOwner id = false := by
  rcases h.state with ⟨_, s', lastOp, next, h₁, h₂, _⟩ | ⟨_, _, _, _, h₅, h₆⟩
  · rw [ho] at h₁
    have := ok_pure h₁; subst this
    rw [hl] at h₂
    simp only [ending] at h₂
    obtain ⟨_, e₀, e₁⟩ := ok_bind h₂
    obtain ⟨_, hknown⟩ := h.known
    have hg : (p.context k.function).function.signature.givesMut = false := (hp.good hknown).2.1
    rw [hg] at e₁
    simp only [Bool.false_eq_true, if_false] at e₁
    obtain ⟨_, _, e₂⟩ := ok_bind e₁
    obtain ⟨_, e₃, _⟩ := ok_bind e₂
    refine ⟨by simpa using ok_unless e₀, fun id hid => ?_⟩
    have := ok_unless (ok_forAll e₃ id hid)
    simpa using this
  · exact ⟨h₅, h₆⟩

theorem owned_holds {k : Kind} (h : k = .owned) : k ≠ .borrowed := by rw [h]; nofun

/-- When a function returns to its caller. -/
theorem Fine'.returns (hp : p.Accepted) {k : Config} {o : Outer} (h : Fine' p extra k o s) (ho : k.ops = []) (hl : k.last = .return) {f : Frame} {fs : List Frame}
    (hcallers : k.callers = f :: fs) {v : V} (hv : k.mem.loc k.function.result = some v) :
    ∃ (o' : Outer) (s' : State) (_ : Nat → Nat), (∃ symbol, p.functions symbol = some f.function) ∧ Waiting p o' f.function fs ∧
      Runs (p.context f.function) (assigned (p.context f.function) s' f.target []) f.ops f.last ∧
      (∀ e, (k.mem.leave (p.context k.function)).resume (p.context f.function) f.homes ((List.range f.homes.length).map k.mem.loc) f.target v = .error e → e ≠ .memory) ∧
      ∀ m', (k.mem.leave (p.context k.function)).resume (p.context f.function) f.homes ((List.range f.homes.length).map k.mem.loc) f.target v = .ok m' →
        Inv (p.ctx f.function o') extra m' (assigned (p.context f.function) s' f.target []) := by
  obtain ⟨symbol', hknown⟩ := h.known
  obtain ⟨hgood, hmut, _⟩ := hp.good hknown
  obtain ⟨_, hrest⟩ := h.atReturn hp ho hl
  have hw := h.waiting
  rw [hcallers] at hw
  have hI := h.inv
  have hfits := hgood.fits
  simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq] at hfits
  have hk : ((p.context k.function).var k.function.result).kind = .owned := by
    have := hfits.2; simpa [show (p.context k.function).function.signature.givesMut = false from hmut] using this
  have hwhole : v.whole = true := own_whole hI (simple_ctx _ _) hfits.1.1.1.2 (owned_holds hk) hv
  cases hw with
  | @cons o' _ s' m' given' _ _ _ out h₁ h₂ h₃ h₃' h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
    obtain ⟨hI', hthere, hback⟩ := leave_sound (c := p.ctx f.function o') hgood h₆ h₃ h₃' hI hv hrest hmut
    obtain ⟨he, hok⟩ := resume_sound (c := p.ctx f.function o') (simple_ctx _ _) h₄ hI' hthere h₅ hback hwhole h₇ h₈ h₉
    exact ⟨o', s', given', ⟨_, h₂⟩, h₁, h₁₀, he, hok⟩

theorem Fine'.next (hp : p.Accepted) {k k' : Config} {o : Outer} (h : Fine' p extra k o s) (hstep : Next p k k') : ∃ o' s', Fine' p extra k' o' s' := by
  obtain ⟨symbol', hknown⟩ := h.known
  obtain ⟨hgood, hmut, hcovered⟩ := hp.good hknown
  have hs := simple_ctx (p := p) k.function o
  cases hstep with
  | settle hpend hm => exact ⟨o, s, h.known, (settle_sound h.inv hs).2 _ hm, h.waiting, h.state⟩
  | op hpend ho hr hm =>
    obtain ⟨hd, s₁, hop, hruns, hcov, _⟩ := h.head ho
    exact ⟨o, s₁, h.known, (op_sound h.inv hs (by simpa [Op.isCovered, hr] using hcov) _ hop).2 _ hm, h.waiting, .inl ⟨hd, hruns fun _ h' => by rw [hr] at h'; cases h'⟩⟩
  | @jump target b hpend ho hd hl hb =>
    rcases h.state with ⟨_, s', lastOp, next, h₁, h₂, _, _, h₃, _, _⟩ | ⟨hd', _⟩
    · rw [ho] at h₁
      have := ok_pure h₁; subst this
      have : ∃ s₂, Inv (p.ctx k.function o) extra k.mem s₂ ∧ (target, s₂) ∈ next := by
        cases hl with
        | goto hl =>
          rw [hl] at h₂
          have := ok_pure h₂; subst this
          exact ⟨s, h.inv, by simp⟩
        | branch other v hl _ =>
          rcases hl with hl | hl <;>
          · rw [hl] at h₂
            simp only [ending] at h₂
            obtain ⟨⟨s₂, llvm⟩, e₁, e₂⟩ := ok_bind h₂
            obtain ⟨_, _, e₃⟩ := ok_bind e₂
            have := ok_pure e₃; subst this
            exact ⟨s₂, (plain_sound h.inv hs e₁).2, by simp⟩
        | switch yes no place cases₀ found hl hf ht =>
          rw [hl] at h₂
          subst ht
          exact (switch_sound h.inv hs h₂).2 found hf
      obtain ⟨s₂, hI, hin⟩ := this
      obtain ⟨b', hb', he⟩ := h₃ _ hin
      have hb' : k.function.blocks[target]? = some b' := hb'
      rw [hb] at hb'; cases hb'
      exact ⟨o, b.entry, h.known, enough_sound hI hs he, h.waiting, .inl ⟨hd, hp.runs hknown (List.mem_of_getElem? hb)⟩⟩
    · rw [hd] at hd'; cases hd'
  | @call first rest target symbol args n m vs homes f b bs hpend ho hr ha hf hcaptures hb hbits =>
    obtain ⟨signature, s₁, read, h₁, hd, h₂, h₃, h₄, hruns, hread, _, hok⟩ := h.args ho hr n
    obtain ⟨out, hpassed, _⟩ := hok m vs homes ha
    rw [hp.signature _ _ hf] at h₁; cases h₁
    obtain ⟨hgood', _⟩ := hp.good hf
    have hI := enter_sound (f := p.context f) (captured := []) hgood' hpassed hread (by rw [show (p.context f).function.captures = [] from hcaptures]; rfl)
      (fun _ h => by simp at h) (fun i v hi hv hc => by
        have hv : (if i < (p.context f).function.locals.length then _ else _) = some v := hv
        rw [if_pos hi] at hv
        split at hv
        · exact hbits i v hv hc
        · split at hv
          · rename_i h'; rw [show (p.context f).function.captures = [] from hcaptures] at h'; simp at h'
          · split at hv <;> cases hv; rfl)
    obtain ⟨first', rest', hb', he, _⟩ := check_spec (hp.check _ _ hf)
    have hb' : f.blocks = first' :: rest' := hb'
    rw [hb] at hb'; cases hb'
    exact ⟨_, b.entry, ⟨symbol, hf⟩, enough_sound (c := p.ctx f _) hI (simple_ctx _ _) he,
      .cons (f := ⟨k.function, target, rest, k.last, homes⟩) h.waiting hknown hpassed.inv hpassed.there hpassed.same hpassed.pairs (hpassed.homes_ hgood') h₃ h₄ h₂ hruns,
      .inl ⟨rfl, hp.runs hf (by rw [hb]; simp)⟩⟩
  | @apply first rest target place args n m vs homes v symbol captured f b bs hpend ho hr hv ha hcode hf hfits hlen hb hbits =>
    obtain ⟨params, s₁, read, hd, h₂, h₃, h₄, hruns, hread, _, _, hok⟩ := h.apply ho hr n
    obtain ⟨out, hpassed, _, _, hvalue⟩ := hok m vs homes ha
    obtain ⟨_, _, _, hcaptured⟩ := hvalue v hv
    obtain ⟨read', hread', hlent⟩ := hcaptured symbol captured hcode
    obtain ⟨hgood', _⟩ := hp.good hf
    have hpassed' := hpassed.other (read' := read ++ read') hfits (fun _ h => by simp [h])
      (fun q hq => (List.mem_append.mp hq).elim (hpassed.apart q) fun h => (hread' q h).2)
    have hI := enter_sound (f := p.context f) hgood' hpassed' (fun q hq => (List.mem_append.mp hq).elim (fun h => hread q (by simp [h])) fun h => (hread' q h).1) hlen.symm
      (fun w hw => ⟨lent_more (hlent w hw).1 fun _ h => by simp [h], (hlent w hw).2⟩) (fun i v hi => hbits i v hi)
    obtain ⟨first', rest', hb', he, _⟩ := check_spec (hp.check _ _ hf)
    have hb' : f.blocks = first' :: rest' := hb'
    rw [hb] at hb'; cases hb'
    exact ⟨_, b.entry, ⟨symbol, hf⟩, enough_sound (c := p.ctx f _) hI (simple_ctx _ _) he,
      .cons (f := ⟨k.function, target, rest, k.last, homes⟩) h.waiting hknown hpassed.inv hpassed.there hpassed.same hpassed.pairs (hpassed'.homes_ hgood') h₃ h₄ h₂ hruns,
      .inl ⟨rfl, hp.runs hf (by rw [hb]; simp)⟩⟩
  | @promiseApply first rest target place args n m vs homes v symbol captured m' result back m'' hpend ho hr hv ha hcode hf hpromise hresume =>
    obtain ⟨params, s₁, read, hd, h₂, h₃, h₄, hruns, hread, _, _, hok⟩ := h.apply ho hr n
    obtain ⟨out, hpassed, hm, hapart, hvalue⟩ := hok m vs homes ha
    obtain ⟨hlent, hwhole, _⟩ := hvalue v hv
    exact ⟨o, _, h.known, (h.promised hpend (hpassed.value hapart hlent hwhole) hm hread hpromise h₃ h₄ h₂).2 _ hresume, h.waiting, .inl ⟨hd, hruns⟩⟩
  | @promise first rest target symbol args n m vs homes m' v back m'' hpend ho hr ha hf hpromise hresume =>
    obtain ⟨signature, s₁, read, h₁, hd, h₂, h₃, h₄, hruns, hread, _, hok⟩ := h.args ho hr n
    obtain ⟨out, hpassed, hm⟩ := hok m vs homes ha
    exact ⟨o, _, h.known, (h.promised hpend hpassed hm hread hpromise h₃ h₄ h₂).2 _ hresume, h.waiting, .inl ⟨hd, hruns⟩⟩
  | @constant first rest target m' v m'' hpend ho hr hpromise hstore =>
    obtain ⟨hd, s₂, hop, hruns, _⟩ := h.head ho
    obtain ⟨name, rfl⟩ := request_constant hr
    obtain ⟨h₁, h₂, h₃, rfl⟩ := constant_checked (c := p.ctx k.function o) hop
    exact ⟨o, _, h.known, (finish_sound (h.computed hpend hpromise) hs hpromise.whole h₂ h₃ h₁).2 _ hstore, h.waiting,
      .inl ⟨hd, hruns fun _ h' => by rw [hr] at h'; cases h'⟩⟩
  | @back f fs v m' hpend ho hl hcallers hv hresume =>
    obtain ⟨o', s', given', ⟨_, h₂⟩, h₁, h₇, _, hgoal⟩ := h.returns hp ho hl hcallers hv
    exact ⟨o', _, ⟨_, h₂⟩, hgoal _ hresume, h₁, .inl ⟨rfl, h₇⟩⟩
  | done hpend ho hl hc =>
    exact ⟨o, s, h.known, h.inv, h.waiting, .inr ⟨rfl, hc, ho, hl, h.atReturn hp ho hl⟩⟩

theorem Fine'.right (hp : p.Accepted) {k : Config} {o : Outer} (h : Fine' p extra k o s) : ¬ GoesWrong p k := by
  obtain ⟨symbol', hknown⟩ := h.known
  obtain ⟨hgood, hmut, hcovered⟩ := hp.good hknown
  have hs := simple_ctx (p := p) k.function o
  have hfits := hgood.fits
  simp only [Function.fits, show (p.context k.function).function.signature.givesMut = false from hmut, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hfits
  intro hw
  cases hw with
  | settle he => exact (settle_sound h.inv hs).1 _ he rfl
  | op hpend ho hr he =>
    obtain ⟨_, s₁, hop, _, hcov, _⟩ := h.head ho
    exact (op_sound h.inv hs (by simpa [Op.isCovered, hr] using hcov) _ hop).1 _ he rfl
  | condition hpend ho hl he =>
    rcases h.state with ⟨_, s', lastOp, next, h₁, h₂, _⟩ | ⟨_, _, _, h₃, _⟩
    · rw [ho] at h₁
      have := ok_pure h₁; subst this
      rw [hl] at h₂
      simp only [ending] at h₂
      obtain ⟨⟨s₂, llvm⟩, e₁, _⟩ := ok_bind h₂
      exact (plain_sound h.inv hs e₁).1 _ he rfl
    · rw [hl] at h₃; cases h₃
  | switch hpend ho hl he =>
    rcases h.state with ⟨_, s', lastOp, next, h₁, h₂, _⟩ | ⟨_, _, _, h₃, _⟩
    · rw [ho] at h₁
      have := ok_pure h₁; subst this
      rw [hl] at h₂
      exact (switch_sound h.inv hs h₂).1 _ he rfl
    · rw [hl] at h₃; cases h₃
  | unreachable ho hl =>
    rcases h.state with ⟨_, s', lastOp, next, h₁, h₂, hpanic, _⟩ | ⟨_, _, _, h₃, _⟩
    · rw [ho] at h₁
      have := ok_pure h₁; subst this
      rw [hl] at h₂
      simp only [ending] at h₂
      obtain ⟨_, h₃, _⟩ := ok_bind h₂
      have h₃ := ok_unless h₃
      rw [no_contradiction h.inv, Bool.or_false] at h₃
      split at h₃
      · exact hpanic _ _ rfl ho
      · cases h₃
    · rw [hl] at h₃; cases h₃
  | args hpend ho hr he =>
    rcases hr with hr | ⟨target, symbol, hr⟩ | ⟨target, place, hr⟩
    · obtain ⟨_, s₁, hop, _, hcov, _⟩ := h.head ho
      obtain ⟨target, rfl⟩ := request_panic hr
      obtain ⟨params, s₂, changed, read, hc, hapart⟩ := panic_checked (c := (p.ctx k.function o)) hop
      exact (pass_sound (more := []) h.inv hs (by simpa [Op.isCovered, hr] using hcov) _ hc hapart).1 _ he rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hargs, _⟩ := h.args ho hr _
      exact hargs _ he rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hargs, _⟩ := h.apply ho hr _
      exact hargs _ he rfl
  | unknown ho hr hf hcaptures =>
    obtain ⟨_, s₁, hop, _, _, hkeeps⟩ := h.head ho
    have := request_call hr; subst this
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hempty⟩ := call_checked (c := (p.ctx k.function o)) hop (by simpa [Op.keepsPointers] using hkeeps)
    have hempty : ((p.captures _).getD []).isEmpty = true := hempty
    rw [hp.captures _ _ hf] at hempty
    exact hcaptures (by simpa using hempty)
  | callee hpend ho hr he =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hrerr, _⟩ := h.apply ho hr fun _ => 0
    exact hrerr _ he rfl
  | code hpend ho hr hv ha he =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hok⟩ := h.apply ho hr _
    obtain ⟨_, _, _, _, hvalue⟩ := hok _ _ _ ha
    exact (hvalue _ hv).2.2.1 _ he rfl
  | promiseApply hpend ho hr hv ha hpromise hresume =>
    obtain ⟨params, s₁, read, hd, h₂, h₃, h₄, hruns, hread, _, _, hok⟩ := h.apply ho hr _
    obtain ⟨out, hpassed, hm, hapart, hvalue⟩ := hok _ _ _ ha
    obtain ⟨hlent, hwhole, _⟩ := hvalue _ hv
    exact (h.promised hpend (hpassed.value hapart hlent hwhole) hm hread hpromise h₃ h₄ h₂).1 _ hresume rfl
  | promise hpend ho hr ha hf hpromise hresume =>
    obtain ⟨signature, s₁, read, h₁, hd, h₂, h₃, h₄, hruns, hread, _, hok⟩ := h.args ho hr _
    obtain ⟨out, hpassed, hm⟩ := hok _ _ _ ha
    exact (h.promised hpend hpassed hm hread hpromise h₃ h₄ h₂).1 _ hresume rfl
  | constant hpend ho hr hpromise hstore =>
    obtain ⟨hd, s₂, hop, hruns, _⟩ := h.head ho
    obtain ⟨name, rfl⟩ := request_constant hr
    obtain ⟨h₁, h₂, h₃, rfl⟩ := constant_checked (c := p.ctx k.function o) hop
    exact (finish_sound (h.computed hpend hpromise) hs hpromise.whole h₂ h₃ h₁).1 _ hstore rfl
  | back hpend ho hl hcallers hv hresume =>
    obtain ⟨_, _, _, _, _, _, herr, _⟩ := h.returns hp ho hl hcallers hv
    exact herr _ hresume rfl
  | noResult ho hl hn =>
    obtain ⟨hlive, _⟩ := h.atReturn hp ho hl
    obtain ⟨v, hv⟩ := h.inv.owned _ hlive (owned_holds hfits.2)
    rw [hn] at hv; cases hv
  | @leak id v ho hl hid howner hne hv =>
    obtain ⟨_, hrest⟩ := h.atReturn hp ho hl
    have : id ∉ s.live := fun hlive => by
      rcases hrest id hlive with h' | h'
      · exact hne h'
      · rw [howner] at h'; cases h'
    rw [h.inv.dead id hid howner this] at hv; cases hv

/-- A program that starts with a function without parameters. -/
def Program.begin (p : Program) (f : Function) (b : Block) : Config :=
  { function := f, ops := b.ops, last := b.end, mem := Mem.enter (p.context f) ⟨fun _ => none, fun _ => none, 0, []⟩ [] [] }

theorem Program.Accepted.begin (hp : p.Accepted) {symbol : String} {f : Function} (hf : p.functions symbol = some f) (hparams : f.signature.params = [])
    (hcaptures : f.captures = []) {first : Block} {rest : List Block} (hfirst : f.blocks = first :: rest) : ∃ o s, Fine' p (fun _ => 0) (p.begin f first) o s := by
  -- As if it was called by a function without variables.
  let nobody : Ctx := ⟨p.context { (default : Function) with locals := [], captures := [] },
    ⟨0, fun _ => false, ⟨fun _ => none, fun _ => none, 0, []⟩, fun _ _ => False, fun _ _ => False⟩, fun _ _ => False⟩
  have no : ∀ i, ¬ nobody.isRoot i := fun i h => absurd (Ctx.isRoot_lt h) (by show ¬ i < 0 + 0; omega)
  have hs : Simple nobody := ⟨fun _ _ h => h⟩
  have hI : Inv nobody (fun _ => 0) ⟨fun _ => none, fun _ => none, 0, []⟩ {} := by
    refine ⟨⟨⟨fun _ _ => rfl, fun a => ?_⟩, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => by simp [Usable] at h,
      ⟨fun _ => rfl, fun _ _ _ h => absurd h (no _), fun _ _ h => h.elim, fun _ _ h => h.elim⟩, fun _ h => by simp at h, fun _ h => by simp at h⟩, fun l hl => ?_⟩
    · rfl
    · obtain ⟨w, hw, _⟩ := at_ok hl
      obtain ⟨base, _⟩ := l
      cases base <;> cases hw
  obtain ⟨hgood, _⟩ := hp.good hf
  have hstart := enter_sound (f := p.context f) hgood (by rw [show (p.context f).function.signature.params = [] from hparams]; exact Passed.nil hI hs)
    (fun _ h => by simp at h) (captured := []) (by rw [show (p.context f).function.captures = [] from hcaptures]; rfl) (fun _ h => by simp at h)
    (fun i v hi hv hc => by
      have hv : (if i < (p.context f).function.locals.length then _ else _) = some v := hv
      rw [if_pos hi] at hv
      split at hv
      · rename_i h'; exact absurd h' (Nat.not_lt_zero _)
      · split at hv
        · rename_i h'; rw [show (p.context f).function.captures = [] from hcaptures] at h'; simp at h'
        · split at hv <;> cases hv; rfl)
  obtain ⟨first', rest', hb', he, _⟩ := check_spec (hp.check _ _ hf)
  have hb' : f.blocks = first' :: rest' := hb'
  rw [hfirst] at hb'; cases hb'
  refine ⟨_, first.entry, ⟨symbol, hf⟩, enough_sound (c := p.ctx f _) hstart (simple_ctx _ _) he, .nil rfl (fun i q h => ?_) hparams, .inl ⟨rfl, hp.runs hf (by rw [hfirst]; simp)⟩⟩
  rcases h with h | ⟨_, h⟩
  · simp at h
  · exact h

theorem fine_always (hp : p.Accepted) {k k' : Config} (h : ∃ o s, Fine' p extra k o s) (hsteps : Steps p k k') : ∃ o s, Fine' p extra k' o s := by
  induction hsteps with
  | refl => exact h
  | step _ hn ih => obtain ⟨o, s, h⟩ := ih; exact h.next hp hn

/-- **A program whose functions the checker accepts never does anything wrong with memory**, however long it runs, and however deep its functions call each other.
Functions that the proof is not about have to keep their `Promise`. -/
theorem never_wrong (hp : p.Accepted) {symbol : String} {main : Function} (hmain : p.functions symbol = some main) (hparams : main.signature.params = [])
    (hcaptures : main.captures = []) {first : Block} {rest : List Block} (hfirst : main.blocks = first :: rest) {k : Config} (hsteps : Steps p (p.begin main first) k) : ¬ GoesWrong p k := by
  obtain ⟨o, s, h⟩ := fine_always hp (hp.begin hmain hparams hcaptures hfirst) hsteps
  exact h.right hp

/-- **At the end, only the result still owns something.** Each object that is left has exactly the owners that the result and other objects are. -/
theorem never_leaks (hp : p.Accepted) {symbol : String} {main : Function} (hmain : p.functions symbol = some main) (hparams : main.signature.params = [])
    (hcaptures : main.captures = []) {first : Block} {rest : List Block} (hfirst : main.blocks = first :: rest) {k : Config} (hsteps : Steps p (p.begin main first) k)
    (hdone : k.isDone = true) (hpend : k.mem.pending = []) :
    ∃ v, k.mem.loc k.function.result = some v ∧ ∀ a, k.mem.count a = occ a v + sum k.mem.size (ownersAt k.mem a) := by
  obtain ⟨o, s, h⟩ := fine_always hp (hp.begin hmain hparams hcaptures hfirst) hsteps
  rcases h.state with ⟨hd, _⟩ | ⟨_, hcallers, ho, hl, hlive, hrest⟩
  · rw [hdone] at hd; cases hd
  · obtain ⟨_, hknown⟩ := h.known
    obtain ⟨hgood, hmut, _⟩ := hp.good hknown
    have hfits := hgood.fits
    simp only [Function.fits, show (p.context k.function).function.signature.givesMut = false from hmut, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hfits
    obtain ⟨v, hv⟩ := h.inv.owned _ hlive (owned_holds hfits.2)
    refine ⟨v, hv, fun a => ?_⟩
    have hw := h.waiting
    rw [hcallers] at hw
    cases hw with
    | nil h₀ _ hnone =>
      have hc := h.inv.counts.count a
      unfold owners at hc
      rw [hpend] at hc
      have : sum ((p.context k.function).width + o.count) (ownersIn (p.ctx k.function o) k.mem a) = occ a v := by
        rw [h₀, Nat.add_zero, sum_one hfits.1.1.1.2 fun j hj hne => ?_]
        · unfold ownersIn
          rw [if_pos (Ctx.isRoot_own (c := (p.ctx k.function o)) hfits.1.1.1.2 (owned_holds hfits.2)), show k.mem.loc (p.context k.function).function.result = some v from hv]; rfl
        · exact h.inv.rest hrest hj hne (fun hpointer => by have := hgood.pointers j hj hpointer; rw [show (p.context k.function).function.signature.params = [] from hnone] at this; simp at this) a
      simp only [List.count_nil] at hc
      have hc' : k.mem.count a = sum ((p.context k.function).width + o.count) (ownersIn (p.ctx k.function o) k.mem a) + sum k.mem.size (ownersAt k.mem a) := by
        have := hc; omega
      rw [hc', this]

/-- The program that is in a module. Functions that the proof is not about only have to keep their `Promise`. -/
def Module.program (m : Module) : Program where
  types := m.types
  signatures := (m.signatures.lookup ·)
  captures := fun symbol => (m.functions.find? (·.symbol = symbol)).map fun f => f.captures.map (f.locals.getD · default)
  functions symbol := (m.functions.find? (·.symbol = symbol)).filter (·.isCovered)

/-- **If `mircheck` finds no mistake in a module, the theorems are about its program.** -/
theorem Module.accepted {m : Module} (h : m.check = []) : m.program.Accepted := by
  simp only [Module.check, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filterMap_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨htypes, hfunctions⟩ := h
  have found : ∀ {symbol f}, m.program.functions symbol = some f →
      m.functions.find? (·.symbol = symbol) = some f ∧ f.symbol = symbol ∧ f.isCovered = true ∧ m.checkFunction f = .ok () := by
    intro symbol f h
    obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.mp h
    refine ⟨h₁, by simpa using List.find?_some h₁, h₂, ?_⟩
    have := hfunctions f (List.mem_of_find?_eq_some h₁)
    cases hc : m.checkFunction f with
    | ok u => rfl
    | error e => simp only [hc] at this; cases this
  refine ⟨fun symbol f h => ?_, fun symbol f h => (found h).2.2.1, fun symbol f h => ?_, fun symbol f h => ?_, fun ty h => ?_⟩
  · obtain ⟨_, _, _, h₄⟩ := found h
    obtain ⟨_, _, h₅⟩ := ok_bind h₄
    exact h₅
  · obtain ⟨_, rfl, _, h₄⟩ := found h
    obtain ⟨_, h₅, _⟩ := ok_bind h₄
    simpa using ok_unless h₅
  · obtain ⟨h₁, _⟩ := found h
    show (m.functions.find? _).map _ = _
    rw [h₁]; rfl
  · show (m.types.getD ty default).counted = false
    have h : (m.types.getD ty default).size = 0 := h
    by_cases hlt : ty < m.types.size
    · have hget : m.types.getD ty default = m.types[ty] := by simp [Array.getD, hlt]
      rw [hget] at h ⊢
      have := htypes m.types[ty] (by simp)
      simpa [h] using this
    · simp [Array.getD, hlt]; rfl

end Mir
