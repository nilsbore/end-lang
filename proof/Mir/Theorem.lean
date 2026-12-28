import Mir.Ready
import Mir.Names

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
      (c.isOwner target = true → target ∉ s₁.live) ∧ s' = assigned c s₁ target [] ∧ c.shape ty = .func signature := by
  obtain ⟨s₂, loans, hv, hb, hfree, hs'⟩ := assign_checked hc
  unfold Mir.value at hv
  simp only at hv
  obtain ⟨_, _, hv⟩ := ok_bind hv
  obtain ⟨ty, hr, hv⟩ := ok_bind hv
  have : ∃ signature : Signature, c.shape ty = .func signature ∧ (pure signature >>= fun signature : Signature => do
      let (s, changed, read) ← Mir.arguments c ((touch c s place .read).shared place) args signature.params
      Mir.apart c s changed (place :: read)
      c.expect signature.result (c.var target).ty
      unless' (signature.givesMut = ((c.var target).kind = .pointer) && (c.var target).kind ≠ .borrowed) "this is the wrong kind of result"
      unless' (!signature.givesMut || args.any (·.mut?.isSome)) "the pointer comes from nowhere"
      return (s, if signature.givesMut then (args.filterMap (·.mut?)).map (⟨.at, ·⟩) else []) : Checked (State × Loans)) = .ok (s₂, loans) := by
    split at hv
    · rename_i found hshape; exact ⟨found, hshape, hv⟩
    · obtain ⟨_, h', _⟩ := ok_bind hv; cases h'
  obtain ⟨signature, hshape, hv⟩ := this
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
    exact ⟨ty, signature, s₁, changed, read, hr, h₃, h₅, hk, hb, hfree, hs', hshape⟩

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
    (∀ t ∈ next, ∃ b, f.function.blocks[t.1]? = some b ∧ enough f t.2 b.entry = .ok ()) ∧ (∀ o ∈ ops, o.isCovered = true ∧ o.keepsPointers f.function = true) ∧ last.isSimple = true ∧ isClearFrom f s lastOp last ops = true

/-- What is known about the functions that wait. Each knew something before it called another one, and that stays true. The last one has called `g`. -/
inductive Waiting (p : Program) : Outer → Function → List Frame → Prop where
  | nil {o g} : o.count = 0 → (∀ i q, ¬ o.alone i q) → g.signature.params = [] ∧ g.captures = [] → Waiting p o g []
  | cons {o symbol s m given' g} {f : Frame} {fs} {out : List (Place × Home)} {args : List Arg} : Waiting p o f.function fs → p.functions symbol = some f.function →
      Inv ((p.ctx f.function o).lending (out.map (·.2))) given' m s → (∀ d ∈ out, There (p.ctx f.function o) m s d.1 d.2) →
      out.map (·.2) = f.homes.filterMap id → (out.map (·.1)).Pairwise (fun a b => a.overlaps b = false) →
      Lends args f.along g.changing.length f.homes → args.map (·.kind) = g.signature.params.map (·.kind) →
      f.target < (p.context f.function).width →
      ((p.context f.function).isOwner f.target = true → f.target ∉ s.live) → ((p.context f.function).var f.target).kind = .owned →
      Runs (p.context f.function) (assigned (p.context f.function) s f.target []) f.ops f.last →
      MadeOk (p.context f.function) (assigned (p.context f.function) s f.target []) f.made →
      Waiting p (Ctx.outside ((p.ctx f.function o).lending (out.map (·.2))) s m) g (f :: fs)

/-- What is true about a program while it runs. -/
structure Fine' (p : Program) (extra : Nat → Nat) (k : Config) (o : Outer) (s : State) : Prop where
  known : ∃ symbol, p.functions symbol = some k.function
  inv : Inv (p.ctx k.function o) extra k.mem s
  waiting : Waiting p o k.function k.callers
  made : MadeOk (p.context k.function) s k.made
  state : k.isDone = false ∧ Runs (p.context k.function) s k.ops k.last ∨
    k.isDone = true ∧ k.callers = [] ∧ k.ops = [] ∧ k.last = .return ∧ k.function.result ∈ s.live ∧
      ∀ id ∈ s.live, id = k.function.result ∨ (p.context k.function).isOwner id = false

theorem Program.Accepted.good (hp : p.Accepted) {symbol : String} {f : Function} (hf : p.functions symbol = some f) :
    Good (p.context f) ∧ f.signature.givesMut = false ∧ ∀ b ∈ f.blocks, (∀ o ∈ b.ops, o.isCovered = true ∧ o.keepsPointers f = true) ∧ b.end.isSimple = true ∧
      isClearFrom (p.context f) b.entry b.ops.getLast? b.end b.ops = true := by
  have h := hp.covered symbol f hf
  simp only [Context.isCovered, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨hg, h₁⟩, h₂⟩ := h
  have hfits : (p.context f).function.fits = true := by
    have := hp.check symbol f hf
    unfold Mir.check at this
    split at this
    · cases this
    · obtain ⟨_, h, _⟩ := ok_bind this; exact ok_unless h
  refine ⟨⟨hfits, fun id hid hk => (given_iff id).mp ((h₁ id hid).resolve_left fun h => h hk), ?_, fun id => hp.empty _⟩, hg, fun b hb => ?_⟩
  · simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfits
    refine ⟨hfits.1.1.2, fun id hid => ?_⟩
    obtain ⟨⟨a₁, a₂⟩, a₃⟩ := hfits.1.2 id hid
    exact ⟨a₁, a₂, a₃⟩
  · obtain ⟨⟨h₃, h₄⟩, h₅⟩ := h₂ b hb
    exact ⟨h₃, h₄, h₅⟩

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
  obtain ⟨hs₁, hs₂, hs₃⟩ := hs b hb
  refine ⟨s', b.ops.getLast?, next, h₁, h₃, fun _ _ h h' => (by rw [h'] at h; cases h), fun _ h => h, fun t ht => ?_, hs₁, hs₂, hs₃⟩
  have := ok_forAll h₄ t ht
  cases hbt : (p.context f).function.blocks[t.1]? with
  | none => simp only [hbt] at this; cases this
  | some b' => simp only [hbt] at this; exact ⟨b', rfl, ok_mapError this⟩

theorem Waiting.owns {o : Outer} {g : Function} {fs : List Frame} (h : Waiting p o g fs) : ∀ i, Mir.owns (fs.map (·.function)) i = true ↔ i < o.count ∧ o.root i = true := by
  induction h with
  | nil h => intro i; simp [Mir.owns, h]
  | @cons o symbol s m given' g f fs out args _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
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
    ∃ s₁, Mir.op f s first = .ok s₁ ∧ ((∀ args, first.request ≠ .panic args) → Runs f s₁ rest last) ∧ first.isCovered = true ∧ first.keepsPointers f.function = true ∧
      first.isClear f s = true := by
  obtain ⟨s', lastOp, next, h₁, h₂, _, hlast, h₃, h₄, h₅, h₆⟩ := h
  simp only [Mir.ops] at h₁
  obtain ⟨s₁, e₁, e₂⟩ := ok_bind h₁
  simp only [isClearFrom, e₁, Bool.and_eq_true] at h₆
  refine ⟨s₁, e₁, fun hn => ⟨s', lastOp, next, e₂, h₂, ?_, fun o ho => ?_, h₃, fun o ho => h₄ o (by simp [ho]), h₅, h₆.2⟩, (h₄ first (by simp)).1, (h₄ first (by simp)).2, h₆.1⟩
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
      ((∀ args, first.request ≠ .panic args) → Runs (p.context k.function) s₁ rest k.last) ∧ first.isCovered = true ∧ first.keepsPointers k.function = true ∧ first.isClear (p.context k.function) s = true := by
  rcases h.state with ⟨hd, hr⟩ | ⟨_, _, h₃, _⟩
  · rw [ho] at hr; exact ⟨hd, hr.head⟩
  · rw [ho] at h₃; cases h₃

/-- How a function goes on after a call, once there is a result. `s₁` is what is known when all arguments are there. -/
structure Goes (p : Program) (k : Config) (rest : List Op) (target : Nat) (s₁ : State) : Prop where
  running : k.isDone = false
  kind : ((p.context k.function).var target).kind = .owned
  bound : target < (p.context k.function).width
  free : (p.context k.function).isOwner target = true → target ∉ s₁.live
  runs : Runs (p.context k.function) (assigned (p.context k.function) s₁ target []) rest k.last
  made : MadeOk (p.context k.function) (assigned (p.context k.function) s₁ target []) (k.made.set target [])

/-- Everything that whoever is called gets, and where it belongs. -/
structure Handed (c : Ctx) (extra : Nat → Nat) (m : Mem) (s : State) (args : List Arg) (read : List Place) (vs : List V) (along : List (List Nat)) (others : Nat)
    (homes : List (Option Home)) (out : List (Place × Home)) : Prop where
  passed : Passed c extra m s args read vs out
  same : out.map (·.2) = homes.filterMap id
  lends : Lends args along others homes

theorem lent_more {m : Mem} {s : State} {read read' : List Place} {v : V} (h : LentAs m s read v) (hr : ∀ q ∈ read, q ∈ read') : LentAs m s read' v :=
  h.more (fun _ _ _ _ h => h) (.refl _) hr

/-- What a call finds, whoever is called. -/
theorem Fine'.args {k : Config} {o : Outer} (h : Fine' p extra k o s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest)
    {target : Nat} {symbol : String} {args : List Arg} (hr : first.request = .call target symbol args) (n : Nat → Int) :
    ∃ signature s₁ read, p.signatures symbol = some signature ∧ args.map (·.kind) = signature.params.map (·.kind) ∧ Goes p k rest target s₁ ∧
      (∀ q ∈ read, ∃ x, q.root = some x ∧ Usable s₁ x) ∧
      (∀ e, k.mem.handOver (p.context k.function) k.made n args [] = .error e → e ≠ .memory) ∧
      ∀ m vs ws homes, k.mem.handOver (p.context k.function) k.made n args [] = .ok (m, vs, ws, homes) → ∃ out,
        Handed (p.ctx k.function o) extra m s₁ args read vs (args.map fun arg => (arg.along (p.context k.function) k.made).map (·.1)) 0 homes out ∧ m.pending = k.mem.pending := by
  obtain ⟨hd, s₂, hop, hruns, hcov, hkeeps, hclear⟩ := h.head ho
  have := request_call hr; subst this
  have hs := simple_ctx (p := p) k.function o
  have hkind : ((p.context k.function).var target).kind ≠ .pointer := by simpa [Op.keepsPointers] using hkeeps
  obtain ⟨signature, s₁, changed, read, h₁, h₂, h₃, h₄, _, h₅, h₆, rfl, _⟩ := call_checked (c := p.ctx k.function o) hop hkind
  have hsig : (p.context k.function).signatures symbol = some signature := h₁
  simp only [Op.isClear, hsig, Option.elim_some, Bool.and_eq_true] at hclear
  have hready := isReady_ok (c := p.ctx k.function o) (callee := none) hclear.2 h₂
  have hmade : MadeOk (p.ctx k.function o) s₁ k.made := MadeOk.keep (c := p.ctx k.function o) h.made (keeps_arguments h₂)
  obtain ⟨he, hok⟩ := args_sound h.inv hs k.made (by simpa [Op.isCovered, hr] using hcov) n h₂
  obtain ⟨p₁, p₂, p₃⟩ := hready.places (pre := []) (others := []) hmade (fun _ h => by simp at h) .nil rfl
  obtain ⟨he', hok'⟩ := handOver_sound (c := p.ctx k.function o) (others := []) hs k.made n he hok rfl p₁ p₂ fun place hpl d hd => by
    rcases p₃ d hd with h' | ⟨arg, ha, hp⟩
    · simp at h'
    · exact (hready.free _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨arg, ha, rfl⟩)) d hp).2.2.1 place hpl
  refine ⟨signature, s₁, read, h₁, arguments_fit h₂, ⟨hd, h₄, h₅, h₆, hruns (fun _ h' => by rw [hr] at h'; cases h'), MadeOk.called (c := p.ctx k.function o) h.made (keeps_arguments h₂) target⟩,
    (apart_ok h₃).1, he', fun m vs ws homes hm => ?_⟩
  obtain ⟨out, o₁, o₂, o₃, o₄, _, o₆, _⟩ := hok' m vs ws homes hm
  have hws : ws = [] := List.length_eq_zero_iff.mp o₄
  subst hws
  exact ⟨out, ⟨by simpa [ownersOf_] using o₁, o₂, o₃⟩, o₆⟩

/-- A function that is a value is called. This is what is known before anything is lent. -/
theorem Fine'.atValue {k : Config} {o : Outer} (h : Fine' p extra k o s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest)
    {target : Nat} {place : Place} {args : List Arg} (hr : first.request = .apply target place args) :
    ∃ params s₀ s₁ read, Goes p k rest target s₁ ∧ (∀ q ∈ place :: read, ∃ x, q.root = some x ∧ Usable s₁ x) ∧ Ready (p.context k.function) s₁ (some place) args read ∧
      MadeOk (p.context k.function) s₁ k.made ∧ (∀ q ∈ s₀.alone, place.contains q = false) ∧ args.map (·.kind) = List.map (·.kind) (params : List Param) ∧
      (∀ n e, k.mem.args (p.context k.function) n (args.map (·.plain (p.context k.function) k.made)) = .error e → e ≠ .memory) ∧
      (∀ n m' vs, k.mem.args (p.context k.function) n (args.map (·.plain (p.context k.function) k.made)) = .ok (m', vs) →
        ArgsSound (p.ctx k.function o) extra k.mem m' s₀ s₁ (args.map (·.plain (p.context k.function) k.made)) read vs) ∧
      ∃ x ty, place.root = some x ∧ Usable s x ∧ Mir.read (p.context k.function) s place = .ok ty ∧ first = .assign target (.call (.value place) args) := by
  have hs := simple_ctx (p := p) k.function o
  obtain ⟨hd, s₂, hop, hruns, hcov, hkeeps, hclear⟩ := h.head ho
  have := request_apply hr; subst this
  have hkind : ((p.context k.function).var target).kind ≠ .pointer := by simpa [Op.keepsPointers] using hkeeps
  obtain ⟨ty, signature, s₁, changed, read, h₁, h₂, h₃, h₄, h₅, h₆, rfl, hshape⟩ := apply_checked (c := p.ctx k.function o) hop hkind
  simp only [Op.isCovered, hr, Bool.and_eq_true] at hcov
  have h₁' : Mir.read (p.context k.function) s place = .ok ty := h₁
  have hshape' : (p.context k.function).shape ty = .func signature := hshape
  simp only [Op.isClear, h₁', hshape', Bool.and_eq_true] at hclear
  have hready := isReady_ok (c := p.ctx k.function o) (callee := some place) hclear.2 h₂
  have hmade : MadeOk (p.context k.function) s₁ k.made := MadeOk.keep (c := p.ctx k.function o) h.made (((touch_spec (c := p.ctx k.function o) s place .read).1.trans (weaker_shared _ place)).keeps.trans (keeps_arguments h₂))
  have hw := (touch_spec (c := p.ctx k.function o) s place .read).1.trans (weaker_shared _ place)
  have hkeep := hw.keeps.trans (keeps_arguments h₂)
  have hargs := fun n => args_sound (h.inv.weaken hw) hs k.made hcov.2 n h₂
  obtain ⟨x, _, hroot, hu, _⟩ := read_ok h₁
  exact ⟨signature.params, _, s₁, read, ⟨hd, h₄, h₅, h₆, hruns (fun _ h' => by rw [hr] at h'; cases h'), MadeOk.called (c := p.ctx k.function o) h.made hkeep target⟩, (apart_ok h₃).1, hready,
    hmade, fun q hq => shared_alone hq, arguments_fit h₂, fun n => (hargs n).1, fun n => (hargs n).2, x, ty, hroot, hu, h₁, rfl⟩

theorem replaced_get {ks : List Nat} {vs ws : List V} (hks : ks.Nodup) (hlen : ws.length = ks.length) (hin : ∀ k ∈ ks, k < vs.length) :
    (replaced vs (ks.zip ws)).length = vs.length ∧ (∀ j, j ∉ ks → (replaced vs (ks.zip ws))[j]? = vs[j]?) ∧
      ∀ j ∈ ks, (replaced vs (ks.zip ws))[j]? = ws[ks.idxOf j]? := by
  induction ks generalizing vs ws with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
  | cons k ks ih => cases ws with
    | nil => simp at hlen
    | cons w ws =>
      obtain ⟨hk, hks⟩ := List.nodup_cons.mp hks
      obtain ⟨h₁, h₂, h₃⟩ := ih (vs := vs.set k w) (ws := ws) hks (by simpa using hlen) fun j hj => by simpa using hin j (by simp [hj])
      simp only [List.zip_cons_cons, replaced]
      refine ⟨by simpa using h₁, fun j hj => ?_, fun j hj => ?_⟩
      · simp only [List.mem_cons, not_or] at hj
        rw [h₂ j hj.2, List.getElem?_set_ne (Ne.symm hj.1)]
      · by_cases he : k = j
        · subst he
          rw [h₂ k hk]; simp [hin k (by simp)]
        · have hj := (List.mem_cons.mp hj).resolve_left fun h => he h.symm
          have hne : (k == j) = false := by simpa using he
          rw [h₃ j hj, List.idxOf_cons, hne]; rfl

theorem changing_mem' {f : Context} {k : Nat} : k ∈ f.function.changing ↔ ∃ id, f.function.captures[k]? = some id ∧ (f.var id).kind = .pointer := by
  simp only [Function.changing, List.mem_filter, List.mem_range, decide_eq_true_eq, Context.var]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨f.function.captures[k], by simp [h₁], by simpa [List.getD_eq_getElem?_getD, h₁] using h₂⟩
  · rintro ⟨id, h₁, h₂⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h₁
    exact ⟨hlt, by simpa [List.getD_eq_getElem?_getD, hlt] using h₂⟩

theorem changing_nodup (f : Function) : f.changing.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range

/-- What a function can change belongs to it while it runs. -/
theorem captured_owners {f : Context} {captured ws : List V} (hlen : captured.length = f.function.captures.length) (hws : ws.length = f.function.changing.length) (a : Nat) :
    (capturedOwners f a (replaced captured (f.function.changing.zip ws))).sum = ownersOf_ a ws := by
  have hin : ∀ k ∈ f.function.changing, k < captured.length := by
    intro k hk
    obtain ⟨id, h, _⟩ := changing_mem'.mp hk
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨h₁, h₂, h₃⟩ := replaced_get (changing_nodup f.function) hws hin
  rw [← sum_list _ (n := captured.length) (by simp [capturedOwners, h₁]; omega), show ownersOf_ a ws = (ws.map (occ a)).sum from rfl,
    ← sum_captures (xs := ws.map (occ a)) (changing_nodup f.function) (by simpa using hws) hin]
  refine sum_congr fun j hj => ?_
  have hid : f.function.captures[j]? = some (f.function.captures[j]'(by omega)) := by simp
  simp only [capturedOwners, List.getElem?_zipWith, hid]
  by_cases hc : j ∈ f.function.changing
  · obtain ⟨id, h₄, h₅⟩ := changing_mem'.mp hc
    rw [hid] at h₄; cases h₄
    have hidx : f.function.changing.idxOf j < ws.length := by rw [hws]; exact List.idxOf_lt_length_of_mem hc
    rw [h₃ j hc, if_pos hc, List.getElem?_map, List.getElem?_eq_getElem hidx]
    simp [h₅]
  · rw [if_neg hc]
    have : ¬ (f.var (f.function.captures[j]'(by omega))).kind = .pointer := fun h => hc (changing_mem'.mpr ⟨_, hid, h⟩)
    cases (replaced captured (f.function.changing.zip ws))[j]? <;> simp [this]

/-- What a function changes that is a value: something of the caller, or of its own. -/
theorem others_ok {f : Function} {made : Made} {place : Place} {x : Nat} (hroot : place.root = some x) (hu : Usable s x) (hm : MadeOk c s made)
    {args : List Arg} {read : List Place} (hready : Ready c s (some place) args read) :
    (∀ p ∈ (f.others c made place).map (·.2), Under (taken c s place) p ∧ CanLend c s p ∧ Shut c s p ∧ ∀ id, p.root = some id → (c.var id).kind ≠ .borrowed) ∧
      ((f.others c made place).map (·.2)).Pairwise (fun a b => a.overlaps b = false) ∧
      ∀ p ∈ (f.others c made place).map (·.2), ∀ k, k ∉ f.changing → ∀ t, p.overlaps ⟨place.root, place.path ++ .value 0 k :: t⟩ = false := by
  obtain ⟨root, path⟩ := place
  dsimp only at hroot; subst hroot
  by_cases hpath : path = []
  · subst hpath
    by_cases hlent : c.isLentVar x = true
    · have e : (f.others c made ⟨some x, []⟩).map (·.2) = f.changing.map fun k => ⟨some x, [.value 0 k]⟩ := by simp [Function.others, hlent, List.map_map, Function.comp]
      have hmay : mayTake c s ⟨some x, []⟩ = true := by simp [mayTake, hlent]
      have hself : (⟨some x, []⟩ : Place) ∈ taken c s ⟨some x, []⟩ := by simp [taken, hmay]
      have hshut := (hready.free _ (List.mem_cons_self ..) _ hself).2.1
      have hpart : ∀ {j k : Nat} (t : List Step), j ≠ k → Place.overlaps ⟨some x, [.value 0 j]⟩ ⟨some x, .value 0 k :: t⟩ = false := by
        intro j k t h; simp [Place.overlaps, bare, relation, h]
      rw [e]
      refine ⟨fun p hp => ?_, ?_, fun p hp k hk t => ?_⟩
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨⟨_, hself, [.value 0 k], by simp⟩, .inr ⟨x, k, rfl, hlent, hu⟩, ?_, fun id hid => by cases hid; rw [lentVar_kind hlent]; nofun⟩
        refine ⟨fun q hq => ⟨?_, (hshut.alone q hq).2⟩, fun q hq => ⟨?_, (hshut.cases q hq).2⟩, fun y loan hl hk hu => ?_⟩
        · cases hcon : Place.contains ⟨some x, [.value 0 k]⟩ q with
          | false => rfl
          | true => have := contains_start (p := []) hcon; rw [(hshut.alone q hq).1] at this; cases this
        · cases hcon : Place.contains ⟨some x, [.value 0 k]⟩ q.1 with
          | false => rfl
          | true => have := contains_start (p := []) hcon; rw [(hshut.cases q hq).1] at this; cases this
        · have := hshut.loans y loan hl hk hu
          simp only [Loan.conflicts, hk, ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.or_false] at this ⊢
          exact overlaps_symm (overlaps_more (a := ⟨some x, []⟩) [.value 0 k] (overlaps_symm this))
      · refine List.pairwise_map.mpr ((changing_nodup f).imp fun h => hpart [] h)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        exact hpart t fun h => hk (h ▸ hj)
    · have hlent : c.isLentVar x = false := by simpa using hlent
      have e : f.others c made ⟨some x, []⟩ = made x := by simp [Function.others, hlent]
      rw [e]
      cases hmade : made x with
      | nil => exact ⟨fun _ h => by simp at h, .nil, fun _ h => by simp at h⟩
      | cons first rest =>
        have ht : takesAlong c made ⟨some x, []⟩ = true := by simp [takesAlong, hmade]
        obtain ⟨ty, hr⟩ := hready.callee _ rfl
        obtain ⟨id, h₀, _, _, _, h₁, h₂, h₃⟩ := takes_ok hm ht hr
        cases h₀
        rw [← hmade]
        have hin : ∀ p ∈ (made x).map (·.2), p ∈ (if c.isLentVar x then [] else s.changing x) := by
          intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h₂ q hq
        obtain ⟨_, hwithin, _⟩ := groups_cons hready.groups
        refine ⟨fun p hp => ?_, h₃, fun p hp k _ t => ?_⟩
        · have hmem : p ∈ taken c s ⟨some x, []⟩ := by rw [h₁]; exact List.mem_cons_of_mem _ (hin p hp)
          obtain ⟨hw, hs, _⟩ := hready.free _ (List.mem_cons_self ..) p hmem
          refine ⟨.self hmem, .inl hw, hs, fun id hid => ?_⟩
          obtain ⟨ty, hw⟩ := hw
          unfold Mir.write at hw
          rw [hid] at hw
          exact (ok_if hw).1
        · exact overlaps_symm (overlaps_more (a := ⟨some x, []⟩) (.value 0 k :: t) (hwithin _ _ h₁ p (hin p hp)))
  · have e : f.others c made ⟨some x, path⟩ = [] := by
      have : path.isEmpty = false := by simpa using hpath
      simp [Function.others, this]
    rw [e]; exact ⟨fun _ h => by simp at h, .nil, fun _ h => by simp at h⟩

/-- A function that is a value is called, and `g` is that function. What it has captured is lent, and what it can change is with it. -/
theorem inside_sound {m₀ : Mem} {s₀ s₁ : State} (hinv : Inv c extra m₀ s) (hs : Simple c) {made : Made} {args : List Arg} {place : Place} {read : List Place} {g : Context} {x : Nat}
    (hread : ∀ q ∈ place :: read, ∃ x, q.root = some x ∧ Usable s₁ x) (hready : Ready c s₁ (some place) args read) (hmade : MadeOk c s₁ made)
    (hnot : ∀ q ∈ s₀.alone, place.contains q = false) {n : Nat → Int} (he : ∀ e, m₀.args c n (args.map (·.plain c made)) = .error e → e ≠ .memory)
    (hok : ∀ m' vs, m₀.args c n (args.map (·.plain c made)) = .ok (m', vs) → ArgsSound c extra m₀ m' s₀ s₁ (args.map (·.plain c made)) read vs)
    (hroot : place.root = some x) (hux : Usable s x) {v : V} {q : List Step} (hfit : Fits m₀.now place.path q) (hholds : Holds m₀ x q v)
    (hthere : ∀ a, 0 < occ a v → ∃ o, m₀.heap a = some o) (hwhole : v.whole = true) {symbol : String} {captured : List V} (hcode : m₀.code v = .ok (symbol, captured)) :
    (∀ e, m₀.handOver c made n args ((g.function.others c made place).map (·.2)) = .error e → e ≠ .memory) ∧ ∀ m vs ws homes,
      m₀.handOver c made n args ((g.function.others c made place).map (·.2)) = .ok (m, vs, ws, homes) → (g.function.others c made place).map (·.1) = g.function.changing →
      (g.function.changing = [] ∨ v.isInline = true) → captured.length = g.function.captures.length → ∃ out read',
        Handed c (fun a => extra a + (capturedOwners g a (replaced captured (g.function.changing.zip ws))).sum) m s₁ args read' vs
          (args.map fun arg => (arg.along c made).map (·.1)) g.function.changing.length homes out ∧
        (∀ q ∈ read', ∃ x, q.root = some x ∧ Usable s₁ x) ∧ (replaced captured (g.function.changing.zip ws)).length = g.function.captures.length ∧
        ∀ (j : Nat) id w, g.function.captures[j]? = some id → (replaced captured (g.function.changing.zip ws))[j]? = some w → w.whole = true ∧
          ((g.var id).kind = .borrowed → LentAs m s₁ read' w) := by
  obtain ⟨y, hy, hu₁⟩ := hread place (by simp)
  rw [hroot] at hy; cases hy
  obtain ⟨o₁, o₂, o₃⟩ := others_ok hroot hu₁ hmade hready
  obtain ⟨p₁, p₂, p₃⟩ := hready.places (pre := []) (others := (g.function.others c made place).map (·.2)) hmade
    (by simpa using o₁) (by simpa using o₂) rfl
  simp only [List.nil_append, List.flatMap_nil, List.append_nil] at p₁ p₂ p₃
  have hunder : ∀ d ∈ (g.function.others c made place).map (·.2), ∀ r ∈ read, d.overlaps r = false := by
    intro d hd r hin
    obtain ⟨g, hg, t, rfl⟩ := (o₁ d hd).1
    exact overlaps_more t ((hready.free _ (List.mem_cons_self ..) g hg).2.2.1 r hin)
  obtain ⟨he', hok'⟩ := handOver_sound (c := c) hs made n he hok rfl p₁ p₂ fun r hin d hd => by
    rcases p₃ d hd with h' | ⟨arg, ha, hp⟩
    · exact hunder d h' r hin
    · exact (hready.free _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨arg, ha, rfl⟩)) d hp).2.2.1 r hin
  refine ⟨he', fun m vs ws homes hm hothers hinline hlen => ?_⟩
  obtain ⟨out, h₁, h₂, h₃, h₄, h₅, _, hless, hin, hview⟩ := hok' m vs ws homes hm
  have hws : ws.length = g.function.changing.length := by rw [h₄, List.length_map, ← hothers, List.length_map]
  -- What it has captured is lent, except for what it can change.
  let at_ := fun j => capturedAt place v.isInline j
  have hapart : ∀ j, j ∉ g.function.changing → j < captured.length → ∀ d, Arg.mut d ∈ args.map (·.plain c made) ++
      (((args.flatMap (·.along c made)).map (·.2)) ++ (g.function.others c made place).map (·.2)).map .mut → d.overlaps (at_ j) = false := by
    intro j hj _ d hd
    rcases p₃ d hd with h' | ⟨arg, ha, hp⟩
    · rcases hinline with hnone | hin
      · have : (g.function.others c made place).map (·.2) = [] := by
          have := congrArg List.length hothers
          rw [hnone] at this
          simpa using this
        rw [this] at h'; simp at h'
      · have := o₃ d h' j hj []
        simpa [at_, capturedAt, hin] using this
    · exact overlaps_symm (overlaps_more _ (overlaps_symm (hready.apart ha hp)))
  let places := ((List.range captured.length).filter (· ∉ g.function.changing)).map at_
  have hplaces : ∀ r ∈ places, ∃ j, j ∉ g.function.changing ∧ j < captured.length ∧ r = at_ j := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hj
    exact ⟨j, by simpa using h₂, List.mem_range.mp h₁, rfl⟩
  obtain ⟨_, hcok⟩ := code_sound (s := s₁) hinv hs hfit.any hux hholds hthere hwhole fun q hq => hnot q (hless.alone q hq)
  have hcaptured := hcok symbol captured hcode
  have hin' : ∀ j ∈ g.function.changing, j < captured.length := by
    intro j hj
    obtain ⟨id, hid, _⟩ := (changing_mem' (f := g)).mp hj
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp hid).1
  obtain ⟨r₁, r₂, r₃⟩ := replaced_get (vs := captured) (changing_nodup g.function) hws hin'
  refine ⟨out, read ++ places, ⟨?_, h₂, by rw [List.length_map, ← List.length_map (f := (·.1)), hothers] at h₃; exact h₃⟩, fun r hr => ?_, by rw [r₁, hlen], fun j id w hj hw => ?_⟩
  · have e : (fun a => extra a + (capturedOwners g a (replaced captured (g.function.changing.zip ws))).sum) = fun a => extra a + ownersOf_ a ws := by
      funext a; exact congrArg _ (captured_owners (f := g) hlen hws a)
    rw [e]
    refine h₁.more (fun _ h => by simp [h]) fun r hr d hd => ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact h₁.apart r hr d hd
    · obtain ⟨j, hj, hlt, rfl⟩ := hplaces r hr
      exact hapart j hj hlt d.1 (hin d hd)
  · rcases List.mem_append.mp hr with hr | hr
    · exact hread r (by simp [hr])
    · obtain ⟨j, _, _, rfl⟩ := hplaces r hr
      exact ⟨x, hroot, hu₁⟩
  · by_cases hc : j ∈ g.function.changing
    · rw [r₃ j hc] at hw
      refine ⟨h₅ w (List.mem_of_getElem? hw), fun hk => ?_⟩
      obtain ⟨id', h₆, h₇⟩ := (changing_mem' (f := g)).mp hc
      have h₆ : g.function.captures[j]? = some id' := h₆
      rw [hj] at h₆; cases h₆
      rw [hk] at h₇; cases h₇
    · rw [r₂ j hc] at hw
      obtain ⟨hw₁, q', hfit', hh, hnot'⟩ := hcaptured j w hw
      have hlt : j < captured.length := (List.getElem?_eq_some_iff.mp hw).1
      refine ⟨hw₁, fun _ => .inr ⟨at_ j, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simpa using hc⟩, rfl⟩)),
        x, q', hroot, hfit', fun hu => hview (at_ j) x q' w hroot (fun d hd => hapart j hc hlt d hd) hfit' hu hh, hnot'⟩⟩

/-- A function that is a value is called, and the proof is about it. -/
theorem Fine'.inside {k : Config} {o : Outer} (h : Fine' p extra k o s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest)
    {target : Nat} {place : Place} {args : List Arg} (hr : first.request = .apply target place args) :
    (∀ e, k.mem.read (p.context k.function) place = .error e → e ≠ .memory) ∧ ∀ v, k.mem.read (p.context k.function) place = .ok v →
      (∀ e, k.mem.code v = .error e → e ≠ .memory) ∧ ∀ symbol captured (f : Function), k.mem.code v = .ok (symbol, captured) → ∀ n,
        (∀ e, k.mem.handOver (p.context k.function) k.made n args ((f.others (p.context k.function) k.made place).map (·.2)) = .error e → e ≠ .memory) ∧
        ∃ s₁, Goes p k rest target s₁ ∧ ∀ m vs ws homes,
          k.mem.handOver (p.context k.function) k.made n args ((f.others (p.context k.function) k.made place).map (·.2)) = .ok (m, vs, ws, homes) →
          (f.others (p.context k.function) k.made place).map (·.1) = f.changing →
          (f.changing = [] ∨ v.isInline = true) → captured.length = f.captures.length → ∃ out read',
            Handed (p.ctx k.function o) (fun a => extra a + (capturedOwners (p.context f) a (replaced captured (f.changing.zip ws))).sum) m s₁ args read' vs
              (args.map fun arg => (arg.along (p.context k.function) k.made).map (·.1)) f.changing.length homes out ∧
            (∀ q ∈ read', ∃ x, q.root = some x ∧ Usable s₁ x) ∧ (replaced captured (f.changing.zip ws)).length = f.captures.length ∧
            ∀ (j : Nat) id w, f.captures[j]? = some id → (replaced captured (f.changing.zip ws))[j]? = some w → w.whole = true ∧
              (((p.context f).var id).kind = .borrowed → LentAs m s₁ read' w) := by
  have hs := simple_ctx (p := p) k.function o
  obtain ⟨params, s₀, s₁, read, hgoes, hread, hready, hmade, hnot, _, he, hok, x, ty, hroot, hux, hr₁, _⟩ := h.atValue ho hr
  obtain ⟨x', hx', _, hrerr, hrok⟩ := read_sound h.inv hs hr₁
  rw [hroot] at hx'; cases hx'
  refine ⟨hrerr, fun v hv => ?_⟩
  obtain ⟨⟨q, hfit, hholds⟩, hthere, hwhole⟩ := hrok v hv
  obtain ⟨hcerr, _⟩ := code_sound (s := {}) h.inv hs hfit.any hux hholds hthere hwhole fun _ h => by simp at h
  refine ⟨hcerr, fun symbol captured f hcode n => ?_⟩
  obtain ⟨h₁, h₂⟩ := inside_sound (c := p.ctx k.function o) (g := p.context f) h.inv hs hread hready hmade hnot (he n) (hok n) hroot hux hfit hholds hthere hwhole hcode
  exact ⟨h₁, s₁, hgoes, h₂⟩

/-- The function itself comes before its arguments. -/
theorem called_args {read : List Place} {place : Place} {x ty : Nat} {args : List Arg} {made : Made} {s₀ : State} (h : Inv c extra m s) (hs : Simple c)
    (hr₁ : Mir.read c s place = .ok ty) (hroot : place.root = some x) (hnot : ∀ q ∈ s₀.alone, place.contains q = false)
    (he : ∀ (n : Nat → Int) e, m.args c n args = .error e → e ≠ .memory) (hok : ∀ (n : Nat → Int) m' vs, m.args c n args = .ok (m', vs) → ArgsSound c extra m m' s₀ s' args read vs) (n : Nat → Int) :
    (∀ e, m.args c n ((place.called c made).plain c made :: args) = .error e → e ≠ .memory) ∧
      ∀ m' vs, m.args c n ((place.called c made).plain c made :: args) = .ok (m', vs) →
        ArgsSound c extra m m' s₀ s' ((place.called c made).plain c made :: args) (if takesAlong c made place then read else place :: read) vs := by
  by_cases ht : takesAlong c made place = true
  · have e : (place.called c made).plain c made = .mut place := by simp [Place.called, Arg.plain, ht]
    rw [e]
    simp only [ht, if_true, Mem.args, bind, Except.bind, pure, Except.pure]
    cases ha : m.args c (fun i => n (i + 1)) args with
    | error e => exact ⟨fun e' h' => (by cases h'; exact he _ e ha), fun _ _ h' => by cases h'⟩
    | ok r =>
      have hr := hok _ r.1 r.2 ha
      refine ⟨fun e' h' => (by cases h'), fun m' vs h' => ?_⟩
      cases h'
      refine ⟨by simpa [given, occ] using hr.inv, hr.pending, by simp [hr.length], hr.keeps, hr.less, fun arg v hv => ?_, fun q v hv => ?_, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with h' | hv
        · cases h'; exact .inl nofun
        · exact hr.lent arg v hv
      · rcases List.mem_cons.mp hv with h' | hv
        · cases h'; intro a; rfl
        · exact hr.nothing q v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · rfl
        · exact hr.whole v hv
  · have e : (place.called c made).plain c made = .borrow (.read place) := by simp [Place.called, Arg.plain, ht]
    rw [e]
    simp only [ht, Bool.false_eq_true, if_false, Mem.args, bind, Except.bind, pure, Except.pure]
    obtain ⟨x', hx', _, hrerr, hrok⟩ := read_sound h hs hr₁
    rw [hroot] at hx'; cases hx'
    cases hv : m.read c place with
    | error e => exact ⟨fun e' h' => (by cases h'; exact hrerr e hv), fun _ _ h' => by cases h'⟩
    | ok v =>
      obtain ⟨⟨q, hfit, hholds⟩, _, hwhole⟩ := hrok v hv
      dsimp only
      cases ha : m.args c (fun i => n (i + 1)) args with
      | error e => exact ⟨fun e' h' => (by cases h'; exact he _ e ha), fun _ _ h' => by cases h'⟩
      | ok r =>
        have hr := hok _ r.1 r.2 ha
        refine ⟨fun e' h' => (by cases h'), fun m' vs h' => ?_⟩
        cases h'
        refine ⟨by simpa [given] using hr.inv, hr.pending, by simp [hr.length], hr.keeps, hr.less, fun arg w hw => ?_, fun q w hw => ?_, fun w hw => ?_⟩
        · rcases List.mem_cons.mp hw with h' | hw
          · cases h'
            exact .inr (.inr ⟨place, by simp, x, q, hroot, hfit.any, fun hu => hr.keeps x q _ hu hholds, fun q hq => hnot q (hr.less.alone q hq)⟩)
          · exact (hr.lent arg w hw).imp (fun h => h) fun h => lent_more h fun _ h => by simp [h]
        · rcases List.mem_cons.mp hw with h' | hw
          · cases h'
          · exact hr.nothing q w hw
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hwhole
          · exact hr.whole w hw

/-- A function that is a value is called, and is one more argument for itself. -/
theorem outside_sound {m₀ : Mem} {s₀ s₁ : State} (hinv : Inv c extra m₀ s) (hs : Simple c) {made : Made} {args : List Arg} {place : Place} {read : List Place} {x ty : Nat}
    (hread : ∀ q ∈ place :: read, ∃ x, q.root = some x ∧ Usable s₁ x) (hready : Ready c s₁ (some place) args read) (hmade : MadeOk c s₁ made)
    (hnot : ∀ q ∈ s₀.alone, place.contains q = false) (he : ∀ n e, m₀.args c n (args.map (·.plain c made)) = .error e → e ≠ .memory)
    (hok : ∀ n m' vs, m₀.args c n (args.map (·.plain c made)) = .ok (m', vs) → ArgsSound c extra m₀ m' s₀ s₁ (args.map (·.plain c made)) read vs)
    (hroot : place.root = some x) (hr₁ : Mir.read c s place = .ok ty) (n : Nat → Int) :
    ∃ read, (∀ q ∈ read, ∃ x, q.root = some x ∧ Usable s₁ x) ∧
      (∀ e, m₀.handOver c made n (place.called c made :: args) [] = .error e → e ≠ .memory) ∧
      ∀ m vs ws homes, m₀.handOver c made n (place.called c made :: args) [] = .ok (m, vs, ws, homes) → ∃ out,
        Handed c extra m s₁ (place.called c made :: args) read vs ((place.called c made :: args).map fun arg => (arg.along c made).map (·.1)) 0 homes out ∧ m.pending = m₀.pending := by
  obtain ⟨y, hy, hu₁⟩ := hread place (by simp)
  rw [hroot] at hy; cases hy
  -- What it lends itself.
  have hself : (∀ q ∈ (place.called c made).lends c made, q ∈ taken c s₁ place) ∧
      ((place.called c made).lends c made).Pairwise (fun a b => a.overlaps b = false) ∧
      (takesAlong c made place = false → (place.called c made).lends c made = []) := by
    by_cases ht : takesAlong c made place = true
    · have e : place.called c made = .lend place := by simp [Place.called, ht]
      rw [e]
      obtain ⟨_, hwithin, _⟩ := groups_cons hready.groups
      obtain ⟨h₁, h₂⟩ := lends_ok (c := c) hmade (arg := .lend place) (fun q hq => by cases hq; exact hready.callee _ rfl) hwithin
      exact ⟨h₁, h₂, fun h => by rw [ht] at h; cases h⟩
    · have e : place.called c made = .borrow (.read place) := by simp [Place.called, ht]
      rw [e]; exact ⟨fun _ h => by simp [Arg.lends, Arg.plain, Arg.mut?, Arg.along] at h, by simp [Arg.lends, Arg.plain, Arg.mut?, Arg.along], fun _ => rfl⟩
  obtain ⟨hs₁, hs₂, hs₃⟩ := hself
  obtain ⟨p₁, p₂, p₃⟩ := hready.places (pre := [place.called c made]) (others := []) hmade (fun q hq => by
      have hq : q ∈ (place.called c made).lends c made := by simpa using hq
      obtain ⟨hw, hsh, _⟩ := hready.free _ (List.mem_cons_self ..) q (hs₁ q hq)
      refine ⟨.self (hs₁ q hq), .inl hw, hsh, fun id hid => ?_⟩
      obtain ⟨ty, hw⟩ := hw
      unfold Mir.write at hw
      rw [hid] at hw
      exact (ok_if hw).1) (by simpa using hs₂) rfl
  have hcalled := fun n => called_args (made := made) hinv hs hr₁ hroot hnot he hok n
  obtain ⟨he', hok'⟩ := handOver_sound (c := c) (args := place.called c made :: args) (others := []) hs made n
    (hcalled n).1 (hcalled n).2 rfl p₁ p₂ fun r hin d hd => by
    have hcases : r ∈ read ∨ takesAlong c made place = false ∧ r = place := by
      by_cases ht : takesAlong c made place = true
      · left; simpa [ht] using hin
      · have ht : takesAlong c made place = false := by simpa using ht
        rw [show (if takesAlong c.toContext made place = true then read else place :: read) = place :: read by
          show (if takesAlong c made place = true then read else place :: read) = _; rw [ht]; rfl] at hin
        rcases List.mem_cons.mp hin with h' | h'
        · exact .inr ⟨ht, h'⟩
        · exact .inl h'
    rcases p₃ d hd with h' | ⟨arg, ha, hp⟩
    · have h' : d ∈ (place.called c made).lends c made := by simpa using h'
      rcases hcases with hr | ⟨ht, _⟩
      · exact (hready.free _ (List.mem_cons_self ..) d (hs₁ d h')).2.2.1 r hr
      · rw [hs₃ ht] at h'; simp at h'
    · rcases hcases with hr | ⟨_, rfl⟩
      · exact (hready.free _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨arg, ha, rfl⟩)) d hp).2.2.1 r hr
      · exact hready.apart ha hp
  refine ⟨if takesAlong c made place = true then read else place :: read, fun q hq => hread q ?_, he', fun m vs ws homes hm => ?_⟩
  · split at hq
    · simp [hq]
    · exact hq
  · obtain ⟨out, o₁, o₂, o₃, o₄, _, o₆, _⟩ := hok' m vs ws homes hm
    have hws : ws = [] := List.length_eq_zero_iff.mp o₄
    subst hws
    exact ⟨out, ⟨by simpa [ownersOf_] using o₁, o₂, o₃⟩, o₆⟩

theorem Fine'.outsideValue {k : Config} {o : Outer} (h : Fine' p extra k o s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest)
    {target : Nat} {place : Place} {args : List Arg} (hr : first.request = .apply target place args) (n : Nat → Int) :
    ∃ s₁ read, Goes p k rest target s₁ ∧ (∀ q ∈ read, ∃ x, q.root = some x ∧ Usable s₁ x) ∧
      (∀ e, k.mem.handOver (p.context k.function) k.made n (place.called (p.context k.function) k.made :: args) [] = .error e → e ≠ .memory) ∧
      ∀ m vs ws homes, k.mem.handOver (p.context k.function) k.made n (place.called (p.context k.function) k.made :: args) [] = .ok (m, vs, ws, homes) → ∃ out,
        Handed (p.ctx k.function o) extra m s₁ (place.called (p.context k.function) k.made :: args) read vs
          ((place.called (p.context k.function) k.made :: args).map fun arg => (arg.along (p.context k.function) k.made).map (·.1)) 0 homes out ∧ m.pending = k.mem.pending := by
  obtain ⟨params, s₀, s₁, read, hgoes, hread, hready, hmade, hnot, _, he, hok, x, ty, hroot, hux, hr₁, _⟩ := h.atValue ho hr
  obtain ⟨read', h₁, h₂, h₃⟩ := outside_sound (c := p.ctx k.function o) h.inv (simple_ctx _ _) hread hready hmade hnot he hok hroot hr₁ n
  exact ⟨s₁, read', hgoes, h₁, h₂, h₃⟩

/-- Whoever is called without being a part of the proof, that is what it finds. -/
theorem Fine'.outside {k : Config} {o : Outer} (h : Fine' p extra k o s) {first : Op} {rest : List Op} (ho : k.ops = first :: rest) {target : Nat} {args : List Arg}
    (hr : Outside p k first target args) (n : Nat → Int) :
    ∃ s₁ read, Goes p k rest target s₁ ∧ k.made.after first = k.made.set target [] ∧ (∀ q ∈ read, ∃ x, q.root = some x ∧ Usable s₁ x) ∧
      ∀ m vs homes, k.mem.handOver (p.context k.function) k.made n args [] = .ok (m, vs, [], homes) → ∃ out,
        Handed (p.ctx k.function o) extra m s₁ args read vs (args.map fun arg => (arg.along (p.context k.function) k.made).map (·.1)) 0 homes out ∧ m.pending = k.mem.pending := by
  cases hr with
  | call hr =>
    obtain ⟨_, s₁, read, _, _, h₁, h₂, _, h₃⟩ := h.args ho hr n
    exact ⟨s₁, read, h₁, by rw [request_call hr]; rfl, h₂, fun m vs homes hm => h₃ m vs [] homes hm⟩
  | apply hr =>
    obtain ⟨s₁, read, h₁, h₂, _, h₃⟩ := h.outsideValue ho hr n
    exact ⟨s₁, read, h₁, by rw [request_apply hr]; rfl, h₂, fun m vs homes hm => h₃ m vs [] homes hm⟩

/-- No arguments at all. -/
theorem Passed.nil (h : Inv c extra m s) (hs : Simple c) : Passed c extra m s [] [] [] [] :=
  ⟨by simpa [given] using h.nothing hs, fun _ h => by simp at h, .nil, fun _ h => by simp at h, rfl, fun _ _ h => by simp at h, fun _ h => by simp at h⟩

/-- What somebody gives back who has kept a promise. -/
theorem Fine'.promised {k : Config} {o : Outer} (h : Fine' p extra k o s) (hpend : k.mem.pending = []) {rest : List Op} {args : List Arg} {s₁ : State}
    {read : List Place} {vs : List V} {along : List (List Nat)} {homes : List (Option Home)} {out : List (Place × Home)} {m m' : Mem} {result : V} {back : List (Option V)}
    (hhanded : Handed (p.ctx k.function o) extra m s₁ args read vs along 0 homes out) (hm : m.pending = k.mem.pending)
    (hread : ∀ q ∈ read, ∃ x, q.root = some x ∧ Usable s₁ x) (hpromise : Promise k.owns args vs m m' result back) {target : Nat} (hgoes : Goes p k rest target s₁) :
    (∀ e, m'.takeBack (p.context k.function) along homes back [] target result = .error e → e ≠ .memory) ∧
      ∀ m'', m'.takeBack (p.context k.function) along homes back [] target result = .ok m'' → Inv (p.ctx k.function o) extra m'' (assigned (p.context k.function) s₁ target []) := by
  obtain ⟨hI, hthere⟩ := promise_sound h.owns hhanded.passed hread (by rw [hm, hpend]) hpromise
  refine takeBack_sound (c := p.ctx k.function o) (args := args) (simple_ctx _ _) hhanded.same hhanded.lends (by simpa [ownersAll] using hI) hthere hhanded.passed.pairs ?_ ?_
    (fun _ h => by simp at h) fun hI => finish_sound hI (simple_ctx _ _) hpromise.whole hgoes.bound hgoes.free (.inl hgoes.kind)
  · intro w hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
    have hlt : i < args.length := by rw [← hpromise.length]; exact (List.getElem?_eq_some_iff.mp hi).1
    have := hpromise.returned i args[i] (by simp [hlt])
    cases hx : args[i] with
    | own | borrow => rw [hx] at this; dsimp only at this; rw [hi] at this; cases this
    | «mut» | lend => rw [hx] at this; obtain ⟨u, hu, hwu⟩ := this; rw [hi] at hu; cases hu; exact hwu
  · intro i arg hi hk
    have := hpromise.returned i arg hi
    cases arg with
    | own | borrow => cases hk
    | «mut» | lend => obtain ⟨u, hu, _⟩ := this; exact ⟨u, hu⟩

/-- The value of a constant. -/
theorem Fine'.computed {k : Config} {o : Outer} (h : Fine' p extra k o s) (hpend : k.mem.pending = []) {m' : Mem} {v : V}
    (hpromise : Promise k.owns [] [] k.mem m' v []) : Inv (p.ctx k.function o) (fun a => extra a + occ a v) m' s := by
  have hs := simple_ctx (p := p) k.function o
  have := (promise_sound h.owns (Passed.nil h.inv hs) (fun _ h => by simp at h) hpend hpromise).1
  exact Inv.done (by simpa [ownersAll] using this)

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
      MadeOk (p.context f.function) (assigned (p.context f.function) s' f.target []) f.made ∧
      (∀ e, (k.mem.leave (p.context k.function)).takeBack (p.context f.function) f.along f.homes ((p.context k.function).back k.mem) ((p.context k.function).othersBack k.mem)
        f.target v = .error e → e ≠ .memory) ∧
      ∀ m', (k.mem.leave (p.context k.function)).takeBack (p.context f.function) f.along f.homes ((p.context k.function).back k.mem) ((p.context k.function).othersBack k.mem)
        f.target v = .ok m' → Inv (p.ctx f.function o') extra m' (assigned (p.context f.function) s' f.target []) := by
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
  | @cons o' _ s' m' given' _ _ _ out args h₁ h₂ h₃ h₃' h₄ h₅ h₆ hkinds h₇ h₈ h₉ h₁₀ h₁₁ =>
    obtain ⟨hI', hthere, b₁, b₂, b₃⟩ := leave_sound (c := p.ctx f.function o') hgood h₃ h₃' hI hv hrest hmut
    have hlength : ((p.context k.function).othersBack k.mem).length = k.function.changing.length := by simp [Context.othersBack]; rfl
    obtain ⟨he, hok⟩ := takeBack_sound (c := p.ctx f.function o') (args := args) (simple_ctx _ _) h₄ (by rw [hlength]; exact h₆) hI' hthere h₅ b₁
      (fun i arg hi harg => by
        have hsize : args.length = k.function.signature.params.length := by simpa using congrArg List.length hkinds
        have hlt : i < k.function.signature.params.length := by rw [← hsize]; exact (List.getElem?_eq_some_iff.mp hi).1
        have hparam := hgood.params.2 i hlt
        have := congrArg (·[i]?) hkinds
        simp only [List.getElem?_map, hi, Option.map_some] at this
        rw [show k.function.signature.params[i]? = some ((p.context k.function).var i) from hparam] at this
        exact b₂ i hlt (by simpa [harg] using this.symm)) b₃ fun hI => finish_sound hI (simple_ctx _ _) hwhole h₇ h₈ (.inl h₉)
    exact ⟨o', s', given', ⟨_, h₂⟩, h₁, h₁₀, h₁₁, he, hok⟩

theorem covered_simple {o : Op} (hr : o.request = .none) (h : o.isCovered = true) : o.isSimple = true := by simpa [Op.isCovered, hr] using h

theorem fits_kinds {signature : Signature} {args : List Arg} (h : signature.fits args = true) : args.map (·.kind) = signature.params.map (·.kind) := by
  simp only [Signature.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨_, h₁⟩, h₂⟩ := h
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map]
  by_cases hi : i < args.length
  · have ha : args[i]? = some args[i] := by simp [hi]
    have hq : signature.params[i]? = some (signature.params[i]'(by omega)) := by simp
    have := h₂ (signature.params[i]'(by omega), args[i]) (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hq, ha⟩⟩)
    rw [ha, hq]
    simp only [Option.map_some, Option.some.injEq]
    cases hx : args[i] <;> rw [hx] at this <;> simpa [Arg.kind, eq_comm] using this
  · rw [List.getElem?_eq_none (l := args) (by omega), List.getElem?_eq_none (l := signature.params) (by omega)]; rfl

/-- A function that starts has made nothing yet. -/
theorem nothing_made (c : Context) (s : State) : MadeOk c s fun _ => [] := fun _ h => absurd rfl h

theorem switch_keeps {yes no target : Nat} {place : Place} {cases₀ : List Nat} {last : Option Op} {next : List (Nat × State)} {s₂ : State}
    (h : ending c s last (.switch yes no place cases₀) = .ok next) (hin : (target, s₂) ∈ next) : Keeps s s₂ := by
  simp only [ending] at h
  obtain ⟨ty, _, h⟩ := ok_bind h
  split at h
  · obtain ⟨_, _, h⟩ := ok_bind h
    have := ok_pure h; subst this
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hin
    rcases hin with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨fun _ h => h, fun _ _ _ h => h⟩
  · cases h

set_option maxHeartbeats 600000 in
theorem Fine'.next (hp : p.Accepted) {k k' : Config} {o : Outer} (h : Fine' p extra k o s) (hstep : Next p k k') : ∃ o' s', Fine' p extra k' o' s' := by
  obtain ⟨symbol', hknown⟩ := h.known
  obtain ⟨hgood, hmut, hcovered⟩ := hp.good hknown
  have hs := simple_ctx (p := p) k.function o
  cases hstep with
  | settle hpend hm => exact ⟨o, s, h.known, (settle_sound h.inv hs).2 _ hm, h.waiting, h.made, h.state⟩
  | op hpend ho hr hm =>
    obtain ⟨hd, s₁, hop, hruns, hcov, _, hclear⟩ := h.head ho
    have hcov := covered_simple hr hcov
    exact ⟨o, s₁, h.known, (op_sound h.inv hs hcov _ hop).2 _ hm, h.waiting, MadeOk.statement (c := p.ctx k.function o) h.made hclear hcov hop, .inl ⟨hd, hruns fun _ h' => by rw [hr] at h'; cases h'⟩⟩
  | @jump target b hpend ho hd hl hb =>
    rcases h.state with ⟨_, s', lastOp, next, h₁, h₂, _, _, h₃, _, _, hclear⟩ | ⟨hd', _⟩
    · rw [ho] at h₁ hclear
      have := ok_pure h₁; subst this
      have hkept : ∀ t ∈ next, ∃ b, k.function.blocks[t.1]? = some b ∧ isKept (p.context k.function) t.2 b.entry = true := by
        intro t ht
        simp only [isClearFrom, h₂, List.all_eq_true] at hclear
        have := hclear t ht
        cases hbt : (p.context k.function).function.blocks[t.1]? with
        | none => rw [hbt] at this; cases this
        | some b => rw [hbt] at this; exact ⟨b, hbt, this⟩
      have : ∃ s₂, Inv (p.ctx k.function o) extra k.mem s₂ ∧ Keeps s s₂ ∧ (target, s₂) ∈ next := by
        cases hl with
        | goto hl =>
          rw [hl] at h₂
          have := ok_pure h₂; subst this
          exact ⟨s, h.inv, .refl _, by simp⟩
        | branch other v hl _ =>
          rcases hl with hl | hl <;>
          · rw [hl] at h₂
            simp only [ending] at h₂
            obtain ⟨⟨s₂, llvm⟩, e₁, e₂⟩ := ok_bind h₂
            obtain ⟨_, _, e₃⟩ := ok_bind e₂
            have := ok_pure e₃; subst this
            exact ⟨s₂, (plain_sound h.inv hs e₁).2, keeps_plain (c := p.ctx k.function o) e₁, by simp⟩
        | switch yes no place cases₀ found hl hf ht =>
          rw [hl] at h₂
          subst ht
          obtain ⟨s₂, hI, hin⟩ := (switch_sound h.inv hs h₂).2 found hf
          exact ⟨s₂, hI, switch_keeps (c := p.ctx k.function o) h₂ hin, hin⟩
      obtain ⟨s₂, hI, hkeeps, hin⟩ := this
      obtain ⟨b', hb', he⟩ := h₃ _ hin
      obtain ⟨b'', hb'', hkept⟩ := hkept _ hin
      have hb' : k.function.blocks[target]? = some b' := hb'
      rw [hb] at hb' hb''; cases hb'; cases hb''
      exact ⟨o, b.entry, h.known, enough_sound hI hs he, h.waiting, MadeOk.jump (c := p.ctx k.function o) (MadeOk.keep (c := p.ctx k.function o) h.made hkeeps) hkept he, .inl ⟨hd, hp.runs hknown (List.mem_of_getElem? hb)⟩⟩
    · rw [hd] at hd'; cases hd'
  | @call first rest target symbol args n m vs homes f b bs hpend ho hr ha hf hcaptures hb hbits =>
    obtain ⟨signature, s₁, read, h₁, hkinds, hgoes, hread, _, hok⟩ := h.args ho hr n
    obtain ⟨out, hhanded, _⟩ := hok m vs [] homes ha
    rw [hp.signature _ _ hf] at h₁; cases h₁
    obtain ⟨hgood', _⟩ := hp.good hf
    have hnone : (p.context f).function.captures = [] := hcaptures
    have hI := enter_sound (f := p.context f) (captured := []) hgood' (by simpa [capturedOwners] using hhanded.passed) hkinds hread (by rw [hnone]; rfl)
      (fun _ _ _ _ h => by simp at h) (fun i v hi hv hc => by
        have hv : (if i < (p.context f).function.locals.length then _ else _) = some v := hv
        rw [if_pos hi] at hv
        split at hv
        · exact hbits i v hv hc
        · split at hv
          · rename_i h'; rw [hnone] at h'; simp at h'
          · split at hv <;> cases hv; rfl)
    obtain ⟨first', rest', hb', he, _⟩ := check_spec (hp.check _ _ hf)
    have hb' : f.blocks = first' :: rest' := hb'
    rw [hb] at hb'; cases hb'
    have hzero : f.changing.length = 0 := by simp [Function.changing, hcaptures]
    have hafter : k.made.after first = k.made.set target [] := by rw [request_call hr]; rfl
    exact ⟨_, b.entry, ⟨symbol, hf⟩, enough_sound (c := p.ctx f _) hI (simple_ctx _ _) he,
      .cons (f := ⟨k.function, target, rest, k.last, _, _, homes⟩) h.waiting hknown hhanded.passed.inv hhanded.passed.there hhanded.same hhanded.passed.pairs
        (by rw [hzero]; exact hhanded.lends) hkinds hgoes.bound hgoes.free hgoes.kind hgoes.runs (by rw [hafter]; exact hgoes.made),
      nothing_made _ _, .inl ⟨rfl, hp.runs hf (by rw [hb]; simp)⟩⟩
  | @apply first rest target place args n m vs ws homes v symbol captured f b bs hpend ho hr hv hcode hf hothers hinline ha hfits hlen hb hbits =>
    obtain ⟨_, hvalue⟩ := h.inside ho hr
    obtain ⟨_, s₁, hgoes, hok⟩ := (hvalue v hv).2 symbol captured f hcode n
    obtain ⟨out, read', hhanded, hread', hlen', hlent⟩ := hok m vs ws homes ha hothers hinline hlen.symm
    obtain ⟨hgood', _⟩ := hp.good hf
    have hkinds := fits_kinds hfits
    have hI := enter_sound (f := p.context f) hgood' hhanded.passed hkinds hread' hlen' hlent (fun i v hi => hbits i v hi)
    obtain ⟨first', rest', hb', he, _⟩ := check_spec (hp.check _ _ hf)
    have hb' : f.blocks = first' :: rest' := hb'
    rw [hb] at hb'; cases hb'
    have hafter : k.made.after first = k.made.set target [] := by rw [request_apply hr]; rfl
    exact ⟨_, b.entry, ⟨symbol, hf⟩, enough_sound (c := p.ctx f _) hI (simple_ctx _ _) he,
      .cons (f := ⟨k.function, target, rest, k.last, _, _, homes⟩) h.waiting hknown hhanded.passed.inv hhanded.passed.there hhanded.same hhanded.passed.pairs
        hhanded.lends hkinds hgoes.bound hgoes.free hgoes.kind hgoes.runs (by rw [hafter]; exact hgoes.made),
      nothing_made _ _, .inl ⟨rfl, hp.runs hf (by rw [hb]; simp)⟩⟩
  | @promise first rest target args n m vs homes m' v back m'' hpend ho hr ha hpromise htake =>
    obtain ⟨s₁, read, hgoes, hafter, hread, hok⟩ := h.outside ho hr n
    obtain ⟨out, hhanded, hm⟩ := hok m vs homes ha
    exact ⟨o, _, h.known, (h.promised hpend hhanded hm hread hpromise hgoes).2 _ htake, h.waiting, by rw [hafter]; exact hgoes.made, .inl ⟨hgoes.running, hgoes.runs⟩⟩
  | @constant first rest target m' v m'' hpend ho hr hpromise hstore =>
    obtain ⟨hd, s₂, hop, hruns, _⟩ := h.head ho
    obtain ⟨name, rfl⟩ := request_constant hr
    obtain ⟨h₁, h₂, h₃, rfl⟩ := constant_checked (c := p.ctx k.function o) hop
    exact ⟨o, _, h.known, (finish_sound (h.computed hpend hpromise) hs hpromise.whole h₂ h₃ h₁).2 _ hstore, h.waiting, MadeOk.called (c := p.ctx k.function o) h.made (.refl _) target,
      .inl ⟨hd, hruns fun _ h' => by rw [hr] at h'; cases h'⟩⟩
  | @back f fs v m' hpend ho hl hcallers hv htake =>
    obtain ⟨o', s', given', ⟨_, h₂⟩, h₁, h₇, h₈, _, hgoal⟩ := h.returns hp ho hl hcallers hv
    exact ⟨o', _, ⟨_, h₂⟩, hgoal _ htake, h₁, h₈, .inl ⟨rfl, h₇⟩⟩
  | done hpend ho hl hc =>
    exact ⟨o, s, h.known, h.inv, h.waiting, h.made, .inr ⟨rfl, hc, ho, hl, h.atReturn hp ho hl⟩⟩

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
  | @captured first rest id ho hin hne =>
    obtain ⟨_, _, _, _, _, _, hclear⟩ := h.head ho
    simp only [Op.isClear, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hclear
    obtain ⟨⟨hlive, hstale⟩, hcarries⟩ := hclear.1 id hin
    obtain ⟨_, _, h₃⟩ := h.made id hne
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
    have := (h₃ ⟨by simpa using hlive, by simpa using hstale⟩).1 q hq
    have : Mir.carries s ⟨some id, []⟩ = true := by
      simp only [Mir.carries, State.carries, List.any_eq_true]
      exact ⟨_, this, by simp⟩
    rw [this] at hcarries; cases hcarries
  | @args first rest args n hpend ho hr he =>
    rcases hr with hr | ⟨target, symbol, hr⟩
    · obtain ⟨_, s₁, hop, _, hcov, _, hclear⟩ := h.head ho
      obtain ⟨target, rfl⟩ := request_panic hr
      obtain ⟨params, s₂, changed, read, hc, hapart⟩ := panic_checked (c := (p.ctx k.function o)) hop
      simp only [Op.isClear, Bool.and_eq_true] at hclear
      -- Nothing is lent.
      obtain ⟨he', hok'⟩ := args_sound h.inv hs k.made (by simpa [Op.isCovered, hr] using hcov) n hc
      have hnone : ∀ place, Arg.mut place ∉ args.map (fun arg : Arg => arg.plain (p.context k.function) k.made) ++
          ((args.flatMap fun arg : Arg => arg.along (p.context k.function) k.made).map (fun q : Nat × Place => q.2) ++ []).map Arg.mut := by
        intro place hin
        have hplain := List.all_eq_true.mp hclear.2
        rcases List.mem_append.mp hin with h' | h'
        · obtain ⟨arg, ha, h'⟩ := List.mem_map.mp h'
          have := hplain arg ha
          cases arg <;> first | (cases h'; done) | (cases this; done)
        · obtain ⟨q, hq, _⟩ := List.mem_map.mp h'
          rw [List.append_nil] at hq
          obtain ⟨x, hx, _⟩ := List.mem_map.mp hq
          obtain ⟨arg, ha, hx⟩ := List.mem_flatMap.mp hx
          have := hplain arg ha
          cases arg <;> first | (simp [Arg.along] at hx; done) | (cases this; done)
      refine (handOver_sound (c := p.ctx k.function o) (others := []) hs k.made n he' hok' rfl (fun place h' => absurd h' (hnone place)) ?_
        fun _ _ d h' => absurd h' (hnone d)).1 _ he rfl
      have : ∀ l : List Arg, (∀ place, Arg.mut place ∉ l) → l.filterMap (·.mut?) = [] := by
        intro l hl
        refine List.filterMap_eq_nil_iff.mpr fun arg ha => ?_
        cases arg <;> first | rfl | exact absurd ha (hl _)
      rw [this _ hnone]; exact .nil
    · obtain ⟨_, _, _, _, _, _, _, hargs, _⟩ := h.args ho hr n
      exact hargs _ he rfl
  | promise hpend ho hr ha hpromise htake =>
    obtain ⟨s₁, read, hgoes, _, hread, hok⟩ := h.outside ho hr _
    obtain ⟨out, hhanded, hm⟩ := hok _ _ _ ha
    exact (h.promised hpend hhanded hm hread hpromise hgoes).1 _ htake rfl
  | unknown ho hr hf hcaptures =>
    obtain ⟨_, s₁, hop, _, _, hkeeps, _⟩ := h.head ho
    have := request_call hr; subst this
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hempty⟩ := call_checked (c := (p.ctx k.function o)) hop (by simpa [Op.keepsPointers] using hkeeps)
    have hempty : ((p.captures _).getD []).isEmpty = true := hempty
    rw [hp.captures _ _ hf] at hempty
    exact hcaptures (by simpa using hempty)
  | callee hpend ho hr he => exact (h.inside ho hr).1 _ he rfl
  | code hpend ho hr hv he => exact ((h.inside ho hr).2 _ hv).1 _ he rfl
  | apply hpend ho hr hv hcode hf he => exact (((h.inside ho hr).2 _ hv).2 _ _ _ hcode _).1 _ he rfl
  | applyOutside hpend ho hr he =>
    obtain ⟨_, _, _, _, herr, _⟩ := h.outsideValue ho hr _
    exact herr _ he rfl
  | constant hpend ho hr hpromise hstore =>
    obtain ⟨hd, s₂, hop, hruns, _⟩ := h.head ho
    obtain ⟨name, rfl⟩ := request_constant hr
    obtain ⟨h₁, h₂, h₃, rfl⟩ := constant_checked (c := p.ctx k.function o) hop
    exact (finish_sound (h.computed hpend hpromise) hs hpromise.whole h₂ h₃ h₁).1 _ hstore rfl
  | back hpend ho hl hcallers hv hresume =>
    obtain ⟨_, _, _, _, _, _, _, herr, _⟩ := h.returns hp ho hl hcallers hv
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
  have hnone : (p.context f).function.captures = [] := hcaptures
  have hstart := enter_sound (c := nobody) (f := p.context f) (args := []) (read := []) (vs := []) (captured := []) (out := []) (extra := fun _ => 0) hgood
    (by simpa [capturedOwners] using Passed.nil hI hs) (by rw [show (p.context f).function.signature.params = [] from hparams]; rfl)
    (fun _ h => by simp at h) (by rw [hnone]; rfl) (fun _ _ _ _ h => by simp at h)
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
  refine ⟨_, first.entry, ⟨symbol, hf⟩, enough_sound (c := p.ctx f _) hstart (simple_ctx _ _) he, .nil rfl (fun i q h => ?_) ⟨hparams, hcaptures⟩, nothing_made _ _, .inl ⟨rfl, hp.runs hf (by rw [hfirst]; simp)⟩⟩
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
        · exact h.inv.rest hrest hj hne (fun hpointer => by
            rcases hgood.pointers j hj hpointer with h' | h'
            · rw [show (p.context k.function).function.signature.params = [] from hnone.1] at h'; simp at h'
            · rw [show (p.context k.function).function.captures = [] from hnone.2] at h'; simp at h') a
      simp only [List.count_nil] at hc
      have hc' : k.mem.count a = sum ((p.context k.function).width + o.count) (ownersIn (p.ctx k.function o) k.mem a) + sum k.mem.size (ownersAt k.mem a) := by
        have := hc; omega
      rw [hc', this]

/-- The program that is in a module, where pointers that are variables are names for places. Functions that the proof is not about only have to keep their `Promise`. -/
def Module.program (m : Module) : Program where
  types := m.types
  signatures := (m.signatures.lookup ·)
  captures := fun symbol => (m.functions.find? (·.symbol = symbol)).map fun f => f.captures.map (f.locals.getD · default)
  functions symbol := ((m.functions.find? (·.symbol = symbol)).filter m.isCovered).map (·.withoutNames)

/-- **If `mircheck` finds no mistake in a module, the theorems are about its program.** -/
theorem Module.accepted {m : Module} (h : m.check = []) : m.program.Accepted := by
  simp only [Module.check, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filterMap_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨htypes, hfunctions⟩ := h
  have found : ∀ {symbol g}, m.program.functions symbol = some g →
      ∃ f, m.functions.find? (·.symbol = symbol) = some f ∧ f.symbol = symbol ∧ g = f.withoutNames ∧ m.isCovered f = true ∧ m.checkFunction f = .ok () := by
    intro symbol g h
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.mp hf
    refine ⟨f, h₁, by simpa using List.find?_some h₁, rfl, h₂, ?_⟩
    have := hfunctions f (List.mem_of_find?_eq_some h₁)
    cases hc : m.checkFunction f with
    | ok u => rfl
    | error e => simp only [hc] at this; cases this
  have covered : ∀ {f : Function}, m.isCovered f = true → (m.context f.withoutNames).isCovered = true ∧ Mir.check (m.context f.withoutNames) = .ok () ∧
      f.withoutNames.signature = f.signature ∧ f.withoutNames.captures.map (f.withoutNames.locals.getD · default) = f.captures.map (f.locals.getD · default) := by
    intro f h
    simp only [Module.isCovered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
    refine ⟨h₁, ?_, h₃, h₄⟩
    obtain ⟨u, hu⟩ := isOk_ok h₂
    exact hu
  refine ⟨fun symbol g h => ?_, fun symbol g h => ?_, fun symbol g h => ?_, fun symbol g h => ?_, fun ty h => ?_⟩
  · obtain ⟨f, _, _, rfl, h₄, _⟩ := found h
    exact (covered h₄).2.1
  · obtain ⟨f, _, _, rfl, h₄, _⟩ := found h
    exact (covered h₄).1
  · obtain ⟨f, _, rfl, rfl, h₄, h₅⟩ := found h
    obtain ⟨_, h₆, _⟩ := ok_bind h₅
    rw [(covered h₄).2.2.1]
    simpa using ok_unless h₆
  · obtain ⟨f, h₁, _, rfl, h₄, _⟩ := found h
    show (m.functions.find? _).map _ = _
    rw [h₁, (covered h₄).2.2.2]; rfl
  · show (m.types.getD ty default).counted = false
    have h : (m.types.getD ty default).size = 0 := h
    by_cases hlt : ty < m.types.size
    · have hget : m.types.getD ty default = m.types[ty] := by simp [Array.getD, hlt]
      rw [hget] at h ⊢
      have := htypes m.types[ty] (by simp)
      simpa [h] using this
    · simp [Array.getD, hlt]; rfl

end Mir
