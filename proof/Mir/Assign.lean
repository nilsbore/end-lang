import Mir.Sound

/-!
Giving a variable a new value.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- Something new on the heap, instead of the value that somebody had. -/
theorem Inv.alloc {v : V} (h : Inv c (fun a => extra a + occ a v) m s) (hs : Simple c) (hwhole : v.whole = true) :
    Inv c (fun a => extra a + occ a (.ref (m.alloc v).2)) (m.alloc v).1 s := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := alloc_effect h.counts
  have holds : ∀ {id p w}, Holds m id p w → Holds (m.alloc v).1 id p w := fun hv => hv.more h₂
  have one : ∀ b, m.count b = 1 → (m.alloc v).1.count b = 1 := by
    intro b hc
    obtain ⟨o, ho⟩ := h.counts.there (a := b) (by omega)
    rw [← hc]
    simp only [Mem.count]
    rw [h₃ b (h.counts.inside ho)]
  have haround : Around c (m.alloc v).1 := h.around.keep (fun _ _ => rfl) (fun _ _ _ _ _ => holds) fun _ _ _ _ _ _ b _ _ => one b
  refine ⟨⟨h₁, h.bound, h.owned, h.pointers, h.dead, h.bits, ?_, haround, ?_,
    h.casesKeep (fun _ h => h) (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ => holds⟩,
    h.holesKeep hs haround fun l hl => ?_⟩
  · intro id hu hk
    obtain ⟨w, hw, hc⟩ := h.borrowed id hu hk
    refine ⟨w, hw, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (holds h₃)
    | place r path p h₁ h₂ h₃ h₄ h₅ h₆ => exact .place r path p h₁ h₂ h₃ h₄ (holds h₅) h₆
    | left r p h₁ h₂ h₃ h₄ h₅ h₆ => exact .left r p h₁ h₂ h₃ h₄ h₅ (holds h₆)
  · intro q hq
    obtain ⟨i, p, hi, hr, hk, hfit, hsole⟩ := h.alone q hq
    exact ⟨i, p, hi, hr, hk, hfit.still fun _ _ _ => rfl, hsole.keep fun q₁ r b _ hb hc => ⟨holds hb, one b hc⟩⟩
  · -- There is nothing missing in what is new.
    obtain ⟨w, hw, hg⟩ := at_ok hl
    obtain ⟨base, k⟩ := l
    cases base with
    | var j => exact at_of (m := m) (loc := ⟨.var j, k⟩) hw hg
    | obj b =>
      by_cases hb : b = m.size
      · subst hb
        simp only [Mem.content, h₄, Option.map_some, Option.some.injEq] at hw
        subst hw
        have := get_whole hwhole hg
        simp [whole] at this
      · refine at_of (m := m) (loc := ⟨.obj b, k⟩) (w := w) ?_ hg
        simpa [Mem.content, Mem.alloc, Mem.setObj, hb] using hw

/-- Where the value of a variable that only borrows comes from, before the variable has it. -/
inductive Source (c : Ctx) (m : Mem) (s : State) (loans : Loans) (v : V) : Prop where
  | bits : (∀ a, occ a v = 0) → Source c m s loans v
  | lent (r : Nat) (p : List Step) : c.isRoot r → Lent c r p → Holds m r p v → Source c m s loans v
  | place (r : Nat) (path p : List Step) : ⟨.like, ⟨some r, path⟩⟩ ∈ loans → r < c.width → (c.var r).kind ≠ .borrowed → Fits anyIndex path p →
      Holds m r p v → (∀ q ∈ s.alone, Place.contains ⟨some r, path⟩ q = false) → Source c m s loans v
  | left (r : Nat) (p : List Step) : r < c.width → (c.var r).kind = .pointer → r ∉ s.live → (∀ q ∈ s.alone, q.root ≠ some r) → simple p → Holds m r p v →
      Source c m s loans v

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) : a ∈ l.eraseDups := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => cases h
    | cons b l =>
      rw [List.eraseDups_cons]
      by_cases hab : a = b
      · simp [hab]
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h hab
        · refine List.mem_cons_of_mem _ (ih _ ?_ (List.mem_filter.mpr ⟨h, by simp [hab]⟩) rfl)
          subst hn
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- After a variable has got a new value. -/
def assigned (c : Context) (s : State) (target : Nat) (loans : Loans) : State :=
  let s := (endLoans c s target).forget target
  { s with
    live := target :: s.live.filter (· ≠ target)
    stale := s.stale.filter (· ≠ target)
    loans := loans.eraseDups.map (target, ·) ++ s.loans.filter (·.1 ≠ target) }

theorem assign_sound {given : Nat → Nat} (h : Inv c given m s) (hs : Simple c) {target : Nat} {loans : Loans} {v : V}
    (hb : target < c.width) (hnp : (c.var target).kind ≠ .pointer) (hwhole : v.whole = true)
    (hfree : c.isOwner target = true → target ∉ s.live)
    (hcount : ∀ a, given a = extra a + if (c.var target).kind = .owned then occ a v else 0)
    (hbits : c.counted (c.var target).ty = false → ∀ a, occ a v = 0)
    (hsource : (c.var target).kind = .borrowed → Source c m s loans v) :
    Inv c extra (m.setLoc target (some v)) (assigned c s target loans) := by
  obtain ⟨hw, hend⟩ := endLoans_spec (c := c) s target
  have usable : ∀ x, x ≠ target → Usable (assigned c s target loans) x → Usable (endLoans c s target) x := by
    rintro x hx ⟨h₁, h₂⟩
    rcases List.mem_cons.mp h₁ with h₃ | h₃
    · exact absurd h₃ hx
    · exact ⟨of_filter h₃, fun h₄ => h₂ (List.mem_filter.mpr ⟨h₄, by simpa using hx⟩)⟩
  have holds : ∀ {r p w}, r ≠ target → Holds m r p w → Holds (m.setLoc target (some v)) r p w := by
    intro r p w hr hp
    refine hp.keep (· ≠ .var target) ?_ (fun _ _ _ _ => by simp) (by simpa using hr)
    intro base w hb hw
    cases base with
    | var j => have : j ≠ target := by simpa using hb
               simpa [Mem.content, Mem.setLoc, this] using hw
    | obj b => exact hw
  -- The variable had nothing that is counted.
  have old : ∀ a, ((m.loc target).map (occ a)).getD 0 = 0 ∨ (c.var target).kind ≠ .owned := by
    intro a
    by_cases hk : (c.var target).kind = .owned
    · left
      cases hc : c.counted (c.var target).ty with
      | true =>
        have ho : c.isOwner target = true := by simp [Context.isOwner, hk, hc]
        simp [h.dead target hb ho (hfree ho)]
      | false =>
        cases hl : m.loc target with
        | none => rfl
        | some w => simp [h.bits target w hb hc hl a]
    · exact .inr hk
  have haround : Around c (m.setLoc target (some v)) :=
    h.around.keep (fun i hi => by simp only [Mem.setLoc]; rw [if_neg (by omega)]) (fun r p v hr _ => holds (by omega)) fun _ _ _ _ _ _ _ _ _ h => h
  have live_ : ∀ {r}, r ≠ target → r ∉ s.live → r ∉ (assigned c s target loans).live := by
    intro r hr hl hin
    rcases List.mem_cons.mp hin with h' | h'
    · exact hr h'
    · exact hl (hw.live r (of_filter h'))
  refine ⟨⟨⟨h.counts.fresh, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, haround, ?_, ?_⟩, h.holesKeep hs haround fun l hl => ?_⟩
  · intro a
    have h₁ := h.counts.count a
    show m.count a = _
    rw [h₁, hcount a]
    by_cases hk : (c.var target).kind = .owned
    · have h₂ := owners_loc (c := c) (m := m) (v := some v) (w := m.loc target) (id := target) (Ctx.isRoot_own hb (by rw [hk]; nofun)) rfl a
      rcases old a with h₃ | h₃
      · rw [h₃] at h₂; simp [hk] at h₂ ⊢; omega
      · exact absurd hk h₃
    · have hr : ¬ c.isRoot target := by
        unfold Ctx.isRoot; rw [if_pos hb]
        cases h' : (c.var target).kind <;> simp_all
      rw [owners_loc_other hr]; simp [hk]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact h.bound x (hw.live x (of_filter hx))
  · intro x hx hk
    by_cases hne : x = target
    · exact ⟨v, by simp [Mem.setLoc, hne]⟩
    · rcases List.mem_cons.mp hx with h₃ | h₃
      · exact absurd h₃ hne
      · simpa [Mem.setLoc, hne] using h.owned x (hw.live x (of_filter h₃)) hk
  · intro x hxb hkx
    have hne : x ≠ target := by rintro rfl; exact hnp hkx
    simpa [Mem.setLoc, hne] using h.pointers x hxb hkx
  · intro x hxb ho hx
    have hne : x ≠ target := by rintro rfl; exact hx (by simp [assigned])
    simp only [Mem.setLoc, if_neg hne]
    refine h.dead x hxb ho fun hxs => hx (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw.owners x ho hxs, by simpa using hne⟩))
  · intro x w hx hc hw'
    by_cases hne : x = target
    · subst hne; simp [Mem.setLoc] at hw'; subst hw'; exact hbits hc
    · exact h.bits x w hx hc (by simpa [Mem.setLoc, hne] using hw')
  · intro x hu hk
    by_cases hne : x = target
    · subst hne
      refine ⟨v, by simp [Mem.setLoc], ?_⟩
      cases hsource hk with
      | bits h0 => exact .bits h0
      | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (holds (by have := h₂.outside; omega) h₃)
      | place r path p h₁ h₂ h₃ h₄ h₅ h₆ =>
        have hr : r ≠ x := by rintro rfl; rw [hk] at h₃; exact h₃ rfl
        refine .place r path p (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, mem_eraseDups h₁, rfl⟩))) h₂ h₃ h₄ (holds hr h₅) ?_
        intro q hq
        exact h₆ q (hw.alone q (of_filter hq))
      | left r p h₁ h₂ h₃ h₄ h₅ h₆ =>
        have hr : r ≠ x := by rintro rfl; exact hnp h₂
        exact .left r p h₁ h₂ (live_ hr h₃) (fun q hq => h₄ q (hw.alone q (of_filter hq))) h₅ (holds hr h₆)
    · have hu' := usable x hne hu
      obtain ⟨w, hxv, hc⟩ := h.borrowed x (hw.usable x hu') hk
      refine ⟨w, by simpa [Mem.setLoc, hne] using hxv, ?_⟩
      cases hc with
      | bits h0 => exact .bits h0
      | lent r p h₁ h₂ h₃ => exact .lent r p h₁ h₂ (holds (by have := h₂.outside; omega) h₃)
      | place r path p h₁ h₂ h₃ h₄ h₅ h₆ =>
        have hr : r ≠ target := by rintro rfl; exact hend x _ h₁ hu' rfl
        refine .place r path p (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hw.loans x _ hu' h₁, by simpa using hne⟩))) h₂ h₃ h₄ (holds hr h₅) ?_
        intro q hq
        exact h₆ q (hw.alone q (of_filter hq))
      | left r p h₁ h₂ h₃ h₄ h₅ h₆ =>
        have hr : r ≠ target := by rintro rfl; exact hnp h₂
        exact .left r p h₁ h₂ (live_ hr h₃) (fun q hq => h₄ q (hw.alone q (of_filter hq))) h₅ (holds hr h₆)
  · intro q hq
    have hne := forget_alone (s := endLoans c s target) hq
    obtain ⟨i, p, hi, h₁, h₂, h₃, h₄⟩ := h.alone q (hw.alone q (of_filter hq))
    refine ⟨i, p, hi, h₁, h₂, h₃.still fun j hj _ => ?_, h₄.keep fun q₁ r b _ hb hc => ⟨holds ?_ hb, hc⟩⟩
    · have := (List.mem_filter.mp hq).2
      simp only [Place.mentions, Bool.not_eq_true', Bool.or_eq_false_iff] at this
      have : j ≠ target := by rintro rfl; rw [← indexed_iff, this.2] at hj; cases hj
      simp [Mem.setLoc, this]
    · rintro rfl; exact hne hi
  · -- Facts about the variable were forgotten.
    intro f hf id hr hu
    have hm := (List.mem_filter.mp hf).2
    simp only [Place.mentions, hr, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Option.some.injEq] at hm
    have hne : id ≠ target := hm.1
    have hu' := usable id hne hu
    refine h.caseKeep (hw.cases f (of_filter hf)) hr (hw.usable id hu') (fun j hj => ?_) (fun _ => by simp [Mem.setLoc, hne]) fun r p₀ p w hfrom => holds ?_
    · have : j ≠ target := by rintro rfl; rw [hj] at hm; cases hm.2
      simp [Mem.setLoc, this]
    · rcases hfrom with ⟨rfl, _⟩ | ⟨_, _, hr' | ⟨_, path, h₁, _⟩ | ⟨_, h₁, _⟩⟩
      · exact hne
      · omega
      · rintro rfl; exact hend id _ h₁ hu' rfl
      · rintro rfl; exact hnp h₁
  · obtain ⟨w, hw', hg⟩ := at_ok hl
    obtain ⟨base, k⟩ := l
    cases base with
    | var j =>
      by_cases hj : j = target
      · subst hj
        simp only [Mem.content, Mem.setLoc, if_true, Option.some.injEq] at hw'
        subst hw'
        have := get_whole hwhole hg
        simp [whole] at this
      · exact at_of (m := m) (loc := ⟨.var j, k⟩) (by simpa [Mem.content, Mem.setLoc, hj] using hw') hg
    | obj b => exact at_of (m := m) (loc := ⟨.obj b, k⟩) hw' hg

/-- What the checker finds out about a new value, for all kinds of values except for borrowing. -/
def ValueSound (c : Ctx) (extra : Nat → Nat) (m : Mem) (s' : State) (target : Nat) (r : Run (Mem × V)) : Prop :=
  ((c.var target).kind = .owned ∨ c.counted (c.var target).ty = false ∨ ∀ m' v, r = .ok (m', v) → ∀ a, occ a v = 0) ∧
  (∀ e, r = .error e → e ≠ .memory) ∧
  ∀ m' v, r = .ok (m', v) → Inv c (fun a => extra a + occ a v) m' s' ∧ m'.pending = m.pending ∧ v.whole = true

theorem plain_sound (h : Inv c extra m s) (hs : Simple c) {i : Input} {llvm : String} (hc : Mir.plain c s i = .ok (s', llvm)) :
    (∀ e, m.input c i = .error e → e ≠ .memory) ∧ Inv c extra m s' := by
  obtain ⟨⟨s₁, ty⟩, h₁, h₂⟩ := ok_bind hc
  dsimp only at h₂
  split at h₂
  · have := ok_pure h₂; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    exact input_sound h hs h₁
  · cases h₂

/-- A number that comes from looking at one value. -/
theorem number_sound (h : Inv c extra m s') {target : Nat} {n : Int} {i : Input} (he : ∀ e, m.input c i = .error e → e ≠ .memory)
    {r : Run (Mem × V)} (hr : r = (m.input c i >>= fun _ => pure (m, .num n))) : ValueSound c extra m s' target r := by
  subst hr
  cases hi : m.input c i with
  | error e =>
    refine ⟨.inr (.inr fun _ _ h => by cases h), fun e' h' => ?_, fun _ _ h' => by cases h'⟩
    cases h'; exact he e hi
  | ok u =>
    refine ⟨.inr (.inr fun m' v h' => ?_), fun e' h' => (by cases h'), fun m' v h' => ?_⟩
    · cases h'; intro a; rfl
    · cases h'; exact ⟨by simpa [occ] using h, rfl, rfl⟩

end Mir
