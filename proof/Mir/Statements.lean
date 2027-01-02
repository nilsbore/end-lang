import Mir.Operands

/-!
Statements that make values, give them to variables and put them into places.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

/-- Something new on the heap, which nobody knows yet. -/
theorem Inv.alloc {v : V} (h : Inv c (fun a => extra a + occ a v) m s) (hd : v.isData = true) :
    Inv c (fun a => extra a + occ a (.ref (m.alloc v).2)) (m.alloc v).1 s := by
  obtain ⟨h₁, h₂, h₃, _⟩ := alloc_effect h.counts hd
  have hcount : ∀ {b}, m.count b = 1 → (m.alloc v).1.count b = 1 := by
    intro b hb
    obtain ⟨o, ho⟩ := h.counts.there (a := b) (by omega)
    simp only [Mem.count] at hb ⊢
    rw [h₃ b (h.counts.inside ho)]; exact hb
  exact h.counted (respects_more h.on rfl (fun _ _ _ _ _ hl => hl.more h₂) (fun w _ hs q r b e hb => hcount (hs.2 q r b e hb))
    fun w l _ hf q r b e hb => hcount (follow_counts hf q r b e hb)) rfl h₁

theorem build_sound {id : Nat} {v : V} (h : Inv c (fun a => extra a + occ a v) m s) (hd : v.isData = true) :
    Inv c (fun a => extra a + occ a (m.build c id v).2) (m.build c id v).1 s ∧ (m.build c id v).1.pending = m.pending ∧ (m.build c id v).2.isData = true := by
  unfold Mem.build
  split
  · exact ⟨h.alloc hd, rfl, rfl⟩
  · exact ⟨h, rfl, hd⟩

theorem buildList_sound {id : Nat} {v : V} (h : Inv c (fun a => extra a + occ a v) m s) (hd : v.isData = true) :
    Inv c (fun a => extra a + occ a (m.buildList c id v).2) (m.buildList c id v).1 s ∧ (m.buildList c id v).1.pending = m.pending ∧ (m.buildList c id v).2.isData = true := by
  unfold Mem.buildList
  split
  · exact ⟨h.alloc hd, rfl, rfl⟩
  · exact ⟨h, rfl, hd⟩

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} : a ∈ l.eraseDups ↔ a ∈ l := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have := ih _ (by subst hn; exact Nat.lt_succ_of_le (List.length_filter_le (fun x => !x == b) l)) (l := l.filter fun x => !x == b) rfl
      rw [List.eraseDups_cons, List.mem_cons, List.mem_cons, this, List.mem_filter]
      by_cases hab : a = b <;> simp [hab]

/-- What the checker knows after a variable has got a value. -/
def assigned (c : Context) (s : State) (target : Nat) (loans : List Loan) : State :=
  (((endLoans c s target).forget target).without target).with' target loans.eraseDups

/-- **The end of every statement that gives a variable a value.** It is enough to know about the value what is true without the variable. -/
theorem assign_sound {given : Nat → Nat} (h : Inv c given m s) {t : Nat} {loans : List Loan} {v : V} (ht : t < c.width) (hfree : c.isOwner t = true → t ∉ s.live)
    (hroots : ∀ l ∈ loans, ∀ x, l.place.root = some x → x ≠ t ∧ Usable ((endLoans c s t).forget t) x)
    (hnew : ∀ s₀, Less c s s₀ → (∀ l ∈ loans, ∀ x, l.place.root = some x → Usable s₀ x) → New c m s₀ t v loans.eraseDups)
    (hcount : ∀ a, given a = extra a + if (c.var t).kind = .owned then occ a v else 0) :
    Inv c extra (m.setLoc (c.slot t) (some v)) (assigned c s t loans) := by
  have hend : Less c s (endLoans c s t) :=
    ⟨(invalidate_spec _ _ _).1, invalidate_loans _ _ _, fun h => ⟨invalidate_linked _ _ _ fun x l z hx hl hz => .inl (h.linked x l z hx hl hz), invalidate_valid _ _ _ h.valid⟩⟩
  have h₁ := hend.trans (less_forget _ t)
  have h₀ : Less c s (((endLoans c s t).forget t).without t) := by
    have hw := without_weaker ((endLoans c s t).forget t) t
    refine ⟨⟨⟨fun x h => h₁.live x (hw.live x h), fun x h => h₁.usable x (hw.usable x h), fun x l hx hl => hw.loans x l hx (h₁.loans x l (hw.usable x hx) hl),
      fun x h => h₁.alone x (hw.alone x h), fun x h => h₁.cases x (hw.cases x h)⟩, fun x ho hx => ?_⟩, fun l hl => h₁.fewer l (of_filter hl), fun ht => ?_⟩
    · refine List.mem_filter.mpr ⟨h₁.owners x ho hx, ?_⟩
      have : x ≠ t := by rintro rfl; exact hfree ho hx
      simpa using this
    · refine without_tidy (h₁.tidy ht) (fun x l hx hl hr => ?_) forget_mentions
      exact (endLoans_spec (c := c) s t).2 x l (hend.fewer _ hl) hx hr
  have hus : ∀ l ∈ loans, ∀ x, l.place.root = some x → Usable (((endLoans c s t).forget t).without t) x :=
    fun l hl x hx => usable_without.mpr (hroots l hl x hx)
  refine (h.less h₀).assign ht ?_ ?_ ?_ (hnew _ h₀ hus) hcount
  · intro h'; have := (List.mem_filter.mp h').2; simp at this
  · intro h'; have := (List.mem_filter.mp h').2; simp at this
  · intro l hl; simpa using (List.mem_filter.mp hl).2

/-- Data that nobody else owns. -/
theorem new_data (h : Inv₀ c extra m s) {t : Nat} {v : V} {loans : List Loan} (hroots : ∀ l ∈ loans, ∀ x, l.place.root = some x → Usable s x) (hd : v.isData = true)
    (hk : (c.var t).kind = .owned ∨ v.refs = []) (hp : c.isPointer t = false) (hbits : c.counted (c.var t).ty = false → v.isBits = true) : New c m s t v loans := by
  refine ⟨fun h => ?_, fun _ => .inl (.inl hd), fun _ => hbits, hroots, by simp [data_addrs hd], by simp [data_addrs hd], ?_, seen_data h hd, fun h => ?_⟩
  · rw [hp] at h; cases h
  · intro u hu
    simp only [sourcesOf, data_views hd, List.append_nil] at hu
    rcases hk with hk | hk
    · simp [hk] at hu
    · split at hu
      · simp only [List.mem_singleton] at hu; subst hu; exact .inl hk
      · cases hu
  · rw [hp] at h; cases h

theorem store_ok {id : Nat} {v : V} (hfree : c.isOwner id = true → m.loc (c.slot id) = none) :
    (∀ e, m.store c id v = .error e → e ≠ .memory) ∧ ∀ m', m.store c id v = .ok m' →
      m' = m.setLoc (c.slot id) (some v) ∧ (c.isPointer id = false → c.counted (c.var id).ty = false → v.isBits = true) := by
  constructor
  · intro e h
    rcases run_error h with h | ⟨_, _, h⟩
    · exact fits_error h
    · rcases run_error h with h | ⟨_, _, h⟩
      · obtain ⟨h₁, _⟩ := need_error h
        cases ho : c.isOwner id with
        | false => simp [ho] at h₁
        | true => simp [ho, hfree ho] at h₁
      · exact (run_no_error h).elim
  · intro m' h
    obtain ⟨_, hb, h⟩ := run_ok h
    obtain ⟨_, _, h⟩ := run_ok h
    exact ⟨(run_pure h).symm, fun h₁ h₂ => fits_ok hb (by simp [h₁, h₂])⟩

end Mir
