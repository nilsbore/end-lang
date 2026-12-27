import Mir.Unique

/-!
The result: a function that the checker accepts never does anything wrong with memory, whatever its numbers and conditions are, and gives up
everything that it owns.
-/

namespace Mir
open V

variable {c : Context} {m : Mem} {s s' : State} {extra : Nat → Nat}

theorem op_sound (h : Inv c extra m s) (hs : Simple c) {o : Op} (hp : o.isSimple = true) (n : Int) (hc : Mir.op c s o = .ok s') :
    (∀ e, m.op c n o = .error e → e = .types) ∧ ∀ m', m.op c n o = .ok m' → Inv c extra m' s' := by
  cases o with
  | assign target v => exact assignment_sound h hs hp n hc
  | replace place v => exact replace_sound h hs hp n hc
  | unique place => exact unique_sound h hs hp n hc
  | release id => exact release_sound h hs n hc

/-- Counting those that were given up changes nothing that the checker knows about. -/
theorem settle_sound (h : Inv c extra m s) : (∀ e, m.settle = .error e → e = .types) ∧ ∀ m', m.settle = .ok m' → Inv c extra m' s := by
  cases hp : m.pending with
  | nil =>
    simp only [Mem.settle, hp]
    exact ⟨fun e h' => (by cases h'), fun m' h' => by cases h'; exact h⟩
  | cons b rest =>
    obtain ⟨m', h₁, h₂, h₃, h₄, h₅⟩ := settle_effect h.counts hp
    rw [h₁]
    refine ⟨fun e h' => (by cases h'), fun m'' h' => ?_⟩
    cases h'
    refine ⟨h₂, h.bound, fun id hl hk => by rw [h₃]; exact h.owned id hl hk, fun id ho hl => by rw [h₃]; exact h.dead id ho hl,
      fun id v hl hc hv => h.bits id v hl hc (by rw [← h₃]; exact hv), ?_, ?_⟩
    · intro id hu hk
      obtain ⟨v, hv, hc⟩ := h.borrowed id hu hk
      refine ⟨v, by rw [h₃]; exact hv, ?_⟩
      cases hc with
      | bits h0 => exact .bits h0
      | lent r p e₁ e₂ e₃ => exact .lent r p e₁ e₂ (h₄ _ _ _ e₁ e₃)
      | place r p e₁ e₂ e₃ e₄ e₅ e₆ => exact .place r p e₁ e₂ e₃ e₄ (h₄ _ _ _ e₂ e₅) e₆
    · intro q hq
      obtain ⟨i, hi, e₁, e₂, e₃, hsole⟩ := h.alone q hq
      refine ⟨i, hi, e₁, e₂, e₃, hsole.keep fun q₁ r a _ hb hone => ⟨h₄ _ _ _ e₁ hb, ?_⟩⟩
      -- It has only one owner, so nobody has given it up.
      have : a ≠ b := by
        rintro rfl
        obtain ⟨l, hf, hv⟩ := hb
        obtain ⟨w, hw, hg⟩ := at_ok hv
        have h₆ := ownersOf_le' (root_of_follow h.counts e₁ hf hv) hw a
        have h₇ : 1 ≤ occ a w := by have := occ_get hg a; simpa [occ] using this
        have h₈ := h.counts.count a
        have h₉ : 1 ≤ m.pending.count a := by rw [hp]; simp
        omega
      rw [h₅ a this]; exact hone

theorem leaveOut_spec {id : Nat} (hk : (c.var id).kind ≠ .owned) :
    (∀ x, x ∈ (leaveOut c s id).live ↔ x ∈ s.live ∧ x ≠ id) ∧ (leaveOut c s id).stale = s.stale ∧
      (∀ p ∈ (leaveOut c s id).alone, p ∈ s.alone) ∧
      ∀ x k r p, x ≠ id → r ≠ id → (x, ⟨k, ⟨some r, p⟩⟩) ∈ s.loans → (x, ⟨k, ⟨some r, p⟩⟩) ∈ (leaveOut c s id).loans := by
  refine ⟨fun x => by simp [leaveOut, State.forget], rfl, fun p h => of_filter h, fun x k r p hx hr h => ?_⟩
  simp only [leaveOut, if_neg hk]
  refine List.mem_flatMap.mpr ⟨(x, ⟨k, ⟨some r, p⟩⟩), List.mem_filter.mpr ⟨h, by simpa using hx⟩, ?_⟩
  simp [hr]

/-- Leaving out variables that own nothing. -/
theorem Inv.leaveOut (h : Inv c extra m s) (_ : Simple c) {id : Nat} (hk : (c.var id).kind ≠ .owned) : Inv c extra m (leaveOut c s id) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := leaveOut_spec (s := s) hk
  have usable : ∀ x, Usable (Mir.leaveOut c s id) x → Usable s x ∧ x ≠ id := by
    rintro x ⟨hx, hst⟩
    exact ⟨⟨((h₁ x).mp hx).1, by rw [h₂] at hst; exact hst⟩, ((h₁ x).mp hx).2⟩
  refine ⟨h.counts, fun x hx => h.bound x ((h₁ x).mp hx).1, fun x hx => h.owned x ((h₁ x).mp hx).1, fun x ho hx => ?_, h.bits, ?_, fun p hp => h.alone p (h₃ p hp)⟩
  · refine h.dead x ho fun hxs => hx ((h₁ x).mpr ⟨hxs, ?_⟩)
    rintro rfl; rw [not_owner hk] at ho; cases ho
  · intro x hu hkx
    obtain ⟨hu', hne⟩ := usable x hu
    obtain ⟨v, hv, hc⟩ := h.borrowed x hu' hkx
    refine ⟨v, hv, ?_⟩
    cases hc with
    | bits h0 => exact .bits h0
    | lent r p e₁ e₂ e₃ => exact .lent r p e₁ e₂ e₃
    | place r p e₁ e₂ e₃ e₄ e₅ e₆ =>
      refine .place r p (h₄ x _ r p hne ?_ e₁) e₂ e₃ e₄ e₅ fun q hq => e₆ q (h₃ q hq)
      rintro rfl; exact hk e₃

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
  obtain ⟨_, h₅, _⟩ := ok_bind hc
  have h₁ : ∀ x ∈ needed.live, x ∈ k.live := fun x hx => by simpa using ok_unless (ok_forAll h₁ x hx)
  have h₂ : ∀ x ∈ needed.live, x ∉ needed.stale → x ∉ k.stale := fun x hx hn => by
    have := ok_unless (ok_forAll h₂ x hx); simpa [hn] using this
  have h₃ : ∀ l ∈ k.loans, l.1 ∈ needed.live → l ∈ needed.loans := fun l hl hx => by
    have := ok_unless (ok_forAll h₃ l hl); simpa [hx] using this
  have h₄ : ∀ x ∈ k.live, c.isOwner x = true → x ∈ needed.live := fun x hx ho => by
    have := ok_unless (ok_forAll h₄ x hx); simpa [ho] using this
  have h₅ : ∀ p ∈ needed.alone, p ∈ k.alone := fun p hp => by simpa using ok_unless (ok_forAll h₅ p hp)
  exact h'.weaken ⟨h₁, fun x ho hx => h₄ x hx ho, fun x hu => ⟨h₁ x hu.1, h₂ x hu.1 hu.2⟩, fun x l hu hl => h₃ (x, l) hl hu.1, h₅⟩

/-! ## Whole functions -/

/-- What is true about a function while it runs. -/
inductive Fine' (c : Context) (extra : Nat → Nat) (k : Config) : Prop where
  | running (s s' : State) (last : Option Op) (next : List (Nat × State)) : Inv c extra k.mem s → k.isDone = false →
      Mir.ops c s k.ops = .ok s' → ending c s' last k.last = .ok next →
      (∀ t ∈ next, ∃ b, c.function.blocks[t.1]? = some b ∧ enough c t.2 b.entry = .ok ()) →
      (∀ o ∈ k.ops, o.isSimple = true) → k.last.isSimple = true → Fine' c extra k
  /-- Only the result is left. -/
  | returned (s : State) : Inv c extra k.mem s → k.isDone = true → k.ops = [] → k.last = .return →
      (∀ id ∈ s.live, id = c.function.result ∨ c.isOwner id = false) → Fine' c extra k

theorem isSimple_spec (h : c.function.isSimple = true) :
    Simple c ∧ ∀ b ∈ c.function.blocks, (∀ o ∈ b.ops, o.isSimple = true) ∧ b.end.isSimple = true := by
  simp only [Function.isSimple, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨_, h₁⟩, h₂⟩ := h
  refine ⟨⟨fun id => ?_⟩, fun b hb => ?_⟩
  · unfold Context.var
    by_cases hid : id < c.function.locals.length
    · have := (h₁ (c.function.locals[id]) (List.getElem_mem hid)).1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, Option.getD_some]
      cases hk : (c.function.locals[id]).kind with
      | owned => exact .inl rfl
      | borrowed => exact .inr rfl
      | pointer => rw [hk] at this; simp at this
    · have : c.function.locals[id]? = none := List.getElem?_eq_none (by omega)
      simp only [List.getD_eq_getElem?_getD, this, Option.getD_none]
      exact .inl rfl
  · have := h₂ b hb
    exact ⟨this.1, this.2⟩

theorem check_spec (h : Mir.check c = .ok ()) : ∃ first rest, c.function.blocks = first :: rest ∧ enough c (start c) first.entry = .ok () ∧
    forAll (fun (b, n) => (block c b).mapError (s!"block {n}: " ++ ·)) c.function.blocks.zipIdx = .ok () := by
  unfold Mir.check at h
  split at h
  · cases h
  · rename_i first rest hb
    obtain ⟨_, h₁, h₂⟩ := ok_bind h
    exact ⟨first, rest, hb, ok_mapError h₁, h₂⟩

theorem check_blocks (h : Mir.check c = .ok ()) : ∀ b ∈ c.function.blocks, Mir.block c b = .ok () := by
  obtain ⟨_, _, _, _, h⟩ := check_spec h
  intro b hb
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hb
  exact ok_mapError (ok_forAll h (c.function.blocks[n], n) (by simp [List.mem_zipIdx_iff_getElem?, hn]))

/-- At the start of a block that the checker has accepted. -/
theorem Fine'.enter (hcheck : Mir.check c = .ok ()) (hsimple : c.function.isSimple = true) {b : Block} (hb : b ∈ c.function.blocks)
    (h : Inv c extra m b.entry) : Fine' c extra ⟨b.ops, b.end, m, false⟩ := by
  have hblock := check_blocks hcheck b hb
  unfold Mir.block at hblock
  obtain ⟨s', h₁, h₂⟩ := ok_bind hblock
  obtain ⟨next, h₃, h₄⟩ := ok_bind h₂
  obtain ⟨_, hs⟩ := isSimple_spec hsimple
  refine .running b.entry s' b.ops.getLast? next h rfl h₁ h₃ (fun t ht => ?_) (hs b hb).1 (hs b hb).2
  have := ok_forAll h₄ t ht
  cases hbt : c.function.blocks[t.1]? with
  | none => simp only [hbt] at this; cases this
  | some b' => simp only [hbt] at this; exact ⟨b', rfl, ok_mapError this⟩

theorem Fine'.next (hcheck : Mir.check c = .ok ()) (hsimple : c.function.isSimple = true) {k k' : Config} (h : Fine' c extra k)
    (hstep : Next c k k') : Fine' c extra k' := by
  obtain ⟨hs, _⟩ := isSimple_spec hsimple
  cases h with
  | returned s h₁ h₂ h₃ h₅ h₄ =>
    cases hstep with
    | settle hp hm => exact .returned s ((settle_sound h₁).2 _ hm) h₂ h₃ h₅ h₄
    | op hp ho => rw [h₃] at ho; cases ho
    | jump _ _ hd => rw [h₂] at hd; cases hd
    | done => exact .returned s h₁ rfl h₃ h₅ h₄
  | running s s' last next h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    cases hstep with
    | settle hp hm => exact .running s s' last next ((settle_sound h₁).2 _ hm) h₂ h₃ h₄ h₅ h₆ h₇
    | @op first rest n m' hp ho hm =>
      rw [ho] at h₃ h₆
      simp only [Mir.ops] at h₃
      obtain ⟨s₁, e₁, e₂⟩ := ok_bind h₃
      exact .running s₁ s' last next ((op_sound h₁ hs (h₆ first (by simp)) n e₁).2 _ hm) h₂ e₂ h₄ h₅ (fun o ho => h₆ o (by simp [ho])) h₇
    | @jump target b hp ho hd hl hb =>
      rw [ho] at h₃
      have := ok_pure h₃; subst this
      have hmem : b ∈ c.function.blocks := List.mem_of_getElem? hb
      -- What holds at the end is enough for the block.
      have : ∃ s₂, Inv c extra k.mem s₂ ∧ (target, s₂) ∈ next := by
        rcases hl with hl | ⟨other, v, hl, _⟩
        · rw [hl] at h₄
          have := ok_pure h₄; subst this
          exact ⟨s, h₁, by simp⟩
        · rcases hl with hl | hl <;>
          · rw [hl] at h₄
            simp only [ending] at h₄
            obtain ⟨⟨s₂, llvm⟩, e₁, e₂⟩ := ok_bind h₄
            obtain ⟨_, _, e₃⟩ := ok_bind e₂
            have := ok_pure e₃; subst this
            exact ⟨s₂, (plain_sound h₁ hs e₁).2, by simp⟩
      obtain ⟨s₂, hI, hin⟩ := this
      obtain ⟨b', hb', he⟩ := h₅ _ hin
      dsimp only at hb'
      rw [hb] at hb'; cases hb'
      have := Fine'.enter hcheck hsimple hmem (enough_sound hI hs he)
      simpa [h₂] using this
    | done hp ho hl =>
      rw [ho] at h₃
      have := ok_pure h₃; subst this
      rw [hl] at h₄
      simp only [ending] at h₄
      obtain ⟨_, _, e₁⟩ := ok_bind h₄
      have hg : c.function.signature.givesMut = false := by
        simp only [Function.isSimple, Bool.and_eq_true] at hsimple
        simpa using hsimple.1.1.2
      rw [hg] at e₁
      simp only [Bool.false_eq_true, if_false] at e₁
      obtain ⟨_, _, e₂⟩ := ok_bind e₁
      obtain ⟨_, e₃, _⟩ := ok_bind e₂
      refine .returned s h₁ rfl ho hl fun id hid => ?_
      have := ok_unless (ok_forAll e₃ id hid)
      simpa using this

theorem Fine'.right (hsimple : c.function.isSimple = true) {k : Config} (h : Fine' c extra k) : ¬ GoesWrong c k := by
  obtain ⟨hs, _⟩ := isSimple_spec hsimple
  intro hw
  cases hw with
  | settle he =>
    cases h with
    | running s _ _ _ h₁ => cases (settle_sound h₁).1 _ he
    | returned s h₁ => cases (settle_sound h₁).1 _ he
  | @op first rest n hp ho he =>
    cases h with
    | returned s _ _ h₃ => rw [h₃] at ho; cases ho
    | running s s' last next h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      rw [ho] at h₃ h₆
      simp only [Mir.ops] at h₃
      obtain ⟨s₁, e₁, _⟩ := ok_bind h₃
      cases (op_sound h₁ hs (h₆ first (by simp)) n e₁).1 _ he
  | condition hp ho hl he =>
    cases h with
    | returned s h₁ h₂ h₃ h₅ h₄ => rw [h₅] at hl; cases hl
    | running s s' last next h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      rw [ho] at h₃
      have := ok_pure h₃; subst this
      rw [hl] at h₄
      simp only [ending] at h₄
      obtain ⟨⟨s₂, llvm⟩, e₁, _⟩ := ok_bind h₄
      cases (plain_sound h₁ hs e₁).1 _ he

/-- What a function finds when it is called: its parameters have values, others have none, and every object counts its owners.
`extra` are the owners that only the caller knows about. -/
structure Called (c : Context) (extra : Nat → Nat) (m : Mem) : Prop where
  counts : Counts c m extra
  /-- The parameters are variables, which the parser makes sure of. -/
  known : ∀ id, c.isGiven id = true → id < c.function.locals.length
  given : ∀ id, c.isGiven id = true → ∃ v, m.loc id = some v
  /-- There is only one value without any size, and that is there from the start. -/
  others : ∀ id, c.isGiven id = false → ((c.type (c.var id).ty).size = 0 ∧ m.loc id = some .nil) ∨ ((c.type (c.var id).ty).size ≠ 0 ∧ m.loc id = none)
  /-- What has no size has nothing that is counted. -/
  empty : ∀ id, (c.type (c.var id).ty).size = 0 → c.counted (c.var id).ty = false
  bits : ∀ id v, id < c.function.locals.length → c.counted (c.var id).ty = false → m.loc id = some v → ∀ a, occ a v = 0

theorem start_sound (h : Called c extra m) : Inv c extra m (start c) := by
  have live : ∀ id, id ∈ (start c).live ↔ id < c.function.locals.length ∧
      (c.isGiven id = true ∨ ((c.type (c.var id).ty).size = 0 ∧ (c.var id).kind = .owned)) := by
    intro id; simp [start]
  refine ⟨h.counts, fun id hl => ((live id).mp hl).1, ?_, ?_, h.bits, ?_, ?_⟩
  · intro id hl hk
    obtain ⟨h₁, h₂⟩ := (live id).mp hl
    by_cases hg : c.isGiven id = true
    · exact h.given id hg
    · rcases h₂ with h₂ | h₂
      · exact absurd h₂ hg
      · rcases h.others id (by simpa using hg) with h₃ | h₃
        · exact ⟨_, h₃.2⟩
        · exact absurd h₂.1 h₃.1
  · intro id ho hl
    have hc : c.counted (c.var id).ty = true := by simp only [Context.isOwner, Bool.and_eq_true] at ho; exact ho.2
    have hsize : (c.type (c.var id).ty).size ≠ 0 := fun h' => by rw [h.empty id h'] at hc; cases hc
    by_cases hg : c.isGiven id = true
    · exact absurd ((live id).mpr ⟨h.known id hg, .inl hg⟩) hl
    · rcases h.others id (by simpa using hg) with h₃ | h₃
      · exact absurd h₃.1 hsize
      · exact h₃.2
  · intro id hu hk
    obtain ⟨h₁, h₂⟩ := (live id).mp hu.1
    have hg : c.isGiven id = true := by
      rcases h₂ with h₂ | h₂
      · exact h₂
      · rw [hk] at h₂; cases h₂.2
    obtain ⟨v, hv⟩ := h.given id hg
    exact ⟨v, hv, .lent id [] ⟨h₁, .inr hg⟩ hk (Holds.start hv)⟩
  · intro p hp; simp [start] at hp

/-- **A function that the checker accepts never does anything wrong with memory.** -/
theorem never_wrong (hcheck : Mir.check c = .ok ()) (hsimple : c.function.isSimple = true) (hcalled : Called c extra m)
    {first : Block} {rest : List Block} (hfirst : c.function.blocks = first :: rest) {k : Config}
    (hsteps : Steps c ⟨first.ops, first.end, m, false⟩ k) : ¬ GoesWrong c k := by
  obtain ⟨hs, _⟩ := isSimple_spec hsimple
  have : Fine' c extra k := by
    induction hsteps with
    | refl =>
      obtain ⟨first', _, hf, he, _⟩ := check_spec hcheck
      rw [hfirst] at hf; cases hf
      exact Fine'.enter hcheck hsimple (by rw [hfirst]; simp) (enough_sound (start_sound hcalled) hs he)
    | step _ hn ih => exact ih.next hcheck hsimple hn
  exact this.right hsimple

/-- **When it returns, it has given up everything that it owned, except for its result.** Each object that is left counts exactly the owners
that the caller, the result and other objects have. -/
theorem never_leaks (hcheck : Mir.check c = .ok ()) (hsimple : c.function.isSimple = true) (hcalled : Called c extra m)
    {first : Block} {rest : List Block} (hfirst : c.function.blocks = first :: rest) {k : Config}
    (hsteps : Steps c ⟨first.ops, first.end, m, false⟩ k) (hdone : k.isDone = true) :
    Counts c k.mem extra ∧ ∀ id, c.isOwner id = true → id ≠ c.function.result → k.mem.loc id = none := by
  obtain ⟨hs, _⟩ := isSimple_spec hsimple
  have : Fine' c extra k := by
    induction hsteps with
    | refl => cases hdone
    | step hab hn ih =>
      rename_i a b
      -- Every step before that was fine as well.
      have hall : ∀ {k}, Steps c ⟨first.ops, first.end, m, false⟩ k → Fine' c extra k := by
        intro k hk
        induction hk with
        | refl =>
          obtain ⟨first', _, hf, he, _⟩ := check_spec hcheck
          rw [hfirst] at hf; cases hf
          exact Fine'.enter hcheck hsimple (by rw [hfirst]; simp) (enough_sound (start_sound hcalled) hs he)
        | step _ hn ih => exact ih.next hcheck hsimple hn
      exact (hall hab).next hcheck hsimple hn
  cases this with
  | running _ _ _ _ _ h₂ => rw [hdone] at h₂; cases h₂
  | returned s h₁ h₂ h₃ h₄ h₅ =>
    refine ⟨h₁.counts, fun id ho hr => h₁.dead id ho fun hl => ?_⟩
    rcases h₅ id hl with h₆ | h₆
    · exact hr h₆
    · rw [ho] at h₆; cases h₆

end Mir
