import Mir.Calls

/-!
Calls as a whole: what functions take along that change something, and how everything comes back.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra : Nat → Nat}

theorem Inv.giveUpAll {l : List Nat} (h : Inv c (fun a => extra a + l.count a) m s) (hs : Simple c) : Inv c extra (m.setPending (l ++ m.pending)) s := by
  refine h.more hs ⟨h.counts.fresh, fun a => ?_⟩ (fun _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
  have h₁ := h.counts.count a
  have h₂ := owners_pending (c := c) (m := m) (l ++ m.pending) a
  rw [List.count_append] at h₂
  show m.count a = _
  omega

/-- The owners among what is only read. -/
def borrowed (a : Nat) (args : List Arg) (vs : List V) : List Nat :=
  List.zipWith (fun arg v => match arg with | .borrow _ => occ a v | _ => 0) args vs

theorem given_borrowed (a : Nat) {args : List Arg} {vs : List V} (h : vs.length = args.length) :
    ownersOf_ a vs = (given a args vs).sum + (borrowed a args vs).sum := by
  induction args generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons => simp at h
  | cons arg args ih => cases vs with
    | nil => simp at h
    | cons v vs =>
      have := ih (vs := vs) (by simpa using h)
      cases arg <;> simp only [ownersOf_, given, borrowed, List.map_cons, List.sum_cons, List.zipWith_cons_cons] at * <;> omega

theorem given_muts (a : Nat) {places : List Place} {vs : List V} (h : vs.length = places.length) : (given a (places.map .mut) vs).sum = ownersOf_ a vs := by
  induction places generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons => simp at h
  | cons place places ih => cases vs with
    | nil => simp at h
    | cons v vs =>
      have := ih (vs := vs) (by simpa using h)
      simp only [given, ownersOf_, List.map_cons, List.sum_cons, List.zipWith_cons_cons] at *; omega

/-- Where everything belongs that comes back after a call. -/
structure Lends (args : List Arg) (along : List (List Nat)) (others : Nat) (homes : List (Option Home)) : Prop where
  number : along.length = args.length
  length : homes.length = args.length + (along.map (·.length)).sum + others
  /-- Only what somebody can change has a home. -/
  kind : ∀ (i : Nat) home, homes[i]? = some (some home) → i < args.length → ∃ arg, args[i]? = some arg ∧ arg.kind = .pointer

theorem along_length (made : Made) (args : List Arg) :
    ((args.map fun arg => (arg.along c made).map (·.1)).map (·.length)).sum = (args.flatMap (·.along c made)).length := by
  induction args with
  | nil => rfl
  | cons arg args ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_map, ih]

/-- Everything that happens before somebody is called. -/
theorem handOver_sound (hs : Simple c) (made : Made) {args : List Arg} (n : Nat → Int) {read others : List Place}
    (he : ∀ e, m.args c n (args.map (·.plain c made)) = .error e → e ≠ .memory)
    (hok : ∀ m' vs, m.args c n (args.map (·.plain c made)) = .ok (m', vs) → ArgsSound c extra m m' s s' (args.map (·.plain c made)) read vs)
    {all : List Arg} (hall : all = args.map (·.plain c made) ++ ((args.flatMap (·.along c made)).map (·.2) ++ others).map .mut)
    (hplaces : ∀ place, Arg.mut place ∈ all → CanLend c s' place ∧ Shut c s' place ∧ ∀ id, place.root = some id → (c.var id).kind ≠ .borrowed)
    (hpairs : (all.filterMap (·.mut?)).Pairwise fun a b => a.overlaps b = false)
    (hapart : ∀ place ∈ read, ∀ d, Arg.mut d ∈ all → d.overlaps place = false) :
    (∀ e, m.handOver c made n args others = .error e → e ≠ .memory) ∧ ∀ m' vs ws homes, m.handOver c made n args others = .ok (m', vs, ws, homes) →
      ∃ out, Passed c (fun a => extra a + ownersOf_ a ws) m' s' args read vs out ∧ out.map (·.2) = homes.filterMap id ∧
        Lends args (args.map fun arg => (arg.along c made).map (·.1)) others.length homes ∧ ws.length = others.length ∧ (∀ w ∈ ws, w.whole = true) ∧
        m'.pending = m.pending ∧ Less s s' ∧ (∀ d ∈ out, Arg.mut d.1 ∈ all) ∧
        ∀ other x q w, other.root = some x → (∀ d, Arg.mut d ∈ all → d.overlaps other = false) → Fits anyIndex other.path q → Usable s' x → Holds m x q w → Holds m' x q w := by
  obtain ⟨hperr, hpok⟩ := pass_sound hs n he hok hall hplaces hpairs hapart
  have hrun : m.handOver c made n args others = (do
      let (m, vs, homes) ← m.pass c n all
      let (vs, more) ← gather (args.map fun arg => (arg.along c made).map (·.1)) (vs.take args.length) (vs.drop args.length)
      pure (m, vs, more, homes)) := by
    simp only [Mem.handOver, hall, List.map_append, List.append_assoc, List.map_map]; rfl
  rw [hrun]
  simp only [bind, Except.bind]
  cases hp : m.pass c n all with
  | error e => exact ⟨fun e' h' => (by cases h'; exact hperr e hp), fun _ _ _ _ h' => by cases h'⟩
  | ok r =>
    obtain ⟨m₁, vs₁, homes⟩ := r
    obtain ⟨out, hpassed, hsame, hlen, hhomes, hpend, hless, hin, hview⟩ := hpok m₁ vs₁ homes hp
    dsimp only
    cases hg : gather (args.map fun arg => (arg.along c made).map (·.1)) (vs₁.take args.length) (vs₁.drop args.length) with
    | error e => exact ⟨fun e' h' => (by cases h'; exact gather_error hg), fun _ _ _ _ h' => by cases h'⟩
    | ok r =>
      obtain ⟨vs₂, more⟩ := r
      refine ⟨fun e' h' => (by cases h'), fun m' vs ws homes' h' => ?_⟩
      cases h'
      obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := gather_ok hg
      have hvs : vs₁.length = args.length + (args.flatMap (·.along c made)).length + others.length := by
        rw [hpassed.length, hall]; simp [Nat.add_assoc]
      have hfirst : (vs₁.take args.length).length = args.length := by simp; omega
      have hlength : vs₂.length = args.length := by rw [g₂]; simp
      -- What is only read stays as it is.
      have stays : ∀ (i : Nat) b, args[i]? = some (.borrow b) → vs₂[i]? = vs₁[i]? ∧ all[i]? = some (.borrow b) := by
        intro i b hi
        have hlt : i < args.length := (List.getElem?_eq_some_iff.mp hi).1
        refine ⟨?_, ?_⟩
        · rw [g₇ i (by simp [hi, Arg.along]), List.getElem?_take_of_lt hlt]
        · rw [hall, List.getElem?_append_left (by simpa using hlt)]; simp [hi, Arg.plain]
      have hborrowed : ∀ a, (borrowed a args vs₂).sum = (borrowed a (args.map (·.plain c made)) (vs₁.take args.length)).sum := by
        intro a
        congr 1
        refine List.ext_getElem? fun i => ?_
        simp only [borrowed, List.getElem?_zipWith, List.getElem?_map]
        by_cases hlt : i < args.length
        · have harg : args[i]? = some args[i] := by simp [hlt]
          rw [harg]
          cases hx : args[i] with
          | borrow b =>
            rw [hx] at harg
            rw [(stays i b harg).1, List.getElem?_take_of_lt hlt]; rfl
          | own | «mut» =>
            rw [show vs₂[i]? = some vs₂[i] by simp [hlength, hlt], show (vs₁.take args.length)[i]? = some (vs₁.take args.length)[i] by simp [hlt]]; rfl
          | lend place =>
            rw [show vs₂[i]? = some vs₂[i] by simp [hlength, hlt], show (vs₁.take args.length)[i]? = some (vs₁.take args.length)[i] by simp [hlt]]
            by_cases ht : takesAlong c made place = true <;> simp [Arg.plain, ht]
        · rw [List.getElem?_eq_none (l := args) (by omega)]; rfl
      have hsum : ∀ a, (given a args vs₂).sum + ownersOf_ a more = (given a all vs₁).sum := by
        intro a
        have e₁ := g₅ a
        have e₂ := given_borrowed a hlength
        have e₃ := given_borrowed a (args := args.map (·.plain c made)) (vs := vs₁.take args.length) (by simpa using hfirst)
        have e₄ := hborrowed a
        have e₅ : (given a all vs₁).sum = (given a (args.map (·.plain c made)) (vs₁.take args.length)).sum + ownersOf_ a (vs₁.drop args.length) := by
          rw [hall]
          conv => lhs; rw [← List.take_append_drop args.length vs₁]
          rw [given_append a (by simpa using hfirst), List.sum_append_nat, given_muts a (by simp only [List.length_drop, List.length_append, List.length_map]; omega)]
        omega
      obtain ⟨w₁, w₂⟩ := g₆ (fun v hv => hpassed.whole v (List.mem_of_mem_take hv)) fun v hv => hpassed.whole v (List.mem_of_mem_drop hv)
      refine ⟨out, ⟨?_, hpassed.there, hpassed.pairs, hpassed.apart, hlength, ?_, w₁⟩, hsame, ⟨by simp, ?_, ?_⟩, ?_, w₂, hpend, hless, hin, hview⟩
      · have e : (fun a => extra a + ownersOf_ a more + (given a args vs₂).sum) = fun a => extra a + (given a all vs₁).sum := by
          funext a; rw [← hsum]; omega
        rw [e]; exact hpassed.inv
      · intro arg v hv
        cases arg with
        | borrow b =>
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
          obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.mp hi
          obtain ⟨h₃, h₄⟩ := stays i b h₁
          exact hpassed.lent (.borrow b) v (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨h₄, by rw [← h₃]; exact h₂⟩⟩)
        | own | «mut» | lend => exact .inl nofun
      · rw [hlen, hall, along_length]; simp [Nat.add_assoc]
      · intro i home hi hlt
        obtain ⟨place, hpl⟩ := hhomes i home hi
        rw [hall, List.getElem?_append_left (by simpa using hlt), List.getElem?_map] at hpl
        obtain ⟨arg, h₁, h₂⟩ := Option.map_eq_some_iff.mp hpl
        refine ⟨arg, h₁, ?_⟩
        cases arg <;> first | rfl | (simp [Arg.plain] at h₂; done)
      · rw [g₃, along_length]; simp only [List.length_drop]; omega

/-- When everything is back, a function goes on as if it had never lent anything. -/
theorem Inv.done (h : Inv (c.lending []) extra m s) : Inv c extra m s :=
  ⟨h.toInv₀.owning c.own, fun l hl => by
    obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := h.holes l hl
    exact ⟨r, p, hh.imp (fun h' => by have h' : (⟨r, p⟩ : Home) ∈ ([] : List Home) := h'; simp at h') fun h => h, h₁, h₂, h₃⟩⟩

theorem Inv.nothing (h : Inv c extra m s) (hs : Simple c) : Inv (c.lending []) extra m s :=
  ⟨h.toInv₀.owning _, fun l hl => by
    obtain ⟨r, p, hh, h₁, h₂, h₃⟩ := h.holes l hl
    exact ⟨r, p, hh.imp (fun h' => absurd h' (hs.none r p)) fun h => h, h₁, h₂, h₃⟩⟩

/-- Everything that happens after a call, up to the result. -/
theorem takeBack_sound (hs : Simple c) {v : V} {args : List Arg} {along : List (List Nat)} {homes : List (Option Home)} {back others : List (Option V)} {out : List (Place × Home)}
    (hout : out.map (·.2) = homes.filterMap id) (hlends : Lends args along others.length homes)
    (h : Inv (c.lending (out.map (·.2))) (fun a => extra a + occ a v + (ownersAll a back + ownersAll a others)) m s) (hthere : ∀ d ∈ out, There c m s d.1 d.2)
    (hpairs : (out.map (·.1)).Pairwise fun a b => a.overlaps b = false) (hwhole : ∀ w, some w ∈ back → w.whole = true)
    (hback : ∀ (i : Nat) arg, args[i]? = some arg → arg.kind = .pointer → ∃ w, back[i]? = some (some w)) (hothers : ∀ w ∈ others, ∃ u, w = some u ∧ u.whole = true)
    {target : Nat} (hstore : ∀ {m}, Inv c (fun a => extra a + occ a v) m s → (∀ e, m.store c target v = .error e → e ≠ .memory) ∧ ∀ m', m.store c target v = .ok m' → Inv c extra m' s') :
    (∀ e, m.takeBack c along homes back others target v = .error e → e ≠ .memory) ∧ ∀ m', m.takeBack c along homes back others target v = .ok m' → Inv c extra m' s' := by
  simp only [Mem.takeBack, bind, Except.bind]
  cases hsp : spread along back with
  | error e => exact ⟨fun e' h' => (by cases h'; exact spread_error hsp), fun _ h' => by cases h'⟩
  | ok r =>
    obtain ⟨own, more⟩ := r
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := spread_ok hsp
    obtain ⟨w₁, w₂⟩ := h₅ hwhole
    dsimp only
    have hlen : homes.length = (own ++ more ++ others).length := by rw [hlends.length]; simp [h₂, h₃, hlends.number, Nat.add_assoc]
    have hall : ∀ a, ownersAll a back + ownersAll a others = (backOwners a homes (own ++ more ++ others)).sum + (Mem.dropped homes (own ++ more ++ others)).count a := by
      intro a; rw [← backOwners_dropped a hlen, ownersAll_append, ownersAll_append, h₄]
    obtain ⟨he, hok⟩ := fill_sound (extra := fun a => extra a + occ a v + (Mem.dropped homes (own ++ more ++ others)).count a) (back := own ++ more ++ others) hout
      (by
        have e : (fun a => extra a + occ a v + (ownersAll a back + ownersAll a others)) = fun a => extra a + occ a v +
            (Mem.dropped homes (own ++ more ++ others)).count a + (backOwners a homes (own ++ more ++ others)).sum := by funext a; rw [hall]; omega
        rw [← e]; exact h) hthere hpairs fun i home hi => by
      -- Whatever has a home comes back.
      have hlt : i < homes.length := (List.getElem?_eq_some_iff.mp hi).1
      by_cases hfirst : i < args.length
      · obtain ⟨arg, ha, hk⟩ := hlends.kind i home hi hfirst
        obtain ⟨w, hw⟩ := hback i arg ha hk
        have hio : i < own.length := by rw [h₂, hlends.number]; exact hfirst
        have hsome : own[i]? = some own[i] := by simp [hio]
        cases hx : own[i] with
        | none => rw [hx] at hsome; have := (h₆ i).mpr hsome; rw [hw] at this; cases this
        | some u =>
          rw [hx] at hsome
          exact ⟨u, by rw [List.append_assoc, List.getElem?_append_left hio, hsome], w₁ u (List.mem_of_getElem? hsome)⟩
      · have hio : own.length ≤ i := by rw [h₂, hlends.number]; omega
        have hi' : i - own.length < (more ++ others).length := by rw [hlen] at hlt; simp at hlt ⊢; omega
        have hall' : ∀ w ∈ more ++ others, ∃ u, w = some u ∧ u.whole = true := fun w hw => (List.mem_append.mp hw).elim (w₂ w) (hothers w)
        obtain ⟨u, hu, hwu⟩ := hall' _ (List.getElem_mem hi')
        exact ⟨u, by rw [List.append_assoc, List.getElem?_append_right hio, List.getElem?_eq_getElem hi', hu], hwu⟩
    simp only [Mem.resume, bind, Except.bind]
    cases hf : m.fill c homes (own ++ more ++ others) with
    | error e => exact ⟨fun e' h' => (by cases h'; exact he e hf), fun _ h' => by cases h'⟩
    | ok m₁ => exact hstore (((hok m₁ hf).1.done).giveUpAll hs)

end Mir
