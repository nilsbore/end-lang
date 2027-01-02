import Mir.Args

/-!
The values that are passed: what is true about each, and that none of them can change what another one sees.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' s₀ : State} {extra : Nat → Nat} {ls : List Loan}

theorem NewSource.all {all all' v : V} {w : Way} (h : NewSource c m s ls all v w) (ha : ∀ a ∈ all'.addrs, ∀ b, Points c m b a → Sep w b) : NewSource c m s ls all' v w :=
  ⟨h.root, h.usable, h.holds, h.own, h.others, ha, h.alone, h.outer⟩

/-- What is in a place that is passed, if it is only data. -/
theorem data_source (h : Inv₀ c extra m s) {place : Place} {x : Nat} (hr : place.root = some x) (hu : Usable s x) {o : Loc} (ho : m.start c x = .ok o) {p : List Step}
    (hfit : Fits (c.now m) place.path p) {v : V} (hh : Holds m o p v) {u : Use} (hc : Clear s place u) (hcar : s.carries place = false ∨ c.isPointer x = true)
    (hlent : c.isLent place = false) {k : LoanKind} (hl : ⟨k, place⟩ ∈ ls) : v.isData = true ∧ (v.refs = [] ∨ ∃ w, NewSource c m s ls v v w ∧ Sight c m s place x w) := by
  rcases kinds c x with hk | ⟨hk, hp⟩
  · obtain ⟨b, l, hs, hl', hroot, hf⟩ := start_way h hu hk
    rw [ho] at hl'; cases hl'
    have hspots : Spots c m s place x b p := ⟨⟨hr, hs, hfit⟩, hu, fun hpx v hv => h.is_data hr (hcar.resolve_right (by simp [hpx])) hlent hu hpx hv⟩
    have hh := (holds_from (follow_weaken hf)).mp hh
    have hdata : v.isData = true := by
      cases hv₀ : m.loc b.root with
      | some u => exact holds_data h.counts hv₀ ((hspots.rooted h).2.2 u hv₀) hh
      | none => exact (nothing_there hv₀ hh).elim
    exact ⟨hdata, .inr ⟨_, hspots.source h hc hh (data_addrs hdata) hl, .inl ⟨b, p, hspots.toSpot, rfl⟩⟩⟩
  · obtain ⟨u, hu₀⟩ := h.some_ x hu.1
    have : o = home (c.slot x) := by simpa [Mem.start, hp, pure, Except.pure] using ho.symm
    subst this
    have hdata := holds_data h.counts hu₀ (h.is_data hr (hcar.resolve_right (by simp [hp])) hlent hu hp hu₀) hh
    refine ⟨hdata, ?_⟩
    have hsrc : u ∈ sourcesOf c x u := by simp [sourcesOf, hk, hp]
    rcases h.sources x u u hu hu₀ hsrc with h0 | ⟨w, hs⟩
    · left
      have := holds_bits hu₀ (fun a => by rw [← occ_refs, h0]; simp) hh
      cases hrf : v.refs with
      | nil => rfl
      | cons a l => have h' := this a; rw [← occ_refs, hrf] at h'; simp at h'
    · right
      refine ⟨w.more p, ⟨hs.root, hs.usable, hs.holds.trans hu₀ hh, fun y hy hky => (hs.own y hy hky).via (by nofun) (w.le_more p) hl hr, fun y b hy hb' => ?_, by simp [data_addrs hdata],
          fun a ha hle => hs.alone a ha ((w.le_more p).le_trans hle),
          fun a ha => (hs.outer a ha).imp (fun h => h.le_trans (w.le_more p)) fun h => h.mono (w.le_more p) (Way.le_refl a)⟩, .inr ⟨u, u, w, p, hu₀, hsrc, hs, rfl⟩⟩
      by_cases hyx : y = x
      · subst hyx; exact .inl ((hs.self b hb').mono (w.le_more p) (Way.le_refl b))
      · exact (hs.others y b hy hyx hb').via (by nofun) (w.le_more p) hl hr

/-- What is in a place that is passed, if it is no function that changes something. One that is lent can have functions of others in it. -/
theorem view_source (h : Inv₀ c extra m s) {place : Place} {x : Nat} (hr : place.root = some x) (hu : Usable s x) {o : Loc} (ho : m.start c x = .ok o) {p : List Step}
    (hfit : Fits (c.now m) place.path p) {v : V} (hh : Holds m o p v) {u : Use} (hc : Clear s place u) (hcar : s.carries place = false ∨ c.isPointer x = true)
    (hpath : place.path = [] ∨ c.isLent place = false) {k : LoanKind} (hl : ⟨k, place⟩ ∈ ls) :
    v.addrs = [] ∧ (c.isLent place = false → v.isData = true) ∧ ∀ u ∈ v :: v.views, u.refs = [] ∨ ∃ w, NewSource c m s ls v u w ∧ Sight c m s place x w := by
  cases hlent : c.isLent place with
  | false =>
    obtain ⟨hd, hs⟩ := data_source h hr hu ho hfit hh hc hcar hlent hl
    exact ⟨data_addrs hd, fun _ => hd, fun u hu => by simp only [data_views hd, List.mem_singleton] at hu; subst hu; exact hs⟩
  | true =>
    obtain ⟨ha, hs⟩ := lent_source h hr hu ho hfit hh hc hcar hpath hlent hl
    exact ⟨ha, nofun, hs⟩

/-- What a value is that somebody gets for an argument. -/
inductive Shape' (c : Context) (isCaptured : Bool) : Arg → V → Prop where
  | own {o v} : v.isData = true → Shape' c isCaptured (.own o) v
  | const {k ty n} : Shape' c isCaptured (.borrow (.const k ty)) (.num n)
  | read {place v} : v.addrs = [] → (c.isLent place = false → v.isData = true) → Shape' c isCaptured (.borrow (.read place)) (if isCaptured then .view v else v)
  | addr {place b k f} : Shape' c isCaptured (.mut place) (.addr b k f)
  | lend {place v} : Shape' c isCaptured (.lend place) (if isCaptured then .view v else v)

/-- What belongs to somebody else in such a value. -/
def seenIn (isCaptured : Bool) : Arg → V → List V
  | .borrow _, v | .lend _, v => if isCaptured then v.views else v :: v.views
  | _, _ => []

def allSeen (isCaptured : Bool) : List Arg → List V → List V
  | arg :: args, v :: vs => seenIn isCaptured arg v ++ allSeen isCaptured args vs
  | _, _ => []

/-- One value that somebody gets from a place. -/
structure Gift (c : Ctx) (m : Mem) (s : State) (ls : List Loan) (isCaptured isChange : Bool) (place : Place) (arg : Arg) (v : V) : Prop where
  shape : Shape' c isCaptured arg v
  self : v.addrs.Pairwise fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w'
  opens : ∀ a ∈ v.addrs, ∃ w, NewOpen c m s ls a w ∧ (c.core m s).Free w ∧ isChange = true ∧ ∃ x, Usable s x ∧ Grab c m place x w
  sources : ∀ u ∈ seenIn isCaptured arg v, u.refs = [] ∨ ∃ w, NewSource c m s ls v u w ∧ ∃ x, Usable s x ∧ Sight c m s place x w

/-- `s₀` is the state in which somebody uses the values, and `s` the one that the checker has seen. -/
theorem view_gift {isCaptured isChange : Bool} {place : Place} {x : Nat} (hu₀ : Usable s₀ x) {v : V} (ha : v.addrs = []) (hd : c.isLent place = false → v.isData = true)
    (hs : ∀ u ∈ v :: v.views, u.refs = [] ∨ ∃ w, NewSource c m s₀ ls v u w ∧ Sight c m s₀ place x w) :
    Gift c m s₀ ls isCaptured isChange place (.borrow (.read place)) (if isCaptured then .view v else v) ∧
      Gift c m s₀ ls isCaptured isChange place (.lend place) (if isCaptured then .view v else v) := by
  have haddrs : (if isCaptured then V.view v else v).addrs = [] := by cases isCaptured <;> simpa [V.addrs] using ha
  have sources_ : ∀ u ∈ (if isCaptured then (V.view v).views else v :: v.views), u.refs = [] ∨
      ∃ w, NewSource c m s₀ ls (if isCaptured then .view v else v) u w ∧ ∃ x, Usable s₀ x ∧ Sight c m s₀ place x w := by
    intro u hu
    have hu : u ∈ v :: v.views := by cases isCaptured <;> simpa [V.views] using hu
    exact (hs u hu).imp (fun h => h) fun ⟨w, h₁, h₂⟩ => ⟨w, h₁.all (by simp [haddrs]), x, hu₀, h₂⟩
  refine ⟨⟨.read ha hd, by simp [haddrs], by simp [haddrs], fun u hu => sources_ u ?_⟩, ⟨.lend, by simp [haddrs], by simp [haddrs], fun u hu => sources_ u ?_⟩⟩ <;>
    cases isCaptured <;> simpa [seenIn] using hu

theorem read_gift (h : Inv c extra m s) (h₀ : Less c s s₀) {isCaptured : Bool} {place : Place} {ty : Nat} (hread : Mir.read c s place = .ok ty)
    (hu₀ : ∀ x, place.root = some x → Usable s₀ x) (hc : Clear s place .read) (hcar : s.carries place = false) {k : LoanKind} (hl : ⟨k, place⟩ ∈ ls) :
    (∀ e, m.read c place = .error e → e ≠ .memory) ∧ ∀ v, m.read c place = .ok v →
      Gift c m s₀ ls isCaptured false place (.borrow (.read place)) (if isCaptured then .view v else v) ∧ Gift c m s₀ ls isCaptured false place (.lend place) (if isCaptured then .view v else v) := by
  obtain ⟨x, o, hr, hu, ho, _, he, hok⟩ := read_sound h.toInv₀ hread
  refine ⟨he, fun v hv => ?_⟩
  obtain ⟨⟨p, hfit, hh⟩, _⟩ := hok v hv
  obtain ⟨_, _, _, _, hpath, _⟩ := read_ok hread
  obtain ⟨ha, hd, hs⟩ := view_source (h.less h₀).toInv₀ hr (hu₀ x hr) ho hfit hh (hc.weaken h₀) (.inl (h₀.carries hcar)) (hpath.imp (fun h => h) And.right) hl
  exact view_gift (hu₀ x hr) ha hd hs

theorem mut_gift (h : Inv c extra m s) (h₀ : Less c s s₀) {isCaptured : Bool} {place : Place} {k : LoanKind} (hk : k ≠ .like) {ty : Nat} (hw : Mir.write c s place = .ok ty)
    (hu₀ : ∀ x, place.root = some x → Usable s₀ x) (hc : Clear s place .write) (hcar : s.carries place = false) (hreads : place.root.any c.onlyReads = false) (hl : ⟨k, place⟩ ∈ ls) :
    (∀ e, m.address c place = .error e → e ≠ .memory) ∧ ∀ v, m.address c place = .ok v → Gift c m s₀ ls isCaptured true place (.mut place) v := by
  obtain ⟨x, b, hr, hu, hs, hbr, _, hlerr, hlok⟩ := write_sound h.toInv₀ hw
  constructor
  · intro e h'
    rcases run_error h' with h' | ⟨loc, hloc, h'⟩
    · exact hlerr e h'
    · rcases run_error h' with h' | ⟨u, hu, h'⟩
      · rintro rfl; exact at_fine (hlok loc hloc).2.1 h'
      · rcases run_error h' with h' | ⟨_, _, h'⟩
        · rw [(need_error h').2]; nofun
        · exact (run_no_error h').elim
  · intro v hv
    obtain ⟨loc, hloc, hv⟩ := run_ok hv
    obtain ⟨u, hat, hv⟩ := run_ok hv
    obtain ⟨_, ht, hv⟩ := run_ok hv
    have hv := run_pure hv
    subst hv
    obtain ⟨_, _, p, hfit, hf⟩ := hlok loc hloc
    have hI₀ := h.less h₀
    have hspots : Spots c m s₀ place x b p := ⟨⟨hr, hs, hfit⟩, hu₀ x hr, fun hpx v hv => hI₀.toInv₀.is_data hr (h₀.carries hcar) (by simp [hr, Context.onlyReads] at hreads; simp [Context.isLent, hr, hreads.2]) (hu₀ x hr) hpx hv⟩
    refine ⟨.addr, by simp [V.addrs], fun a ha => ?_, fun u hu => by cases hu⟩
    simp only [V.addrs, List.mem_singleton] at ha; subst ha
    exact ⟨_, hspots.open hI₀.toInv₀ (hc.weaken h₀) hf hat (noTag_iff.mp (by simpa using need_ok ht)) hl hk, free_core (hspots.free hI₀.toInv₀ (hc.weaken h₀)), rfl,
      x, hu₀ x hr, .spot hspots.toSpot⟩

theorem lend_gift (h : Inv c extra m s) (h₀ : Less c s s₀) {isCaptured : Bool} {place : Place} {ty : Nat} (hread : Mir.read c s place = .ok ty)
    (hu₀ : ∀ x, place.root = some x → Usable s₀ x) (hc : Clear s place .write) (hl : ⟨.changes, place⟩ ∈ ls) :
    (∀ e, m.read c place = .error e → e ≠ .memory) ∧ ∀ v, m.read c place = .ok v → Gift c m s₀ ls isCaptured true place (.lend place) (if isCaptured then .view v else v) := by
  obtain ⟨x, o, hr, hu, ho, _, he, hok⟩ := read_sound h.toInv₀ hread
  refine ⟨he, fun v hv => ?_⟩
  obtain ⟨⟨p, hfit, hh⟩, _⟩ := hok v hv
  have hI₀ := h.less h₀
  have hc₀ := hc.weaken h₀
  obtain ⟨_, _, _, _, hwhole, _⟩ := read_ok hread
  -- Without addresses, nobody can change anything.
  have data_ : s₀.carries place = false ∨ c.isPointer x = true → Gift c m s₀ ls isCaptured true place (.lend place) (if isCaptured then .view v else v) := by
    intro hcar
    obtain ⟨ha, hd, hs⟩ := view_source hI₀.toInv₀ hr (hu₀ x hr) ho hfit hh hc₀ hcar (hwhole.imp (fun h => h) And.right) hl
    exact (view_gift (hu₀ x hr) ha hd hs).2
  cases hcar : s₀.carries place with
  | false => exact data_ (.inl hcar)
  | true =>
    cases hpx : c.isPointer x with
    | true => exact data_ (.inr hpx)
    | false =>
      obtain ⟨_, _, hr', _, hpath, _⟩ := read_ok hread
      rw [hr] at hr'; cases hr'
      have hpath : place.path = [] := hpath.resolve_right (fun h => by rw [h₀.carries h.1] at hcar; cases hcar)
      have hplace : place = ⟨some x, []⟩ := by cases place; simp_all
      subst hplace
      cases hfit
      have : o = home (c.slot x) := by simpa [Mem.start, hpx, pure, Except.pure] using ho.symm
      subst this
      have hv₀ := holds_start.mp hh
      have hux := hu₀ x rfl
      have hsrc := function_sources hI₀.toInv₀ hux hpx hc₀.loans hc₀.alone_root hv₀ hl
      have hopens : ∀ a ∈ v.addrs, ∃ w, NewOpen c m s₀ ls a w ∧ (c.core m s₀).Free w ∧ true = true ∧ ∃ x', Usable s₀ x' ∧ Grab c m ⟨some x, []⟩ x' w := by
        intro a ha
        obtain ⟨w, h₁, h₂⟩ := Open.again hI₀.toInv₀ hux hpx hc₀.loans hv₀ ha hl (by nofun)
        exact ⟨w, h₁, h₂, rfl, x, hux, .function rfl rfl hpx ⟨v, a, hv₀, ha, h₁.points⟩⟩
      have hself := hI₀.self x v hux hv₀
      cases isCaptured with
      | false =>
        exact ⟨.lend (isCaptured := false), hself, hopens, fun u hu => (hsrc u (by simpa [seenIn] using hu)).imp (fun h => h) fun ⟨w, h₁, h₂⟩ => ⟨w, h₁, x, hux, h₂⟩⟩
      | true =>
        exact ⟨.lend (isCaptured := true), hself, hopens, fun u hu => (hsrc u (by simpa [seenIn, V.views] using hu)).imp (fun h => h)
          fun ⟨w, h₁, h₂⟩ => ⟨w, h₁.all h₁.self, x, hux, h₂⟩⟩

/-- All values that somebody gets. -/
structure Gifts (c : Ctx) (m : Mem) (s : State) (ls : List Loan) (isCaptured : Bool) (ch rd : List Place) (args : List Arg) (vs : List V) : Prop where
  shapes : args.length = vs.length ∧ ∀ (i : Nat) (arg : Arg) (v : V), args[i]? = some arg → vs[i]? = some v → Shape' c isCaptured arg v
  self : (vs.flatMap (·.addrs)).Pairwise fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w'
  opens : ∀ a ∈ vs.flatMap (·.addrs), ∃ w, NewOpen c m s ls a w ∧ (c.core m s).Free w ∧ ∃ place ∈ ch, ∃ x, Usable s x ∧ Grab c m place x w
  sources : ∀ u ∈ allSeen isCaptured args vs, u.refs = [] ∨ ∃ w, NewSource c m s ls (ofList vs) u w ∧ ∃ place ∈ ch ++ rd, ∃ x, Usable s x ∧ Sight c m s place x w

theorem addrs_ofList (vs : List V) : (ofList vs).addrs = vs.flatMap (·.addrs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ofList, V.addrs, ih]

/-- One more value, from a place that has nothing to do with the others. -/
theorem Gifts.cons (h : Inv₀ c extra m s) {isCaptured isChange : Bool} {ch rd : List Place} {arg : Arg} {args : List Arg} {v : V} {vs : List V} {place : Place}
    (hg : Gift c m s ls isCaptured isChange place arg v) (hgs : Gifts c m s ls isCaptured ch rd args vs) (hq : Clear s place (if isChange then .write else .read))
    (hch : ∀ p ∈ ch, Clear s p .write ∧ place.overlaps p = false) (hrd : ∀ p ∈ rd, Clear s p .read ∧ (isChange = true → place.overlaps p = false)) :
    Gifts c m s ls isCaptured (if isChange then place :: ch else ch) (if isChange then rd else place :: rd) (arg :: args) (v :: vs) := by
  have sub₁ : ∀ p ∈ ch, p ∈ if isChange then place :: ch else ch := by intro p hp; split <;> simp [hp]
  have sub₂ : ∀ p ∈ ch ++ rd, p ∈ (if isChange then place :: ch else ch) ++ if isChange then rd else place :: rd := by
    intro p hp; cases isChange <;> simp at hp ⊢ <;> rcases hp with hp | hp <;> simp [hp]
  have here : place ∈ (if isChange then place :: ch else ch) ++ if isChange then rd else place :: rd := by cases isChange <;> simp
  refine ⟨⟨by simp [hgs.shapes.1], fun i arg' v' h₁ h₂ => ?_⟩, ?_, ?_, ?_⟩
  · cases i with
    | zero => simp at h₁ h₂; subst h₁; subst h₂; exact hg.shape
    | succ i => exact hgs.shapes.2 i arg' v' (by simpa using h₁) (by simpa using h₂)
  · rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hg.self, hgs.self, fun a ha a' ha' w w' hw hw' => ?_⟩
    obtain ⟨w₁, h₁, _, hc, x₁, hu₁, g₁⟩ := hg.opens a ha
    obtain ⟨w₂, h₂, _, p₂, hp₂, x₂, hu₂, g₂⟩ := hgs.opens a' ha'
    cases h₁.points.unique h.counts hw
    cases h₂.points.unique h.counts hw'
    rw [hc] at hq
    exact grabs_apart h (hch p₂ hp₂).2 hq.loans (hch p₂ hp₂).1.loans hu₁ hu₂ g₁ g₂
  · intro a ha
    rw [List.flatMap_cons, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨w₁, h₁, h₂, hc, x₁, hu₁, g₁⟩ := hg.opens a ha
      exact ⟨w₁, h₁, h₂, place, by simp [hc], x₁, hu₁, g₁⟩
    · obtain ⟨w₂, h₂, h₃, p₂, hp₂, h₄⟩ := hgs.opens a ha
      exact ⟨w₂, h₂, h₃, p₂, sub₁ p₂ hp₂, h₄⟩
  · intro u hu
    simp only [allSeen, List.mem_append] at hu
    rcases hu with hu | hu
    · refine (hg.sources u hu).imp (fun h => h) fun ⟨w, hs, x, hux, hsight⟩ => ⟨w, hs.all fun a ha b hb => ?_, place, here, x, hux, hsight⟩
      rw [addrs_ofList, List.flatMap_cons, List.mem_append] at ha
      rcases ha with ha | ha
      · exact hs.self a ha b hb
      · obtain ⟨w₂, h₂, h₃, p₂, hp₂, x₂, hu₂, g₂⟩ := hgs.opens a ha
        cases h₂.points.unique h.counts hb
        exact sight_apart h (hch p₂ hp₂).2 hq.loans (hch p₂ hp₂).1.loans hux hu₂ hsight g₂ h₃
    · refine (hgs.sources u hu).imp (fun h => h) fun ⟨w, hs, p, hp, x, hux, hsight⟩ => ⟨w, hs.all fun a ha b hb => ?_, p, sub₂ p hp, x, hux, hsight⟩
      rw [addrs_ofList, List.flatMap_cons, List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨w₁, h₁, h₂, hc, x₁, hu₁, g₁⟩ := hg.opens a ha
        cases h₁.points.unique h.counts hb
        rw [hc] at hq
        rcases List.mem_append.mp hp with hp | hp
        · exact sight_apart h (by rw [overlaps_symm]; exact (hch p hp).2) (hch p hp).1.loans hq.loans hux hu₁ hsight g₁ h₂
        · exact sight_apart h (by rw [overlaps_symm]; exact (hrd p hp).2 hc) (hrd p hp).1.loans hq.loans hux hu₁ hsight g₁ h₂
      · exact hs.self a (by rw [addrs_ofList]; exact ha) b hb

theorem Gifts.data {isCaptured : Bool} {ch rd : List Place} {arg : Arg} {args : List Arg} {v : V} {vs : List V}
    (hd : v.isData = true) (hshape : Shape' c isCaptured arg v) (hseen : ∀ u ∈ seenIn isCaptured arg v, u.refs = []) (hgs : Gifts c m s ls isCaptured ch rd args vs) :
    Gifts c m s ls isCaptured ch rd (arg :: args) (v :: vs) := by
  refine ⟨⟨by simp [hgs.shapes.1], fun i arg' v' h₁ h₂ => ?_⟩, by simpa [data_addrs hd] using hgs.self, by simpa [data_addrs hd] using hgs.opens, ?_⟩
  · cases i with
    | zero => simp at h₁ h₂; subst h₁; subst h₂; exact hshape
    | succ i => exact hgs.shapes.2 i arg' v' (by simpa using h₁) (by simpa using h₂)
  · intro u hu
    simp only [allSeen, List.mem_append] at hu
    rcases hu with hu | hu
    · exact .inl (hseen u hu)
    · refine (hgs.sources u hu).imp (fun h => h) fun ⟨w, hs, h'⟩ => ⟨w, hs.all fun a ha b hb => ?_, h'⟩
      exact hs.self a (by rw [addrs_ofList] at ha ⊢; simpa [data_addrs hd] using ha) b hb

/-- What the checker has looked at when nothing is in the way of anything else. -/
theorem apart_ok {ch rd : List Place} (h : apart c s ch rd = .ok ()) : pairs ch rd = true ∧ (∀ p ∈ ch ++ rd, ∃ ty, Mir.read c s p = .ok ty) ∧
    ∀ p ∈ ch, (∃ ty, Mir.write c s p = .ok ty) ∨ p.root.any c.onlyReads = true := by
  have isOk : ∀ {α : Type} {r : Checked α}, r.isOk = true → ∃ x, r = .ok x := by intro α r h; cases r with | ok x => exact ⟨x, rfl⟩ | error => cases h
  obtain ⟨_, h₁, h⟩ := ok_bind h
  obtain ⟨_, h₂, h₃⟩ := ok_bind h
  refine ⟨ok_unless h₁, fun p hp => isOk (List.all_eq_true.mp (ok_unless h₂) p hp), fun p hp => ?_⟩
  have := List.all_eq_true.mp (ok_unless h₃) p hp
  simp only [Bool.or_eq_true] at this
  exact this.imp isOk fun h => h

theorem looks_sound (h : Inv c extra m s) (h₀ : Less c s s₀) {isCaptured : Bool} {args : List Arg} {params : List Param} {ch rd : List Place}
    (hp : Passed c isCaptured s args params ch rd) (hpairs : pairs ch rd = true) (hread : ∀ p ∈ ch ++ rd, ∃ ty, Mir.read c s p = .ok ty)
    (hwrite : ∀ p ∈ ch, (∃ ty, Mir.write c s p = .ok ty) ∨ p.root.any c.onlyReads = true) (hls : (∀ p ∈ ch, (⟨.changes, p⟩ : Loan) ∈ ls) ∧ ∀ p ∈ rd, ∃ k, (⟨k, p⟩ : Loan) ∈ ls)
    (hroots : ∀ p ∈ ch ++ rd, ∀ x, p.root = some x → Usable s₀ x) {vs₀ : List V} (hg : Given args vs₀) :
    (∀ e, m.looks c isCaptured args vs₀ = .error e → e ≠ .memory) ∧ ∀ vs, m.looks c isCaptured args vs₀ = .ok vs → Gifts c m s₀ ls isCaptured ch rd args vs ∧
      (∀ a, occ a (ofList vs₀) = occ a (ofList (List.zipWith (fun arg v => if arg.isOwn then v else .nil) args vs))) := by
  have hI₀ := h.less h₀
  -- Everything that others get has nothing to do with this place.
  have clears : ∀ {args params ch rd}, Passed c isCaptured s args params ch rd → (∀ p ∈ ch, Clear s₀ p .write) ∧ ∀ p ∈ rd, Clear s₀ p .read := by
    intro args params ch rd hp
    induction hp with
    | nil => simp
    | own _ _ ih | const _ _ _ ih => exact ih
    | read _ hc _ _ ih | view _ _ hc _ _ ih => exact ⟨ih.1, by simpa using ⟨hc.weaken h₀, ih.2⟩⟩
    | «mut» _ _ hc _ _ _ ih | lend _ _ hc _ ih => exact ⟨by simpa using ⟨hc.weaken h₀, ih.1⟩, ih.2⟩
  have pairs_read : ∀ {ch : List Place} {rd : List Place} {p}, pairs ch (p :: rd) = true → pairs ch rd = true ∧ ∀ q ∈ ch, p.overlaps q = false := by
    intro ch
    induction ch with
    | nil => intro _ _ _; exact ⟨rfl, by simp⟩
    | cons q ch ih =>
      intro rd p hp
      simp only [pairs, Bool.and_eq_true, List.all_append, List.all_cons, Bool.not_eq_true'] at hp ⊢
      obtain ⟨h₁, h₂⟩ := ih hp.2
      refine ⟨⟨⟨hp.1.1, hp.1.2.2⟩, h₁⟩, ?_⟩
      intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · rw [overlaps_symm]; exact hp.1.2.1
      · exact h₂ q' hq'
  -- One place, and then the others.
  have step : ∀ {isChange : Bool} {arg : Arg} {args : List Arg} {params : List Param} {place : Place} {ch rd : List Place} {v₀ : V} {vs₀ : List V}, arg.isOwn = false →
      (∀ a, occ a v₀ = 0) → Passed c isCaptured s args params ch rd → Clear s₀ place (if isChange then .write else .read) →
      (∀ p ∈ ch, place.overlaps p = false) → (∀ p ∈ rd, isChange = true → place.overlaps p = false) →
      ((∀ e, m.look c isCaptured v₀ arg = .error e → e ≠ .memory) ∧ ∀ v, m.look c isCaptured v₀ arg = .ok v → Gift c m s₀ ls isCaptured isChange place arg v) →
      ((∀ e, m.looks c isCaptured args vs₀ = .error e → e ≠ .memory) ∧ ∀ vs, m.looks c isCaptured args vs₀ = .ok vs → Gifts c m s₀ ls isCaptured ch rd args vs ∧
        (∀ a, occ a (ofList vs₀) = occ a (ofList (List.zipWith (fun arg v => if arg.isOwn then v else .nil) args vs)))) →
      (∀ e, m.looks c isCaptured (arg :: args) (v₀ :: vs₀) = .error e → e ≠ .memory) ∧ ∀ vs, m.looks c isCaptured (arg :: args) (v₀ :: vs₀) = .ok vs →
        Gifts c m s₀ ls isCaptured (if isChange then place :: ch else ch) (if isChange then rd else place :: rd) (arg :: args) vs ∧
        (∀ a, occ a (ofList (v₀ :: vs₀)) = occ a (ofList (List.zipWith (fun arg v => if arg.isOwn then v else .nil) (arg :: args) vs))) := by
    intro isChange arg args params place ch rd v₀ vs₀ hown hocc hp hc h₁ h₂ ⟨e₁, o₁⟩ ⟨e₂, o₂⟩
    constructor
    · intro e h'
      rcases run_error h' with h' | ⟨_, _, h'⟩
      · exact e₁ e h'
      · rcases run_error h' with h' | ⟨_, _, h'⟩
        · exact e₂ e h'
        · exact (run_no_error h').elim
    · intro vs h'
      obtain ⟨v, hv, h'⟩ := run_ok h'
      obtain ⟨vs', hvs, h'⟩ := run_ok h'
      cases run_pure h'
      obtain ⟨g₁, g₂⟩ := o₂ vs' hvs
      refine ⟨Gifts.cons hI₀.toInv₀ (o₁ v hv) g₁ hc (fun p hp' => ⟨(clears hp).1 p hp', h₁ p hp'⟩) fun p hp' => ⟨(clears hp).2 p hp', h₂ p hp'⟩, fun a => ?_⟩
      simp [ofList, occ, hown, hocc a, g₂ a]
  induction hp generalizing vs₀ with
  | nil =>
    cases hg
    refine ⟨fun e he => (run_no_error he).elim, fun vs he => ?_⟩
    cases run_pure he
    exact ⟨⟨⟨rfl, by simp⟩, .nil, by simp, by simp [allSeen]⟩, fun a => rfl⟩
  | @own o param args params ch rd _ hp ih =>
    cases hg with
    | other hno => exact absurd rfl (hno _)
    | @own _ v₀ _ vs₀ hd hg =>
      obtain ⟨e₂, o₂⟩ := ih hpairs hread hwrite hls hroots hg
      constructor
      · intro e h'
        rcases run_error h' with h' | ⟨_, _, h'⟩
        · exact (run_no_error h').elim
        · rcases run_error h' with h' | ⟨_, _, h'⟩
          · exact e₂ e h'
          · exact (run_no_error h').elim
      · intro vs h'
        obtain ⟨v, hv, h'⟩ := run_ok h'
        cases run_pure hv
        obtain ⟨vs', hvs, h'⟩ := run_ok h'
        cases run_pure h'
        obtain ⟨g₁, g₂⟩ := o₂ vs' hvs
        exact ⟨g₁.data hd (.own hd) (by simp [seenIn]), fun a => by simp [ofList, occ, Arg.isOwn, g₂ a]⟩
  | @const k ty param args params ch rd _ _ hp ih =>
    cases hg with
    | @other _ n₀ _ vs₀ _ hg =>
      obtain ⟨e₂, o₂⟩ := ih hpairs hread hwrite hls hroots hg
      constructor
      · intro e h'
        rcases run_error h' with h' | ⟨_, _, h'⟩
        · exact (run_no_error h').elim
        · rcases run_error h' with h' | ⟨_, _, h'⟩
          · exact e₂ e h'
          · exact (run_no_error h').elim
      · intro vs h'
        obtain ⟨v, hv, h'⟩ := run_ok h'
        cases run_pure hv
        obtain ⟨vs', hvs, h'⟩ := run_ok h'
        cases run_pure h'
        obtain ⟨g₁, g₂⟩ := o₂ vs' hvs
        exact ⟨g₁.data rfl .const (by intro u hu; cases isCaptured <;> simp [seenIn, V.views] at hu; subst hu; rfl), fun a => by simp [ofList, occ, Arg.isOwn, g₂ a]⟩
  | @read place param args params ch rd _ hc hcar hp ih =>
    cases hg with
    | @other _ n₀ _ vs₀ _ hg =>
      obtain ⟨hp₁, hp₂⟩ := pairs_read hpairs
      have hin : place ∈ ch ++ place :: rd := by simp
      have sub : ∀ p ∈ ch ++ rd, p ∈ ch ++ place :: rd := by intro p hp; simp at hp ⊢; rcases hp with h | h <;> simp [h]
      obtain ⟨ty, hr⟩ := hread place hin
      obtain ⟨_, hk⟩ := hls.2 place (by simp)
      have := read_gift (isCaptured := isCaptured) h h₀ hr (hroots place hin) hc hcar hk
      refine step (isChange := false) rfl (fun _ => rfl) hp (hc.weaken h₀) hp₂ (by nofun) ⟨fun e he => ?_, fun v hv => ?_⟩
        (ih hp₁ (fun p hp => hread p (sub p hp)) hwrite ⟨hls.1, fun p hp => hls.2 p (by simp [hp])⟩ (fun p hp => hroots p (sub p hp)) hg)
      · rcases run_error he with he | ⟨_, _, he⟩
        · exact this.1 e he
        · exact (run_no_error he).elim
      · obtain ⟨v', hv', he⟩ := run_ok hv
        cases run_pure he; exact (this.2 v' hv').1
  | @view place param args params ch rd _ _ hc hcar hp ih =>
    cases hg with
    | @other _ n₀ _ vs₀ _ hg =>
      obtain ⟨hp₁, hp₂⟩ := pairs_read hpairs
      have hin : place ∈ ch ++ place :: rd := by simp
      have sub : ∀ p ∈ ch ++ rd, p ∈ ch ++ place :: rd := by intro p hp; simp at hp ⊢; rcases hp with h | h <;> simp [h]
      obtain ⟨ty, hr⟩ := hread place hin
      obtain ⟨_, hk⟩ := hls.2 place (by simp)
      have := read_gift (isCaptured := isCaptured) h h₀ hr (hroots place hin) hc hcar hk
      refine step (isChange := false) rfl (fun _ => rfl) hp (hc.weaken h₀) hp₂ (by nofun) ⟨fun e he => ?_, fun v hv => ?_⟩
        (ih hp₁ (fun p hp => hread p (sub p hp)) hwrite ⟨hls.1, fun p hp => hls.2 p (by simp [hp])⟩ (fun p hp => hroots p (sub p hp)) hg)
      · rcases run_error he with he | ⟨_, _, he⟩
        · exact this.1 e he
        · exact (run_no_error he).elim
      · obtain ⟨v', hv', he⟩ := run_ok hv
        cases run_pure he; exact (this.2 v' hv').2
  | @«mut» place param args params ch rd hk _ hc hcar hreads hp ih =>
    cases hg with
    | @other _ n₀ _ vs₀ _ hg =>
      simp only [pairs, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hpairs
      have hin : place ∈ place :: ch ++ rd := by simp
      have sub : ∀ p ∈ ch ++ rd, p ∈ place :: ch ++ rd := by intro p hp; simp at hp ⊢; exact .inr hp
      have hw : ∃ ty, Mir.write c s place = .ok ty := by
        exact (hwrite place (by simp)).resolve_right (by simp [hreads])
      obtain ⟨ty, hw⟩ := hw
      have := mut_gift (isCaptured := isCaptured) h h₀ (k := .changes) (by nofun) hw (hroots place hin) hc hcar hreads (hls.1 place (by simp))
      exact step (isChange := true) rfl (fun _ => rfl) hp (hc.weaken h₀) (fun p hp => hpairs.1 p (by simp [hp])) (fun p hp _ => hpairs.1 p (by simp [hp])) this
        (ih hpairs.2 (fun p hp => hread p (sub p hp)) (fun p hp => hwrite p (by simp [hp])) ⟨fun p hp => hls.1 p (by simp [hp]), hls.2⟩ (fun p hp => hroots p (sub p hp)) hg)
  | @lend place param args params ch rd _ _ hc hp ih =>
    cases hg with
    | @other _ n₀ _ vs₀ _ hg =>
      simp only [pairs, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hpairs
      have hin : place ∈ place :: ch ++ rd := by simp
      have sub : ∀ p ∈ ch ++ rd, p ∈ place :: ch ++ rd := by intro p hp; simp at hp ⊢; exact .inr hp
      obtain ⟨ty, hr⟩ := hread place hin
      have := lend_gift (isCaptured := isCaptured) h h₀ hr (hroots place hin) hc (hls.1 place (by simp))
      refine step (isChange := true) rfl (fun _ => rfl) hp (hc.weaken h₀) (fun p hp => hpairs.1 p (by simp [hp])) (fun p hp _ => hpairs.1 p (by simp [hp])) ⟨fun e he => ?_, fun v hv => ?_⟩
        (ih hpairs.2 (fun p hp => hread p (sub p hp)) (fun p hp => hwrite p (by simp [hp])) ⟨fun p hp => hls.1 p (by simp [hp]), hls.2⟩ (fun p hp => hroots p (sub p hp)) hg)
      · rcases run_error he with he | ⟨_, _, he⟩
        · exact this.1 e he
        · exact (run_no_error he).elim
      · obtain ⟨v', hv', he⟩ := run_ok hv
        cases run_pure he; exact this.2 v' hv'

end Mir
