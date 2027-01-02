import Mir.Enter

/-!
The arguments of a call, and what a function has captured, become the variables of the function.
-/

namespace Mir
open V

variable {c : Ctx} {m m' : Mem} {s s' : State} {extra given : Nat → Nat} {ls : List Loan}

theorem sum_list (xs : List Nat) {n : Nat} (h : xs.length ≤ n) : sum n (fun i => (xs[i]?).getD 0) = xs.sum := by
  induction xs generalizing n with
  | nil =>
    simp only [List.getElem?_nil, Option.getD_none, List.sum_nil]
    clear h; induction n with
    | zero => rfl
    | succ n ih => simp [sum, ih]
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h₁ := sum_split 1 n fun i => ((x :: xs)[i]?).getD 0
      rw [Nat.add_comm 1 n] at h₁
      rw [h₁]
      have h₂ : (fun i => ((x :: xs)[1 + i]?).getD 0) = fun i => (xs[i]?).getD 0 := by funext i; rw [Nat.add_comm]; simp
      rw [h₂, ih (by simpa using h)]
      simp [sum]

theorem field_toList (v : V) (k : Nat) {w : V} (h : v.toList[k]? = some w) : v.field k = some w := by
  induction v generalizing k with
  | cons a b _ ih => cases k with
    | zero => simpa [V.toList, V.field] using h
    | succ k => exact ih k (by simpa [V.toList] using h)
  | _ => simp [V.toList] at h

theorem toList_addrs (v : V) : (v.toList.flatMap (·.addrs)).Sublist v.addrs := by
  induction v with
  | cons a b _ ih => simp only [V.toList, List.flatMap_cons, V.addrs]; exact (List.Sublist.refl _).append ih
  | _ => simp [V.toList]

theorem toList_views (v : V) {u w : V} (hu : u ∈ v.toList) (hw : w ∈ u.views) : w ∈ v.views := by
  induction v with
  | cons a b _ ih =>
    simp only [V.toList, List.mem_cons] at hu
    simp only [V.views, List.mem_append]
    rcases hu with rfl | hu
    · exact .inl hw
    · exact .inr (ih hu)
  | _ => simp [V.toList] at hu

theorem toList_refs (v : V) (h : v.refs = []) {u : V} (hu : u ∈ v.toList) : u.refs = [] := by
  induction v with
  | cons a b _ ih =>
    simp only [V.refs, List.append_eq_nil_iff] at h
    simp only [V.toList, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h.1
    · exact ih h.2 hu
  | _ => simp [V.toList] at hu

@[simp] theorem seen_addrs (v : V) : v.seen.addrs = v.addrs := by cases v <;> rfl

/-- Whether an argument is what a parameter asks for. -/
def Takes (c : Context) (param : Param) : Arg → Prop
  | .own _ => param.kind = .owned
  | .borrow (.const _ _) => param.kind = .borrowed
  | .borrow (.read place) => param.kind = .borrowed ∧ (param.isLent = true ∨ c.isLent place = false)
  | .mut _ => param.kind = .pointer ∧ param.isLent = false
  | .lend _ => param.kind = .pointer ∧ param.isLent = true

theorem Passed.takes {args : List Arg} {params : List Param} {ch rd : List Place} (h : Passed c false s args params ch rd) :
    args.length = params.length ∧ ∀ (i : Nat) (arg : Arg) (param : Param), args[i]? = some arg → params[i]? = some param → Takes c param arg := by
  induction h with
  | nil => simp
  | own hk _ ih | const hk _ _ ih =>
    refine ⟨by simp [ih.1], fun i arg param h₁ h₂ => ?_⟩
    cases i with
    | zero => simp at h₁ h₂; subst h₁; subst h₂; simpa [Takes] using hk
    | succ i => exact ih.2 i arg param (by simpa using h₁) (by simpa using h₂)
  | read hk _ _ _ ih =>
    refine ⟨by simp [ih.1], fun i arg param h₁ h₂ => ?_⟩
    cases i with
    | zero => simp at h₁ h₂; subst h₁; subst h₂; exact ⟨hk.1, hk.2.2⟩
    | succ i => exact ih.2 i arg param (by simpa using h₁) (by simpa using h₂)
  | «mut» hk hl _ _ _ _ ih | lend hk hl _ _ ih | view hk hl _ _ _ ih =>
    refine ⟨by simp [ih.1], fun i arg param h₁ h₂ => ?_⟩
    cases i with
    | zero => simp at h₁ h₂; subst h₁; subst h₂; exact ⟨hk, hl⟩
    | succ i => exact ih.2 i arg param (by simpa using h₁) (by simpa using h₂)

theorem fits_takes {signature : Signature} {args : List Arg} {isPointer : Bool} (h : signature.fits c args isPointer = true) :
    signature.givesMut = isPointer ∧ args.length = signature.params.length ∧
      ∀ (i : Nat) (arg : Arg) (param : Param), args[i]? = some arg → signature.params[i]? = some param → Takes c param arg := by
  simp only [Signature.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2.symm, fun i arg param h₁ h₂ => ?_⟩
  have := h.2 (param, arg) (List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨h₂, h₁⟩⟩)
  cases arg with
  | borrow i => cases i <;> simpa [Takes] using this
  | _ => simpa [Takes] using this

/-- The values that a function has captured, seen from the value that it is. -/
structure Captured (c : Ctx) (m : Mem) (s : State) (f : Function) (captured : List V) (addrs : List Address) : Prop where
  length : f.captures.length = captured.length
  holds : ∀ (k id : Nat) (v : V), f.captures[k]? = some id → captured[k]? = some v →
    ((f.locals.getD id default).kind = .pointer ∧ (f.locals.getD id default).isLent = false ∧ ∃ b k f, v = .addr b k f) ∨
    ((f.locals.getD id default).isLent = true ∧ ((f.locals.getD id default).kind ≠ .pointer → v.addrs = [])) ∨ ((f.locals.getD id default).kind = .borrowed ∧ v.isData = true)
  sources : ∀ (k id : Nat) (v u : V), f.captures[k]? = some id → captured[k]? = some v → (f.locals.getD id default).kind ≠ .pointer ∨ (f.locals.getD id default).isLent = true →
    u ∈ v.seen :: v.seen.views → u.refs = [] ∨ ∃ w : Way, c.isRoot w.root ∧ Holds m (home w.root) w.path u ∧
    (∀ a, (c.interest m s).alone a → ¬ w.le a) ∧ (∀ a, (c.interest m s).way a → a.le w ∨ Sep w a) ∧ ∀ a ∈ addrs, ∀ b, Points c m b a → Sep w b

theorem idxOf_nodup {l : List Nat} (h : l.Nodup) {k a : Nat} (hk : l[k]? = some a) : l.idxOf a = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b l ih =>
    cases k with
    | zero => simp at hk; subst hk; simp
    | succ k =>
      have hk : l[k]? = some a := by simpa using hk
      have hne : b ≠ a := fun e => (List.nodup_cons.mp h).1 (e ▸ List.mem_iff_getElem?.mpr ⟨k, hk⟩)
      rw [List.idxOf_cons, beq_eq_false_iff_ne.mpr hne]
      simp [ih (List.nodup_cons.mp h).2 hk]

theorem mem_allSeen {isCaptured : Bool} {args : List Arg} {vs : List V} {i : Nat} {arg : Arg} {u v : V} (ha : args[i]? = some arg) (hv : vs[i]? = some v)
    (hu : u ∈ seenIn isCaptured arg v) : u ∈ allSeen isCaptured args vs := by
  induction args generalizing i vs with
  | nil => simp at ha
  | cons a args ih =>
    cases vs with
    | nil => simp at hv
    | cons w vs =>
      simp only [allSeen, List.mem_append]
      cases i with
      | zero => simp at ha hv; subst ha; subst hv; exact .inl hu
      | succ i => exact .inr (ih (by simpa using ha) (by simpa using hv))

theorem call_arrives (h : Inv c given m s) {f : Function} (hfits : f.fits = true) {args : List Arg} {vs : List V} (hlen : args.length = vs.length)
    (hshape : ∀ (i : Nat) (arg : Arg) (v : V), args[i]? = some arg → vs[i]? = some v → Shape' c false arg v)
    (htakes : args.length = f.signature.params.length ∧ ∀ (i : Nat) (arg : Arg) (param : Param), args[i]? = some arg → f.signature.params[i]? = some param → Takes c param arg)
    {captured : List V} (hcap : Captured c m s f captured (vs.flatMap (·.addrs) ++ captured.flatMap (·.addrs)))
    (hflat : (vs.flatMap (·.addrs) ++ captured.flatMap (·.addrs)).Pairwise fun a a' => ∀ w w', Points c m w a → Points c m w' a' → Sep w w')
    (hopens : ∀ a ∈ vs.flatMap (·.addrs) ++ captured.flatMap (·.addrs), ∃ ls w, NewOpen c m s ls a w ∧ (c.core m s).Free w)
    (hsources : ∀ u ∈ allSeen false args vs, u.refs = [] ∨ ∃ w : Way, c.isRoot w.root ∧ Holds m (home w.root) w.path u ∧
      (∀ a, (c.interest m s).alone a → ¬ w.le a) ∧ (∀ a, (c.interest m s).way a → a.le w ∨ Sep w a) ∧
      ∀ a ∈ vs.flatMap (·.addrs) ++ captured.flatMap (·.addrs), ∀ b, Points c m b a → Sep w b)
    (hgiven : ∀ a, given a = extra a + occ a (ofList (List.zipWith (fun arg v => if arg.isOwn then v else .nil) args vs))) {site : Site} (hsite : site.function = f) (hoff : site.off = c.top) :
    Arrives c extra m (m.enter site vs captured) s site ((List.range vs.length).zip vs ++ f.captures.zip (captured.map (·.seen))) := by
  subst hsite
  simp only [Function.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfits
  obtain ⟨⟨⟨⟨htake, _⟩, hnd⟩, hcaps⟩, _⟩ := hfits
  have hn : vs.length = site.function.signature.params.length := by rw [← hlen]; exact htakes.1
  have hwidth : vs.length ≤ site.width := by
    have := congrArg List.length htake
    rw [List.length_take] at this; rw [hn]; show _ ≤ site.function.locals.length; omega
  have param_ : ∀ {id}, id < vs.length → site.function.signature.params[id]? = some (site.var id) := by
    intro id hid
    rw [← htake, List.getElem?_take_of_lt (by rw [← hn]; exact hid)]
    have : id < site.function.locals.length := Nat.lt_of_lt_of_le hid hwidth
    simp [Context.var, List.getD, this]
  have loc_ : ∀ {id}, id < site.width → (m.enter site vs captured).loc (site.slot id) = if id < vs.length then vs[id]? else if id ∈ site.function.captures then
      (captured[site.function.captures.idxOf id]?).map (·.seen) else if (site.type (site.var id).ty).size = 0 ∧ (site.var id).kind = .owned then some .nil else none := by
    intro id hid
    have h₁ : site.off ≤ site.slot id ∧ site.slot id < site.top := ⟨by simp [Site.slot], by simp only [Site.slot, Site.top]; omega⟩
    have h₂ : site.slot id - site.off = id := by simp [Site.slot]
    simp only [Mem.enter, h₁, and_self, if_true, h₂]
  -- What is in the list.
  have first : ∀ {id v}, (id, v) ∈ (List.range vs.length).zip vs → id < vs.length ∧ vs[id]? = some v := by
    intro id v hin
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hin
    rw [List.getElem?_zip_eq_some] at hi
    have hlt : i < vs.length := by have := hi.2; exact (List.getElem?_eq_some_iff.mp this).1
    simp [hlt] at hi
    obtain ⟨rfl, hv⟩ := hi
    exact ⟨hlt, by simp [hlt, hv]⟩
  have second : ∀ {id v}, (id, v) ∈ site.function.captures.zip (captured.map (·.seen)) → ∃ (k : Nat) (w : V), site.function.captures[k]? = some id ∧ captured[k]? = some w ∧ v = w.seen := by
    intro id v hin
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hin
    rw [List.getElem?_zip_eq_some, List.getElem?_map] at hi
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp hi.2
    exact ⟨i, w, hi.1, hw, e.symm⟩
  have cap_ : ∀ {k id}, site.function.captures[k]? = some id → vs.length ≤ id ∧ id < site.width ∧ (site.var id).kind ≠ .owned ∧ site.function.captures.idxOf id = k := by
    intro k id hk
    have hin := List.mem_iff_getElem?.mpr ⟨k, hk⟩
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hcaps id hin
    refine ⟨by rw [hn]; exact h₁, h₂, h₃, ?_⟩
    exact idxOf_nodup hnd hk
  have param_kind : ∀ {id v}, id < vs.length → vs[id]? = some v → ∃ arg, args[id]? = some arg ∧ Shape' c false arg v ∧ Takes c (site.var id) arg := by
    intro id v hid hv
    have hid' : id < args.length := by rw [hlen]; exact hid
    refine ⟨args[id], by simp [hid'], hshape id _ v (by simp [hid']) hv, htakes.2 id _ _ (by simp [hid']) (param_ hid)⟩
  have flat_ : ((List.range vs.length).zip vs ++ site.function.captures.zip (captured.map (·.seen))).flatMap (·.2.addrs) = vs.flatMap (·.addrs) ++ captured.flatMap (·.addrs) := by
    rw [List.flatMap_append]
    congr 1
    · have : ∀ (xs : List Nat) (ys : List V), xs.length = ys.length → (xs.zip ys).flatMap (·.2.addrs) = ys.flatMap (·.addrs) := by
        intro xs ys
        induction xs generalizing ys with
        | nil => intro h; cases ys with | nil => rfl | cons => cases h
        | cons x xs ih => intro h; cases ys with | nil => cases h | cons y ys => simp [ih ys (by simpa using h)]
      exact this _ _ (by simp)
    · have : ∀ (xs : List Nat) (ys : List V), xs.length = ys.length → (xs.zip (ys.map (·.seen))).flatMap (·.2.addrs) = ys.flatMap (·.addrs) := by
        intro xs ys
        induction xs generalizing ys with
        | nil => intro h; cases ys with | nil => rfl | cons => cases h
        | cons x xs ih => intro h; cases ys with | nil => cases h | cons y ys => simp [ih ys (by simpa using h)]
      exact this _ _ hcap.length
  refine ⟨hoff, fun i hi => ?_, ⟨rfl, rfl, rfl⟩, fun id => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ¬ (site.off ≤ i ∧ i < site.top) := by rw [hoff]; omega
    simp only [Mem.enter, this, if_false]
  · simp only [Context.isGiven, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_append]
    constructor
    · rintro (hid | hid)
      · have hid : id < vs.length := by rw [hn]; exact hid
        refine ⟨vs[id], .inl (List.mem_iff_getElem?.mpr ⟨id, ?_⟩)⟩
        rw [List.getElem?_zip_eq_some]; simp [hid]
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hid
        have hk' : k < captured.length := by rw [← hcap.length]; exact hk
        refine ⟨captured[k].seen, .inr (List.mem_iff_getElem?.mpr ⟨k, ?_⟩)⟩
        rw [List.getElem?_zip_eq_some]; simp [hk, hk']
    · rintro ⟨v, hin | hin⟩
      · exact .inl (by rw [← hn]; exact (first hin).1)
      · obtain ⟨k, w, h₁, _⟩ := second hin; exact .inr (List.mem_iff_getElem?.mpr ⟨k, h₁⟩)
  · intro id v hin
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨h₁, h₂⟩ := first hin
      have hid : id < site.width := Nat.lt_of_lt_of_le h₁ hwidth
      exact ⟨hid, by rw [loc_ hid, if_pos h₁]; exact h₂⟩
    · obtain ⟨k, w, h₁, h₂, rfl⟩ := second hin
      obtain ⟨h₃, h₄, _, h₅⟩ := cap_ h₁
      exact ⟨h₄, by rw [loc_ h₄, if_neg (by omega), if_pos (List.mem_iff_getElem?.mpr ⟨k, h₁⟩), h₅, h₂]; rfl⟩
  · intro id hid hg
    simp only [Context.isGiven, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg
    rw [loc_ hid, if_neg (by rw [hn]; exact hg.1), if_neg (by simpa using hg.2)]
  · intro id v hin hp
    simp only [Context.isPointer, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨h₁, h₂⟩ := first hin
      obtain ⟨arg, _, hs, ht⟩ := param_kind h₁ h₂
      cases hs with
      | addr => exact ⟨_, _, _, rfl⟩
      | own | const => rw [show (site.var id).kind = _ from ht] at hp; cases hp.1
      | read => rw [show (site.var id).kind = _ from ht.1] at hp; cases hp.1
      | lend => rw [ht.2] at hp; cases hp.2
    · obtain ⟨k, w, h₁, h₂, rfl⟩ := second hin
      rcases hcap.holds k id w h₁ h₂ with ⟨_, _, b, k, f, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · exact ⟨b, k, f, rfl⟩
      · rw [show (site.var id).isLent = true from h'] at hp; cases hp.2
      · rw [show (site.var id).kind = .borrowed from h'] at hp; cases hp.1
  · intro id v hin hp hl
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨h₁, h₂⟩ := first hin
      obtain ⟨arg, _, hs, ht⟩ := param_kind h₁ h₂
      cases hs with
      | addr => simp [Context.isPointer, ht.1, ht.2] at hp
      | own hd => exact hd
      | read _ hd => exact hd (ht.2.resolve_left (by simp [hl]))
      | const => rfl
      | lend => rw [ht.2] at hl; cases hl
    · obtain ⟨k, w, h₁, h₂, rfl⟩ := second hin
      rcases hcap.holds k id w h₁ h₂ with ⟨h', h'', _⟩ | ⟨h', _⟩ | ⟨_, hd⟩
      · simp only [Context.isPointer, show (site.var id).kind = .pointer from h', show (site.var id).isLent = false from h''] at hp; cases hp
      · rw [show (site.var id).isLent = true from h'] at hl; cases hl
      · cases w <;> first | exact hd | cases hd
  · intro id v hin hk
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨h₁, h₂⟩ := first hin
      obtain ⟨arg, _, hs, ht⟩ := param_kind h₁ h₂
      cases hs with
      | own hd => exact data_addrs hd
      | read ha => exact ha
      | const => rfl
      | addr | lend => exact absurd ht.1 hk
    · obtain ⟨k, w, h₁, h₂, rfl⟩ := second hin
      rw [seen_addrs]
      rcases hcap.holds k id w h₁ h₂ with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨_, hd⟩
      · exact absurd h' hk
      · exact h' hk
      · exact data_addrs hd
  · intro id v hin hk
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨h₁, h₂⟩ := first hin
      obtain ⟨arg, _, hs, ht⟩ := param_kind h₁ h₂
      cases hs with
      | own hd => exact hd
      | read => rw [ht.1] at hk; cases hk
      | const => rfl
      | addr | lend => rw [ht.1] at hk; cases hk
    · obtain ⟨k, w, h₁, _⟩ := second hin
      exact absurd hk (cap_ h₁).2.2.1
  · rw [flat_]; exact hflat
  · rw [flat_]; exact hopens
  · intro id v u hin hu
    rw [flat_]
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨h₁, h₂⟩ := first hin
      obtain ⟨arg, ha, hs, ht⟩ := param_kind h₁ h₂
      have seen_ : u ∈ seenIn false arg v → u ∈ allSeen false args vs := mem_allSeen ha h₂
      simp only [sourcesOf, List.mem_append] at hu
      cases hs with
      | own hd => rw [data_views hd] at hu; simp [show (site.var id).kind = .owned from ht] at hu
      | const => simp [V.views] at hu; left; rw [hu.2]; rfl
      | addr => simp [V.views, Context.isPointer, ht.1, ht.2] at hu
      | lend | read =>
        refine hsources u (seen_ ?_)
        simp only [seenIn, Bool.false_eq_true, if_false, List.mem_cons] at hu ⊢
        rcases hu with hu | hu
        · split at hu
          · exact .inl (by simpa using hu)
          · cases hu
        · exact .inr hu
    · obtain ⟨k, w, h₁, h₂, rfl⟩ := second hin
      by_cases hp : (site.function.locals.getD id default).kind ≠ .pointer ∨ (site.function.locals.getD id default).isLent = true
      · refine hcap.sources k id w u h₁ h₂ hp ?_
        simp only [sourcesOf, List.mem_append] at hu
        rcases hu with hu | hu
        · split at hu
          · simp only [List.mem_singleton] at hu; simp [hu]
          · cases hu
        · exact List.mem_cons_of_mem _ hu
      · simp only [not_or, ne_eq, Classical.not_not, Bool.not_eq_true] at hp
        rcases hcap.holds k id w h₁ h₂ with ⟨_, _, b, k, f, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
        · simp [sourcesOf, V.seen, V.views, Context.isPointer, show (site.var id).kind = .pointer from hp.1, show (site.var id).isLent = false from hp.2] at hu
        · rw [hp.2] at h'; cases h'
        · rw [hp.1] at h'; cases h'
  · intro a
    rw [h.counts.count a, hgiven a]
    have : (sum site.width fun id => if (site.var id).kind = .owned then (((m.enter site vs captured).loc (site.slot id)).map (occ a)).getD 0 else 0) =
        occ a (ofList (List.zipWith (fun arg v => if arg.isOwn then v else .nil) args vs)) := by
      rw [occ_ofList, ← sum_list _ (n := site.width) (by simp [hlen, hwidth])]
      refine sum_congr fun id hid => ?_
      rw [loc_ hid]
      by_cases hv : id < vs.length
      · have h₂ : vs[id]? = some vs[id] := by simp [hv]
        obtain ⟨arg, ha, _, ht⟩ := param_kind hv h₂
        rw [if_pos hv, h₂]
        simp only [List.getElem?_map, List.getElem?_zipWith, ha, h₂, Option.map_some, Option.getD_some]
        cases arg with
        | own => simp [show (site.var id).kind = .owned from ht]
        | borrow i =>
          have hkb : (site.var id).kind = .borrowed := by cases i <;> first | exact ht | exact ht.1
          simp [hkb, occ]
        | «mut» | lend => simp [ht.1, occ]
      · rw [if_neg hv]
        have : (List.zipWith (fun arg v => if arg.isOwn then v else V.nil) args vs)[id]? = none := by simp [hlen]; omega
        simp only [List.getElem?_map, this, Option.map_none, Option.getD_none]
        split
        · rename_i hk
          split
          · rename_i hin
            obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hin
            exact absurd hk (cap_ (k := k) (by simp [hk'])).2.2.1
          · split <;> rfl
        · rfl
    rw [this]; omega

end Mir
