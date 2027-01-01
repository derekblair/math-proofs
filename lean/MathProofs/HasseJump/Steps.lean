import MathProofs.HasseJump.Correct

/-!
# The steps of the programme preserve the invariant of the tables

The four operations on tables preserve `Correct`: the empty table is correct for the relation
with no arcs (`init_correct`); restricting every entry to the first positions of the bag keeps
the table correct (`forgetTab_correct`, the bag loses its last element); the join of two tables
correct for two relations of arcs that are disjoint and meet only in the bag is correct for
their union (`join_correct`); introducing an arc keeps the table correct (`arcStep_correct`).
Two consequences for the recurrence at a vertex: a fold of joins over a list of tables correct
for pairwise independent relations is correct for their union (`joinFold_correct`), and the
fold that introduces the arcs between the last element of the bag and the earlier ones is
correct for the arcs it introduces (`arcsFold_correct`).
-/

namespace HasseJump

open Finset

section Steps

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (wt : V × V → ℕ)

/-! ### Relations of arcs -/

/-- The relation with no arcs. -/
def noArcs : V → V → Bool := fun _ _ => false

/-- The union of two relations of arcs. -/
def unionR (E E' : V → V → Bool) : V → V → Bool := fun x y => E x y || E' x y

/-- The relation `E` with one more arc, from `u` to `v`. -/
def addArc (E : V → V → Bool) (u v : V) : V → V → Bool :=
  fun x y => E x y || decide (x = u ∧ y = v)

omit [DecidableEq V] [Fintype V] in
theorem unionR_true {E E' : V → V → Bool} {x y : V} : unionR E E' x y = true ↔ E x y = true ∨ E' x y = true := by
  simp [unionR]

omit [Fintype V] in
theorem addArc_true {E : V → V → Bool} {u v x y : V} :
    addArc E u v x y = true ↔ E x y = true ∨ (x = u ∧ y = v) := by
  simp [addArc]

omit [DecidableEq V] [Fintype V] in
theorem real_of_sub (E E' : V → V → Bool) (S : V → V → Bool) (lam : V → ℕ)
    (hsub : ∀ x y, E' x y = true → E x y = true) (hS : ∀ x y, S x y = true → E' x y = true)
    (h : Real E S lam) : Real E' S lam :=
  ⟨hS, h.2.1, h.2.2.1, fun x y hc => h.2.2.2 x y (hsub x y hc)⟩

/-- The elements that an arc of `E` enters or leaves. -/
def endsOf (E : V → V → Bool) : Finset V := (arcsOf E).image Prod.fst ∪ (arcsOf E).image Prod.snd

theorem mem_endsOf {E : V → V → Bool} {z : V} :
    z ∈ endsOf E ↔ (∃ y, E z y = true) ∨ (∃ y, E y z = true) := by
  constructor
  · intro hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨q, hq, hqz⟩ := Finset.mem_image.1 h
      exact Or.inl ⟨q.2, by rw [← hqz]; exact mem_arcsOf.1 (by rw [Prod.mk.eta]; exact hq)⟩
    · obtain ⟨q, hq, hqz⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨q.1, by rw [← hqz]; exact mem_arcsOf.1 (by rw [Prod.mk.eta]; exact hq)⟩
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_image.2 ⟨(z, y), mem_arcsOf.2 hy, rfl⟩))
    · exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨(y, z), mem_arcsOf.2 hy, rfl⟩))

theorem arcsOf_true {E : V → V → Bool} {x y : V} (h : E x y = true) : x ∈ endsOf E ∧ y ∈ endsOf E :=
  ⟨mem_endsOf.2 (Or.inl ⟨y, h⟩), mem_endsOf.2 (Or.inr ⟨x, h⟩)⟩


/-- Two relations of arcs are *apart* with respect to a bag when no arc is in both and an
element outside the bag carries arcs of at most one of them: their selections glue along the
bag. -/
def Apart (B : List V) (E E' : V → V → Bool) : Prop :=
  (∀ x y, E x y = true → E' x y = false) ∧ ∀ z ∈ endsOf E, z ∈ endsOf E' → z ∈ B

theorem apart_noArcs (B : List V) (E : V → V → Bool) : Apart B noArcs E := by
  refine ⟨fun x y h => Bool.noConfusion h, ?_⟩
  intro z hz
  rw [mem_endsOf] at hz
  rcases hz with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact Bool.noConfusion hy
  · exact Bool.noConfusion hy

theorem apart_union_left (B : List V) (E₁ E₂ E' : V → V → Bool) (h₁ : Apart B E₁ E')
    (h₂ : Apart B E₂ E') : Apart B (unionR E₁ E₂) E' := by
  refine ⟨?_, ?_⟩
  · intro x y h
    rcases unionR_true.1 h with h' | h'
    · exact h₁.1 x y h'
    · exact h₂.1 x y h'
  · intro z hz hz'
    rw [mem_endsOf] at hz
    rcases hz with ⟨y, hy⟩ | ⟨y, hy⟩
    · rcases unionR_true.1 hy with h | h
      · exact h₁.2 z (mem_endsOf.2 (Or.inl ⟨y, h⟩)) hz'
      · exact h₂.2 z (mem_endsOf.2 (Or.inl ⟨y, h⟩)) hz'
    · rcases unionR_true.1 hy with h | h
      · exact h₁.2 z (mem_endsOf.2 (Or.inr ⟨y, h⟩)) hz'
      · exact h₂.2 z (mem_endsOf.2 (Or.inr ⟨y, h⟩)) hz'

theorem apart_symm {B : List V} {E E' : V → V → Bool} (h : Apart B E E') : Apart B E' E := by
  refine ⟨fun x y hx => ?_, fun z hz hz' => h.2 z hz' hz⟩
  cases hE : E x y with
  | false => rfl
  | true =>
    rw [h.1 x y hE] at hx
    exact Bool.noConfusion hx

/-! ### The size of a selection -/

/-- A selection whose arcs are those of `S₁` or of `S₂`, with no arc in both, has the sum of
their sizes. -/
theorem weight_union {S S₁ S₂ : V → V → Bool}
    (h : ∀ x y, S x y = true ↔ S₁ x y = true ∨ S₂ x y = true)
    (hd : ∀ x y, S₁ x y = true → S₂ x y = false) :
    selectionWeight wt S = selectionWeight wt S₁ + selectionWeight wt S₂ := by
  have harcs : arcsOf S = arcsOf S₁ ∪ arcsOf S₂ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, mem_arcsOf]
    exact h a b
  have hdisj : Disjoint (arcsOf S₁) (arcsOf S₂) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hq hq'
    have h2 := hd a b (mem_arcsOf.1 hq)
    have h3 : S₂ a b = true := mem_arcsOf.1 hq'
    rw [h2] at h3
    exact Bool.noConfusion h3
  unfold selectionWeight
  rw [harcs, Finset.sum_union hdisj]

theorem weight_addArc {S : V → V → Bool} {u v : V} (h : S u v = false) :
    selectionWeight wt (addArc S u v) = selectionWeight wt S + wt (u, v) := by
  have harcs : arcsOf (addArc S u v) = insert (u, v) (arcsOf S) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_insert, mem_arcsOf, addArc_true, Prod.ext_iff]
    exact Or.comm
  unfold selectionWeight
  rw [harcs, Finset.sum_insert (by simp [mem_arcsOf, h]), Nat.add_comm]

omit [DecidableEq V] in
theorem weight_eq_zero {S : V → V → Bool} (h : ∀ x y, S x y = false) : selectionWeight wt S = 0 := by
  unfold selectionWeight
  suffices h0 : arcsOf S = ∅ by simp [h0]
  refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
  have h3 := mem_arcsOf.1 hq
  rw [h q.1 q.2] at h3
  exact Bool.noConfusion h3

omit [DecidableEq V] in
theorem weight_noArcs : selectionWeight wt (noArcs : V → V → Bool) = 0 :=
  weight_eq_zero wt fun _ _ => rfl

/-! ### The lengths of the programme's states -/

theorem length_of_mem_vecs {b k : ℕ} {l : List ℕ} (h : l ∈ vecs b k) : l.length = k :=
  ((mem_vecs b k l).1 h).1

theorem length_of_mem_bitVecs {b : ℕ} {l : List Bool} (h : l ∈ bitVecs b) : l.length = b :=
  (mem_bitVecs b l).1 h

theorem allStates_lengths {b : ℕ} {s : State} (h : s ∈ allStates b) :
    s.g.length = b ∧ s.ib.length = b ∧ s.ob.length = b := by
  obtain ⟨hg, hi, ho⟩ := (mem_allStates b s).1 h
  exact ⟨length_of_mem_vecs ((mem_allCodes b s.g).1 hg).1, length_of_mem_bitVecs hi,
    length_of_mem_bitVecs ho⟩

omit [Fintype V] in
/-- Every code of the programme on a bag without repetitions is the code of a labeling. -/
theorem exists_codeL (B : List V) (hb : B.Nodup) {g : List ℕ} (hg : g ∈ allCodes B.length) :
    ∃ lam : V → ℕ, codeL B lam = g := by
  obtain ⟨hv, hs⟩ := (mem_allCodes B.length g).1 hg
  have hlen := length_of_mem_vecs hv
  refine ⟨fun x => g.getD (B.idxOf x) 0, ?_⟩
  refine ext_getD 0 (by rw [codeL_length, hlen]) fun p hp => ?_
  have hpB : p < B.length := by rw [codeL_length] at hp; exact hp
  have hself : g.getD p 0 = cnt g B.length p :=
    of_decide_eq_true (List.all_eq_true.1 hs p (List.mem_range.2 hpB))
  rw [codeL_getD B _ hpB]
  have hidx : B.idxOf B[p] = p := List.get_idxOf hb ⟨p, hpB⟩
  rw [hidx]
  refine Eq.trans ?_ hself.symm
  cases B with
  | nil =>
    have hg0 : g = [] := by
      have : g ∈ vecs 1 0 := hv
      rw [vecs] at this
      exact List.mem_singleton.1 this
    subst hg0
    simp [cnt]
  | cons b B' =>
    have hstep : ((b :: B').filter fun y => decide (g.getD ((b :: B').idxOf y) 0 ≤ g.getD p 0)).length
        = (((b :: B').take (b :: B').length).filter
            (fun y => decide (g.getD ((b :: B').idxOf y) 0 ≤ g.getD p 0))).length := by
      rw [List.take_length]
    rw [hstep, ← card_range_getD (b :: B') hb le_rfl b
      (fun y => decide (g.getD ((b :: B').idxOf y) 0 ≤ g.getD p 0))]
    refine congrArg _ (Finset.filter_congr fun q hq => ?_)
    have hqB : q < (b :: B').length := Finset.mem_range.1 hq
    have hqidx : (b :: B').idxOf (b :: B')[q] = q := List.get_idxOf hb ⟨q, hqB⟩
    rw [show (b :: B').getD q b = (b :: B')[q] from by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqB, Option.getD_some],
      hqidx]
    simp only [decide_eq_true_eq]

/-! ### Entries of the tables -/

theorem mem_init_iff {U : List State} {s : State} {w : ℕ} :
    (s, w) ∈ init U ↔ s ∈ U ∧ s.ib.all not = true ∧ s.ob.all not = true ∧ w = 0 := by
  simp only [init, List.mem_map, List.mem_filter, Bool.and_eq_true, Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs, hi, hw⟩
    subst hi
    exact ⟨hs.1, hs.2.1, hs.2.2, hw.symm⟩
  · rintro ⟨hs, hi, ho, hw⟩
    exact ⟨s, ⟨hs, hi, ho⟩, rfl, hw.symm⟩

theorem getD_eq_false_of_all_not {l : List Bool} (h : l.all not = true) {k : ℕ} (hk : k < l.length) :
    l.getD k false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have := List.all_eq_true.1 h l[k] (List.getElem_mem hk)
  simpa using this

omit [DecidableEq V] in
theorem inBits_all_not {S : V → V → Bool} (B : List V) (h : ∀ x y, S y x = false) :
    (inBits S B).all not = true := by
  rw [inBits, List.all_eq_true]
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨y, hy⟩
  rw [h x y] at hy
  exact Bool.noConfusion hy

omit [DecidableEq V] in
theorem outBits_all_not {S : V → V → Bool} (B : List V) (h : ∀ x y, S x y = false) :
    (outBits S B).all not = true := by
  rw [outBits, List.all_eq_true]
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨y, hy⟩
  rw [h x y] at hy
  exact Bool.noConfusion hy

/-- Reading the selected incoming bits of a bag. -/
theorem inBits_getD' {S : V → V → Bool} {B : List V} {k : ℕ} (hk : k < B.length) :
    (inBits S B).getD k false = decide (∃ y, S y B[k] = true) := by
  rw [inBits, getD_map _ _ hk]

theorem outBits_getD' {S : V → V → Bool} {B : List V} {k : ℕ} (hk : k < B.length) :
    (outBits S B).getD k false = decide (∃ y, S B[k] y = true) := by
  rw [outBits, getD_map _ _ hk]

/-- Selecting an arc sets the incoming bit of its head and leaves the other incoming bits. -/
theorem inBits_addArc (S : V → V → Bool) {u v : V} (B : List V) (hb : B.Nodup)
    (hv : v ∈ B) : inBits (addArc S u v) B = setBit (inBits S B) (B.idxOf v) := by
  refine ext_getD false (by rw [inBits_length, setBit_length, inBits_length]) fun k hk => ?_
  have hkB : k < B.length := by rw [inBits_length] at hk; exact hk
  have hkS : k < (inBits S B).length := by rw [inBits_length]; exact hkB
  rw [inBits_getD' hkB, setBit_getD _ _ _ hkS]
  by_cases hkv : k = B.idxOf v
  · subst hkv
    have hvk : B[B.idxOf v] = v := List.idxOf_get (idxOf_lt_length hv)
    simp only [reduceIte, hvk, decide_eq_true_eq]
    exact ⟨u, addArc_true.2 (Or.inr ⟨rfl, rfl⟩)⟩
  · have hne : B[k] ≠ v := fun he => hkv (by rw [← he]; exact (List.get_idxOf hb ⟨k, hkB⟩).symm)
    simp only [hkv, reduceIte, inBits_getD' hkB, decide_eq_decide]
    constructor
    · rintro ⟨y, hy⟩
      rcases addArc_true.1 hy with h | ⟨rfl, h2⟩
      · exact ⟨y, h⟩
      · exact absurd h2 hne
    · rintro ⟨y, hy⟩
      exact ⟨y, addArc_true.2 (Or.inl hy)⟩

/-- Selecting an arc sets the outgoing bit of its tail and leaves the other outgoing bits. -/
theorem outBits_addArc (S : V → V → Bool) {u v : V} (B : List V) (hb : B.Nodup)
    (hu : u ∈ B) : outBits (addArc S u v) B = setBit (outBits S B) (B.idxOf u) := by
  refine ext_getD false (by rw [outBits_length, setBit_length, outBits_length]) fun k hk => ?_
  have hkB : k < B.length := by rw [outBits_length] at hk; exact hk
  have hkS : k < (outBits S B).length := by rw [outBits_length]; exact hkB
  rw [outBits_getD' hkB, setBit_getD _ _ _ hkS]
  by_cases hku : k = B.idxOf u
  · subst hku
    have huk : B[B.idxOf u] = u := List.idxOf_get (idxOf_lt_length hu)
    simp only [reduceIte, huk, decide_eq_true_eq]
    exact ⟨v, addArc_true.2 (Or.inr ⟨rfl, rfl⟩)⟩
  · have hne : B[k] ≠ u := fun he => hku (by rw [← he]; exact (List.get_idxOf hb ⟨k, hkB⟩).symm)
    simp only [hku, reduceIte, outBits_getD' hkB, decide_eq_decide]
    constructor
    · rintro ⟨y, hy⟩
      rcases addArc_true.1 hy with h | ⟨h1, rfl⟩
      · exact ⟨y, h⟩
      · exact absurd h1 hne
    · rintro ⟨y, hy⟩
      exact ⟨y, addArc_true.2 (Or.inl hy)⟩


/-! ### The empty table -/

omit [DecidableEq V] [Fintype V] in
theorem real_noArcs (lam : V → ℕ) : Real noArcs (noArcs : V → V → Bool) lam :=
  ⟨fun _ _ h => Bool.noConfusion h, fun _ _ _ hy _ => Bool.noConfusion hy,
    fun _ _ _ hy _ => Bool.noConfusion hy, fun _ _ hc => Bool.noConfusion hc⟩

/-- **The empty table is correct for the relation with no arcs.** -/
theorem init_correct (B : List V) (hb : B.Nodup) {U : List State}
    (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length) :
    Correct wt noArcs B (init U) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨s, w⟩ := e
    obtain ⟨hs, hi, ho, hw⟩ := (mem_init_iff).1 he
    subst hw
    obtain ⟨hg, hib, hob⟩ := (mem_allStates B.length s).1 ((hU s).1 hs)
    obtain ⟨lam, hlam⟩ := exists_codeL B hb hg
    have hlen := allStates_lengths ((mem_allStates B.length s).2 ⟨hg, hib, hob⟩)
    refine ⟨noArcs, lam, real_noArcs lam, by rw [weight_noArcs wt], ?_⟩
    show s = stateOf noArcs B lam
    have hibl : s.ib.length = B.length := hlen.2.1
    have hobl : s.ob.length = B.length := hlen.2.2
    rw [State.mk.injEq]
    refine ⟨hlam.symm, ?_, ?_⟩
    · show s.ib = inBits noArcs B
      refine ext_getD false (by rw [inBits_length, hibl]) fun k hk => ?_
      rw [getD_eq_false_of_all_not hi hk, inBits_getD' (by rw [hibl] at hk; exact hk)]
      simp [noArcs]
    · show s.ob = outBits noArcs B
      refine ext_getD false (by rw [outBits_length, hobl]) fun k hk => ?_
      rw [getD_eq_false_of_all_not ho hk, outBits_getD' (by rw [hobl] at hk; exact hk)]
      simp [noArcs]
  · intro S lam hreal
    have hS : ∀ x y, S x y = false := fun x y => by
      cases h : S x y with
      | false => rfl
      | true => exact Bool.noConfusion (hreal.1 x y h)
    refine ⟨0, ?_, ?_⟩
    · exact (mem_init_iff).2 ⟨(hU _).2 (stateOf_mem_allStates S B lam hb),
        inBits_all_not B (fun x y => hS y x), outBits_all_not B (fun x y => hS x y), rfl⟩
    · rw [weight_eq_zero wt hS]

/-! ### Forgetting the last position -/

omit [Fintype V] in
theorem takeB_map_append (l r : List V) (f : V → Bool) :
    takeB l.length ((l ++ r).map f) = l.map f := by
  refine ext_getD false (by simp [takeB]) fun k hk => ?_
  have hkl : k < l.length := by simpa [takeB] using hk
  rw [takeB, getD_map _ _ (by simpa using hkl), List.getElem_range (by simpa using hkl),
    getD_map f false (by rw [List.length_append]; omega),
    List.getElem_append_left hkl, getD_map f false hkl]

/-- Restricting the state of a selection to the first positions of a longer bag gives its state
on the shorter bag. -/
theorem forget_stateOf (B : List V) (c : V) (S : V → V → Bool) (lam : V → ℕ)
    (hb : (B ++ [c]).Nodup) : forget (stateOf S (B ++ [c]) lam) = stateOf S B lam := by
  have hl : (codeL (B ++ [c]) lam).length = B.length + 1 := by simp [codeL_length]
  unfold forget stateOf
  simp only [hl, Nat.add_sub_cancel, State.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · refine ext_getD 0 (by simp [codeL_length]) fun p hp => ?_
    have hpB : p < B.length := by simpa using hp
    rw [getD_map _ _ (by simpa using hp), List.getElem_range (by simpa using hp),
      cnt_codeL_append B c lam hb hpB]
  · show takeB B.length ((B ++ [c]).map fun x => decide (∃ y, S y x = true)) = _
    rw [takeB_map_append]
    rfl
  · show takeB B.length ((B ++ [c]).map fun x => decide (∃ y, S x y = true)) = _
    rw [takeB_map_append]
    rfl

/-- **Forgetting the last position keeps the table correct.** -/
theorem forgetTab_correct (B : List V) (c : V) (E : V → V → Bool) {T : Table}
    (hT : Correct wt E (B ++ [c]) T) (hb : (B ++ [c]).Nodup) : Correct wt E B (forgetTab T) := by
  constructor
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨S, lam, hreal, hle, hstate⟩ := hT.real e' he'
    exact ⟨S, lam, hreal, hle, by rw [hstate]; exact forget_stateOf B c S lam hb⟩
  · intro S lam hreal
    obtain ⟨w, hw, hle⟩ := hT.cover S lam hreal
    refine ⟨w, List.mem_map.2 ⟨_, hw, ?_⟩, hle⟩
    rw [forget_stateOf B c S lam hb]

/-! ### Tables keyed by the maximum of a list of values -/

/-- An entry of such a table has the value of one of the list. -/
theorem flatMax_mem_vals {U : List State} {f : State → List ℕ} {s : State} {w : ℕ}
    (h : (s, w) ∈ U.flatMap fun s => bif 0 < (f s).length then [(s, maxList (f s))] else []) :
    s ∈ U ∧ ∃ v ∈ f s, w = v := by
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
  rw [Bool.cond_eq_ite] at hm
  split at hm
  · rw [List.mem_singleton] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨ha, maxList (f s),
      maxList_mem (List.ne_nil_of_length_pos (of_decide_eq_true ‹decide (0 < (f s).length) = true›)),
      rfl⟩
  · exact absurd hm (List.not_mem_nil)

/-- Every value of the list is below the value of the entry, which exists. -/
theorem mem_flatMax {U : List State} {f : State → List ℕ} {s : State} {v : ℕ}
    (hs : s ∈ U) (hv : v ∈ f s) :
    ((s, maxList (f s)) ∈ U.flatMap fun s => bif 0 < (f s).length then [(s, maxList (f s))] else []) ∧
      v ≤ maxList (f s) := by
  have hl : 0 < (f s).length := List.length_pos_of_mem hv
  refine ⟨List.mem_flatMap.2 ⟨s, hs, ?_⟩, le_maxList_of_mem hv⟩
  rw [Bool.cond_eq_ite]
  split
  · exact List.mem_singleton.2 rfl
  · next h => exact absurd (decide_eq_true hl) h

/-! ### Introducing an arc -/

/-- The values of the entries of `T` whose state is `s` and that leave the arc from `pa` to `pb`
unselected. -/
def arcValsU (pa pb : ℕ) (T : Table) (s : State) : List ℕ :=
  (T.filter fun e => stateEq e.1 s && decide (s.g.getD pa 0 < s.g.getD pb 0)).map Prod.snd

/-- The values, one more, of the entries of `T` whose state is that of `s` with the two slots of
the arc cleared, and whose code ties the two positions. -/
def arcValsS (gain : ℕ) (pa pb : ℕ) (T : Table) (s : State) : List ℕ :=
  (T.filter fun e =>
    stateEq e.1 ⟨s.g, clearBit s.ib pb, clearBit s.ob pa⟩ && s.ib.getD pb false &&
      s.ob.getD pa false && (e.1.g.getD pa 0 == e.1.g.getD pb 0)).map fun e => e.2 + gain

theorem arcStep_eq (gain : ℕ) (U : List State) (pa pb : ℕ) (T : Table) :
    weightedArcStep gain U pa pb T = U.flatMap fun s =>
      bif 0 < (arcValsU pa pb T s ++ arcValsS gain pa pb T s).length then
        [(s, maxList (arcValsU pa pb T s ++ arcValsS gain pa pb T s))] else [] :=
  rfl

theorem mem_arcValsU {pa pb : ℕ} {T : Table} {s : State} {w : ℕ} :
    w ∈ arcValsU pa pb T s ↔
      ∃ e ∈ T, stateEq e.1 s = true ∧ s.g.getD pa 0 < s.g.getD pb 0 ∧ w = e.2 := by
  simp only [arcValsU, List.mem_map, List.mem_filter, Bool.and_eq_true, and_assoc,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, h1, h2, rfl⟩
    exact ⟨e, he, h1, h2, rfl⟩
  · rintro ⟨e, he, h1, h2, rfl⟩
    exact ⟨e, he, h1, h2, rfl⟩

theorem mem_arcValsS {gain : ℕ} {pa pb : ℕ} {T : Table} {s : State} {w : ℕ} :
    w ∈ arcValsS gain pa pb T s ↔
      ∃ e ∈ T, stateEq e.1 ⟨s.g, clearBit s.ib pb, clearBit s.ob pa⟩ = true ∧
        s.ib.getD pb false = true ∧ s.ob.getD pa false = true ∧ e.1.g.getD pa 0 = e.1.g.getD pb 0 ∧
        w = e.2 + gain := by
  simp only [arcValsS, List.mem_map, List.mem_filter, Bool.and_eq_true, and_assoc]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨e, he, h1, hib, hob, hcode, rfl⟩
    exact ⟨e, he, h1, hib, hob, hcode, rfl⟩
  · rintro ⟨e, he, h1, hib, hob, hcode, rfl⟩
    exact ⟨e, he, h1, hib, hob, hcode, rfl⟩

/-- Setting a bit that is set leaves the list. -/
theorem setBit_clearBit_of_bit {l : List Bool} {k : ℕ} (hk : l.getD k false = true) :
    setBit (clearBit l k) k = l := by
  refine ext_getD false (by rw [setBit_length, clearBit_length]) fun p hp => ?_
  have hpl : p < l.length := by rw [setBit_length, clearBit_length] at hp; exact hp
  rw [setBit_getD _ _ _ (by rw [clearBit_length]; exact hpl), clearBit_getD _ _ _ hpl]
  by_cases h : p = k
  · subst h
    simp only [reduceIte]
    exact hk.symm
  · simp only [h, reduceIte]

/-- Clearing a bit after setting it is clearing it. -/
theorem clearBit_setBit (l : List Bool) (k : ℕ) : clearBit (setBit l k) k = clearBit l k := by
  refine ext_getD false (by simp [clearBit_length, setBit_length]) fun p hp => ?_
  have hpl : p < l.length := by rw [clearBit_length, setBit_length] at hp; exact hp
  rw [clearBit_getD _ _ _ (by rw [setBit_length]; exact hpl), clearBit_getD _ _ _ hpl,
    setBit_getD _ _ _ hpl]
  by_cases h : p = k
  · subst h
    simp only [reduceIte]
  · simp only [h, reduceIte]

/-- Clearing a bit that is clear leaves the list. -/
theorem clearBit_of_bit_false {l : List Bool} {k : ℕ} (hk : l.getD k false = false) :
    clearBit l k = l := by
  refine ext_getD false (by rw [clearBit_length]) fun p hp => ?_
  have hpl : p < l.length := by rw [clearBit_length] at hp; exact hp
  rw [clearBit_getD _ _ _ hpl]
  by_cases h : p = k
  · subst h
    simp only [reduceIte]
    exact hk.symm
  · simp only [h, reduceIte]


/-! ### Selecting an arc keeps a realized selection realized -/

omit [Fintype V] in
/-- **Removing an arc from a selection.** -/
theorem exists_removeArc (S' : V → V → Bool) (u v : V) (hsuv : S' u v = true) :
    ∃ S : V → V → Bool, addArc S u v = S' ∧ S u v = false ∧
      ∀ x y, S' x y = true ↔ S x y = true ∨ (x = u ∧ y = v) := by
  refine ⟨fun x y => S' x y && !(decide (x = u) && decide (y = v)), ?_, ?_, ?_⟩
  · funext x y
    by_cases h : x = u ∧ y = v
    · obtain ⟨rfl, rfl⟩ := h
      simp [addArc, hsuv]
    · have hd : (decide (x = u) && decide (y = v)) = false := by
        rcases not_and_or.1 h with h' | h'
        · simp [h']
        · simp [h']
      have hd2 : decide (x = u ∧ y = v) = false := decide_eq_false h
      simp only [addArc, hd, Bool.not_false, Bool.and_true, hd2, Bool.or_false]
  · simp
  · intro x y
    by_cases h : x = u ∧ y = v
    · obtain ⟨rfl, rfl⟩ := h
      simp [hsuv]
    · have hd : (decide (x = u) && decide (y = v)) = false := by
        rcases not_and_or.1 h with h' | h'
        · simp [h']
        · simp [h']
      simp only [hd, Bool.not_false, Bool.and_true]
      simp [h]

omit [Fintype V] in
/-- Adding the selected arc keeps the outgoing degrees at most one. -/
theorem outOk_addArc {S : V → V → Bool} {u v : V} (h : OutOk S) (hout : ∀ y, S u y = false) :
    OutOk (addArc S u v) := by
  intro x y z hy hz
  rcases addArc_true.1 hy with hy' | hxy
  · rcases addArc_true.1 hz with hz' | hxz
    · exact h x y z hy' hz'
    · obtain ⟨hxu, -⟩ := hxz
      rw [hxu] at hy'
      exact absurd hy' (Bool.eq_false_iff.1 (hout y))
  · obtain ⟨hxu, hyv⟩ := hxy
    rcases addArc_true.1 hz with hz' | hxz
    · rw [hxu] at hz'
      exact absurd hz' (Bool.eq_false_iff.1 (hout z))
    · exact hyv.trans hxz.2.symm

omit [Fintype V] in
/-- Adding the selected arc keeps the incoming degrees at most one. -/
theorem inOk_addArc {S : V → V → Bool} {u v : V} (h : InOk S) (hin : ∀ y, S y v = false) :
    InOk (addArc S u v) := by
  intro x y z hy hz
  rcases addArc_true.1 hy with hy' | hxy
  · rcases addArc_true.1 hz with hz' | hxz
    · exact h x y z hy' hz'
    · obtain ⟨-, hxv⟩ := hxz
      rw [hxv] at hy'
      exact absurd hy' (Bool.eq_false_iff.1 (hin y))
  · obtain ⟨hyu, hxv⟩ := hxy
    rcases addArc_true.1 hz with hz' | hxz
    · rw [hxv] at hz'
      exact absurd hz' (Bool.eq_false_iff.1 (hin z))
    · exact hyu.trans hxz.1.symm

omit [Fintype V] in
/-- Adding the selected arc keeps the labeling: the new arc ties its ends. -/
theorem labelOk_addArc (E : V → V → Bool) {S : V → V → Bool} (lam : V → ℕ) {u v : V}
    (h : LabelOk E S lam) (hlam : lam u = lam v) :
    LabelOk (addArc E u v) (addArc S u v) lam := by
  intro x y hc
  by_cases hxy : x = u ∧ y = v
  · obtain ⟨hxu, hyv⟩ := hxy
    rw [← hxu, ← hyv]
    refine ⟨fun _ => ?_, fun hs => absurd hs (by simp [addArc])⟩
    rw [hxu, hyv]
    exact hlam
  · rcases addArc_true.1 hc with hExy | ⟨hxu, hyv⟩
    · constructor
      · intro hs
        rcases addArc_true.1 hs with h' | ⟨hxu', hyv'⟩
        · exact (h x y hExy).1 h'
        · exact absurd ⟨hxu', hyv'⟩ hxy
      · intro hs
        apply (h x y hExy).2
        refine Bool.eq_false_iff.2 ?_
        intro hs'
        exact absurd (addArc_true.2 (Or.inl hs')) (by rw [hs]; simp)
    · exact absurd ⟨hxu, hyv⟩ hxy

omit [Fintype V] in
/-- Removing a selected arc keeps the selection realized: the labeling was already strict on
the arc when it belongs to `E`, and the arc does not belong to both. -/
theorem real_removeArc (E : V → V → Bool) {S' : V → V → Bool} (lam : V → ℕ) {u v : V}
    (h : Real (addArc E u v) S' lam) {S : V → V → Bool} (hSuv : S u v = false)
    (hS'eq : ∀ x y, S' x y = true ↔ S x y = true ∨ (x = u ∧ y = v)) (hE : E u v = false) :
    Real E S lam := by
  have hsub : ∀ x y, S x y = true → S' x y = true := fun x y hs => (hS'eq x y).2 (Or.inl hs)
  refine ⟨fun x y hs => ?_, fun x y z hy hz => h.2.1 x y z (hsub x y hy) (hsub x z hz),
    fun x y z hy hz => h.2.2.1 x y z (hsub y x hy) (hsub z x hz), fun x y hc => ?_⟩
  · rcases addArc_true.1 (h.1 x y (hsub x y hs)) with h' | ⟨rfl, rfl⟩
    · exact h'
    · exact absurd hs (Bool.eq_false_iff.1 hSuv)
  refine ⟨fun hs => (h.2.2.2 x y (addArc_true.2 (Or.inl hc))).1 (hsub x y hs), fun hs => ?_⟩
  refine (h.2.2.2 x y (addArc_true.2 (Or.inl hc))).2 ?_
  refine Bool.eq_false_iff.2 ?_
  intro hs'
  rcases (hS'eq x y).1 hs' with h'' | ⟨rfl, rfl⟩
  · rw [h''] at hs
    exact Bool.noConfusion hs
  · rw [hE] at hc
    exact Bool.noConfusion hc

omit [Fintype V] in
/-- A realized selection with the arc selected, after the arc is added. -/
theorem real_addArc (E : V → V → Bool) {S : V → V → Bool} (lam : V → ℕ) {u v : V}
    (h : Real E S lam) (hE : E u v = false) (hout : ∀ y, S u y = false)
    (hin : ∀ y, S y v = false) (hlam : lam u = lam v) :
    Real (addArc E u v) (addArc S u v) lam :=
  ⟨fun x y hs => by
    rcases addArc_true.1 hs with h' | ⟨hxu, hyv⟩
    · exact addArc_true.2 (Or.inl (h.1 x y h'))
    · rw [hxu, hyv]
      simp [addArc, hE],
    outOk_addArc h.2.1 hout, inOk_addArc h.2.2.1 hin, labelOk_addArc E lam h.2.2.2 hlam⟩

/-! ### Introducing an arc keeps the table correct -/

/-- **Introducing an arc keeps the table correct.** The arc goes from `B[pa]` to `B[pb]`, and
it is new: it is not an arc of `E`. -/
theorem arcStep_correct (B : List V) (hb : B.Nodup) (E : V → V → Bool) (u v : V) (pa pb : ℕ)
    (hpa : pa < B.length) (hpb : pb < B.length) (hu : B[pa] = u) (hv : B[pb] = v)
    (hE : E u v = false) {U : List State} (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length)
    {T : Table} (hT : Correct wt E B T) :
    Correct wt (addArc E u v) B (weightedArcStep (wt (u, v)) U pa pb T) := by
  have hmemu : u ∈ B := by rw [← hu]; exact List.getElem_mem hpa
  have hmemv : v ∈ B := by rw [← hv]; exact List.getElem_mem hpb
  have hidxu : B.idxOf u = pa := by rw [← hu]; exact List.get_idxOf hb ⟨pa, hpa⟩
  have hidxv : B.idxOf v = pb := by rw [← hv]; exact List.get_idxOf hb ⟨pb, hpb⟩
  -- the code of a labeling orders the two positions as the labeling does
  have hmono : ∀ (lam : V → ℕ) (g : List ℕ), g = codeL B lam →
      (g.getD pa 0 ≤ g.getD pb 0 ↔ lam u ≤ lam v) ∧ (g.getD pa 0 = g.getD pb 0 ↔ lam u = lam v) := by
    intro lam g hg
    subst hg
    have h := codeL_mono B lam hb hmemu hmemv
    rw [hidxu, hidxv] at h
    exact h
  have hlen : ∀ s ∈ U, s.ib.length = B.length ∧ s.ob.length = B.length := fun s hs =>
    ⟨(allStates_lengths ((hU s).1 hs)).2.1, (allStates_lengths ((hU s).1 hs)).2.2⟩
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨s, w⟩ := e
    obtain ⟨hsU, hv'⟩ := flatMax_mem_vals (s := s) (w := w)
      (f := fun s => arcValsU pa pb T s ++ arcValsS (wt (u, v)) pa pb T s)
      (arcStep_eq (wt (u, v)) U pa pb T ▸ he)
    obtain ⟨v', hv', rfl⟩ := hv'
    rw [List.mem_append] at hv'
    rcases hv' with h1 | h2
    · -- the arc is left unselected
      obtain ⟨e, heT, heq, hlt, rfl⟩ := (mem_arcValsU).1 h1
      obtain ⟨S, lam, hreal, hle, hstate⟩ := hT.real e heT
      have heqs : e.1 = s := (stateEq_iff _ _).1 heq
      have hgS : s.g = codeL B lam := by rw [← heqs]; exact congrArg State.g hstate
      have hSuv : S u v = false := by
        cases hS : S u v with
        | false => rfl
        | true => rw [hreal.1 u v hS] at hE; exact Bool.noConfusion hE
      have hmono' := hmono lam s.g hgS
      have h1' : lam u ≤ lam v := (hmono'.1).1 (le_of_lt hlt)
      have h2' : lam u ≠ lam v := fun heq' => by
        have h3 := (hmono'.2).2 heq'
        rw [h3] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      refine ⟨S, lam, ⟨fun x y hs => addArc_true.2 (Or.inl (hreal.1 x y hs)), hreal.2.1,
        hreal.2.2.1, ?_⟩, hle, heqs.symm.trans hstate⟩
      intro x y hc
      by_cases hxy : x = u ∧ y = v
      · obtain ⟨hxu, hyv⟩ := hxy
        rw [← hxu, ← hyv] at h1' h2'
        refine ⟨fun hs => ?_, fun hs => ?_⟩
        · rw [hxu, hyv, hSuv] at hs
          exact Bool.noConfusion hs
        · omega
      · have hExy : E x y = true := by
          rcases addArc_true.1 hc with h | ⟨hxu, hyv⟩
          · exact h
          · exact absurd ⟨hxu, hyv⟩ hxy
        exact hreal.2.2.2 x y hExy
    · -- the arc is selected
      obtain ⟨e, heT, heq, hib, hob, hcode, rfl⟩ := (mem_arcValsS).1 h2
      obtain ⟨S, lam, hreal, hle, hstate⟩ := hT.real e heT
      have heqs : e.1 = ⟨s.g, clearBit s.ib pb, clearBit s.ob pa⟩ := (stateEq_iff _ _).1 heq
      have heqg : e.1.g = s.g := by rw [heqs]
      have heqib : e.1.ib = clearBit s.ib pb := by rw [heqs]
      have heqob : e.1.ob = clearBit s.ob pa := by rw [heqs]
      have hg : s.g = codeL B lam := by rw [← heqg]; exact congrArg State.g hstate
      have hib' : inBits S B = clearBit s.ib pb := (congrArg State.ib hstate).symm.trans heqib
      have hob' : outBits S B = clearBit s.ob pa := (congrArg State.ob hstate).symm.trans heqob
      have hlenu := hlen s hsU
      have hSno : ∀ y, S u y = false := by
        intro y
        refine outBits_false hmemu ?_ y
        rw [hob', clearBit_getD _ _ _ (by rw [hidxu, hlenu.2]; exact hpa), hidxu]
        simp
      have hSno' : ∀ y, S y v = false := by
        intro y
        refine inBits_false hmemv ?_ y
        rw [hib', clearBit_getD _ _ _ (by rw [hidxv, hlenu.1]; exact hpb), hidxv]
        simp
      have hcode' : s.g.getD pa 0 = s.g.getD pb 0 := by rw [heqg] at hcode; exact hcode
      have hlam : lam u = lam v := ((hmono lam s.g hg).2).1 hcode'
      refine ⟨addArc S u v, lam, real_addArc E lam hreal hE hSno hSno' hlam, ?_, ?_⟩
      · show e.2 + wt (u, v) ≤ selectionWeight wt (addArc S u v)
        rw [weight_addArc wt (hSno v)]
        exact Nat.add_le_add_right hle (wt (u, v))
      · have hst : stateOf (addArc S u v) B lam = s := by
          show ⟨codeL B lam, inBits (addArc S u v) B, outBits (addArc S u v) B⟩ = s
          rw [inBits_addArc S B hb hmemv, outBits_addArc S B hb hmemu, hib', hob', hidxv, hidxu,
            setBit_clearBit_of_bit hib, setBit_clearBit_of_bit hob, ← hg]
        show s = stateOf (addArc S u v) B lam
        rw [hst]
  · intro S' lam hreal'
    by_cases hsuv : S' u v = true
    · obtain ⟨S, hSeq, hSuv, hS'eq⟩ := exists_removeArc S' u v hsuv
      have hsub : ∀ x y, S x y = true → S' x y = true := fun x y h => (hS'eq x y).2 (Or.inl h)
      have hreal : Real E S lam := real_removeArc E lam hreal' hSuv hS'eq hE
      obtain ⟨w, hw, hle⟩ := hT.cover S lam hreal
      have hv' : S' u v = true := hsuv
      have hno : ∀ y, S y v = false := by
        intro y
        cases hy : S y v with
        | false => rfl
        | true =>
          have hy' : S' y v = true := hsub y v hy
          have := hreal'.2.2.1 v y u hy' hv'
          rw [this] at hy
          exact absurd hy (Bool.eq_false_iff.1 hSuv)
      have hno' : ∀ y, S u y = false := by
        intro y
        cases hy : S u y with
        | false => rfl
        | true =>
          have hy' : S' u y = true := hsub u y hy
          have := hreal'.2.1 u v y hv' hy'
          rw [← this] at hy
          exact absurd hy (Bool.eq_false_iff.1 hSuv)
      have hbit : (inBits S B).getD pb false = false := by
        rw [← hidxv, inBits_getD S B hmemv]
        simp [hno]
      have hbit' : (outBits S B).getD pa false = false := by
        rw [← hidxu, outBits_getD S B hmemu]
        simp [hno']
      have hlam : lam u = lam v :=
        (hreal'.2.2.2 u v (addArc_true.2 (Or.inr ⟨rfl, rfl⟩))).1 hsuv
      have hcode : (stateOf S B lam).g.getD pa 0 = (stateOf S B lam).g.getD pb 0 := by
        have h := (codeL_mono B lam hb hmemu hmemv).2.2 hlam
        rw [hidxu, hidxv] at h
        exact h
      have hst : stateOf S B lam =
          ⟨(stateOf S' B lam).g, clearBit (stateOf S' B lam).ib pb, clearBit (stateOf S' B lam).ob pa⟩ := by
        simp only [stateOf, ← hSeq]
        rw [inBits_addArc S B hb hmemv, outBits_addArc S B hb hmemu, hidxv, hidxu, clearBit_setBit,
          clearBit_setBit, clearBit_of_bit_false hbit, clearBit_of_bit_false hbit']
      have hb1 : (stateOf S' B lam).ib.getD pb false = true := by
        rw [← hidxv]
        exact inBits_true hmemv hsuv
      have hb2 : (stateOf S' B lam).ob.getD pa false = true := by
        rw [← hidxu]
        exact outBits_true hmemu hsuv
      obtain ⟨hwT, hval⟩ := mem_flatMax
        (f := fun s => arcValsU pa pb T s ++ arcValsS (wt (u, v)) pa pb T s)
        ((hU _).2 (stateOf_mem_allStates S' B lam hb))
        (List.mem_append.2 (Or.inr (mem_arcValsS.2
          ⟨(stateOf S B lam, w), hw, (stateEq_iff _ _).2 hst, hb1, hb2, hcode, rfl⟩)))
      have hc : selectionWeight wt S' = selectionWeight wt S + wt (u, v) := by rw [← hSeq]; exact weight_addArc wt hSuv
      refine ⟨_, hwT, ?_⟩
      rw [hc]
      have hval' : w + wt (u, v) ≤ maxList (arcValsU pa pb T (stateOf S' B lam) ++ arcValsS (wt (u, v)) pa pb T (stateOf S' B lam)) :=
        hval
      exact (Nat.add_le_add_right hle (wt (u, v))).trans hval'
    · have hreal : Real E S' lam :=
        ⟨fun x y h => by
            rcases addArc_true.1 (hreal'.1 x y h) with h' | ⟨hxu, hyv⟩
            · exact h'
            · rw [hxu, hyv, show S' u v = false from Bool.eq_false_iff.2 hsuv] at h
              exact Bool.noConfusion h,
          hreal'.2.1, hreal'.2.2.1, fun x y hc => hreal'.2.2.2 x y (addArc_true.2 (Or.inl hc))⟩
      obtain ⟨w, hw, hle⟩ := hT.cover S' lam hreal
      have hlt : lam u < lam v :=
        (hreal'.2.2.2 u v (addArc_true.2 (Or.inr ⟨rfl, rfl⟩))).2 (Bool.eq_false_iff.2 hsuv)
      have hltc : (stateOf S' B lam).g.getD pa 0 < (stateOf S' B lam).g.getD pb 0 := by
        have hm := hmono lam (stateOf S' B lam).g rfl
        refine Nat.lt_of_le_of_ne ((hm.1).2 (le_of_lt hlt)) ?_
        intro heq
        have h3 := (hm.2).1 heq
        exact absurd (h3 ▸ hlt) (Nat.lt_irrefl _)
      obtain ⟨hwT, hval⟩ := mem_flatMax
        (f := fun s => arcValsU pa pb T s ++ arcValsS (wt (u, v)) pa pb T s)
        ((hU _).2 (stateOf_mem_allStates S' B lam hb))
        (List.mem_append.2 (Or.inl (mem_arcValsU.2
          ⟨(stateOf S' B lam, w), hw, (stateEq_iff _ _).2 rfl, hltc, rfl⟩)))
      exact ⟨_, hwT, hle.trans hval⟩


/-! ### Joining two tables -/

/-- The union of a list of relations of arcs. -/
def bigOr : List (V → V → Bool) → V → V → Bool
  | [] => noArcs
  | E :: Es => unionR E (bigOr Es)

omit [DecidableEq V] [Fintype V] in
theorem bigOr_true : ∀ (Es : List (V → V → Bool)) (x y : V),
    bigOr Es x y = true ↔ ∃ E ∈ Es, E x y = true
  | [], _, _ => by simp [bigOr, noArcs]
  | E :: Es, x, y => by
    simp only [bigOr, unionR_true, bigOr_true Es x y]
    constructor
    · rintro (h | ⟨E', hE', h⟩)
      · exact ⟨E, List.mem_cons_self, h⟩
      · exact ⟨E', List.mem_cons_of_mem _ hE', h⟩
    · rintro ⟨E', hE', h⟩
      rcases List.mem_cons.1 hE' with rfl | hE'
      · exact Or.inl h
      · exact Or.inr ⟨E', hE', h⟩

theorem apart_bigOr (B : List V) (Es : List (V → V → Bool)) (E' : V → V → Bool)
    (h : ∀ E ∈ Es, Apart B E E') : Apart B (bigOr Es) E' := by
  induction Es with
  | nil => exact apart_noArcs B E'
  | cons E Es ih =>
    exact apart_union_left B E (bigOr Es) E' (h E List.mem_cons_self)
      (ih fun E'' hE'' => h E'' (List.mem_cons_of_mem _ hE''))

/-- Of two predicates, one holds of some element iff their disjunction does. -/
theorem decide_exists_or {X : Type*} [Fintype X] (p q : X → Bool) :
    decide (∃ y, (p y || q y) = true) = (decide (∃ y, p y = true) || decide (∃ y, q y = true)) := by
  by_cases h1 : ∃ y, p y = true
  · have h2 : ∃ y, (p y || q y) = true := by
      obtain ⟨y, hy⟩ := h1
      exact ⟨y, by rw [hy, Bool.true_or]⟩
    rw [decide_eq_true h2, decide_eq_true h1]
    simp
  · by_cases h2 : ∃ y, q y = true
    · have h3 : ∃ y, (p y || q y) = true := by
        obtain ⟨y, hy⟩ := h2
        exact ⟨y, by rw [hy, Bool.or_true]⟩
      rw [decide_eq_true h3, decide_eq_false h1, decide_eq_true h2]
      simp
    · have h3 : ¬ ∃ y, (p y || q y) = true := by
        rintro ⟨y, hy⟩
        rcases Bool.or_eq_true_iff.1 hy with h | h
        · exact h1 ⟨y, h⟩
        · exact h2 ⟨y, h⟩
      rw [decide_eq_false h3, decide_eq_false h1, decide_eq_false h2]
      rfl

/-- **Gluing two realized selections.** The relations of arcs are apart with respect to the bag
and the two states are compatible: the labelings glue along the bag, and the union of the
selections is realized by the glued labeling, whose code on the bag is the common code. -/
theorem exists_glue_real (B : List V) (hb : B.Nodup) (E₁ E₂ : V → V → Bool) (hA : Apart B E₁ E₂)
    {S₁ S₂ : V → V → Bool} {lam₁ lam₂ : V → ℕ} (h₁ : Real E₁ S₁ lam₁) (h₂ : Real E₂ S₂ lam₂)
    (hcompat : compat (stateOf S₁ B lam₁) (stateOf S₂ B lam₂) = true) :
    ∃ lam, Real (unionR E₁ E₂) (unionR S₁ S₂) lam ∧ codeL B lam = codeL B lam₁ := by
  classical
  have hcode : codeL B lam₁ = codeL B lam₂ := compat_eqN hcompat
  set R₁ : Finset V := B.toFinset ∪ endsOf E₁ with hR₁
  set R₂ : Finset V := B.toFinset ∪ endsOf E₂ with hR₂
  have hcap : ∀ x ∈ R₁, x ∈ R₂ → x ∈ B.toFinset := by
    intro x hx hx'
    refine List.mem_toFinset.2 ?_
    by_cases hxB : x ∈ B
    · exact hxB
    · have hx₁ : x ∈ endsOf E₁ :=
        (Finset.mem_union.1 hx).resolve_left fun h' => hxB (List.mem_toFinset.1 h')
      have hx₂ : x ∈ endsOf E₂ :=
        (Finset.mem_union.1 hx').resolve_left fun h' => hxB (List.mem_toFinset.1 h')
      exact absurd (hA.2 x hx₁ hx₂) hxB
  have hcode' : ∀ x ∈ B.toFinset, lvl B.toFinset lam₁ (lam₁ x) = lvl B.toFinset lam₂ (lam₂ x) := by
    intro x hx
    have hxB := List.mem_toFinset.1 hx
    have h1 := codeL_getD_lvl B lam₁ hb (idxOf_lt_length hxB)
    have h2 := codeL_getD_lvl B lam₂ hb (idxOf_lt_length hxB)
    rw [List.getElem_idxOf (idxOf_lt_length hxB)] at h1 h2
    rw [← h1, ← h2, hcode]
  obtain ⟨lam, hB, hmono₁, hmono₂⟩ :=
    exists_glue B.toFinset R₁ R₂ lam₁ lam₂ (Finset.subset_union_left) (Finset.subset_union_left)
      hcap hcode'
  have hends₁ : ∀ x y, E₁ x y = true → x ∈ R₁ ∧ y ∈ R₁ := fun x y h =>
    ⟨Finset.mem_union.2 (Or.inr (arcsOf_true h).1), Finset.mem_union.2 (Or.inr (arcsOf_true h).2)⟩
  have hends₂ : ∀ x y, E₂ x y = true → x ∈ R₂ ∧ y ∈ R₂ := fun x y h =>
    ⟨Finset.mem_union.2 (Or.inr (arcsOf_true h).1), Finset.mem_union.2 (Or.inr (arcsOf_true h).2)⟩
  have hS₁ : ∀ x y, S₁ x y = true → x ∈ R₁ ∧ y ∈ R₁ := fun x y h => hends₁ x y (h₁.1 x y h)
  have hS₂ : ∀ x y, S₂ x y = true → x ∈ R₂ ∧ y ∈ R₂ := fun x y h => hends₂ x y (h₂.1 x y h)
  -- the slots: the bits of the two states are the selected arcs
  have hlen₁ : (stateOf S₁ B lam₁).ib.length = B.length := by rw [stateOf]; exact inBits_length S₁ B
  refine ⟨lam, ⟨fun x y hs => ?_, ?_, ?_, fun x y hc => ?_⟩, ?_⟩
  · rcases unionR_true.1 hs with hs' | hs'
    · exact unionR_true.2 (Or.inl (h₁.1 x y hs'))
    · exact unionR_true.2 (Or.inr (h₂.1 x y hs'))
  · -- outgoing degrees
    intro x y z hy hz
    rcases unionR_true.1 hy with hy₁ | hy₂
    · rcases unionR_true.1 hz with hz₁ | hz₂
      · exact h₁.2.1 x y z hy₁ hz₁
      · by_cases hxB : x ∈ B
        · have hk : B.idxOf x < (stateOf S₁ B lam₁).ib.length := by rw [hlen₁]; exact idxOf_lt_length hxB
          have hb₁ : (stateOf S₁ B lam₁).ob.getD (B.idxOf x) false = true :=
            outBits_true hxB hy₁
          have hb₂ : (stateOf S₂ B lam₂).ob.getD (B.idxOf x) false = true :=
            outBits_true hxB hz₂
          exact absurd ⟨hb₁, hb₂⟩ ((compat_no_double hcompat hk).2)
        · exact absurd (hA.2 x ((mem_endsOf.2 (Or.inl ⟨y, h₁.1 x y hy₁⟩)))
          (mem_endsOf.2 (Or.inl ⟨z, h₂.1 x z hz₂⟩))) hxB
    · rcases unionR_true.1 hz with hz₁ | hz₂
      · by_cases hxB : x ∈ B
        · have hk : B.idxOf x < (stateOf S₁ B lam₁).ib.length := by rw [hlen₁]; exact idxOf_lt_length hxB
          have hb₁ : (stateOf S₁ B lam₁).ob.getD (B.idxOf x) false = true :=
            outBits_true hxB hz₁
          have hb₂ : (stateOf S₂ B lam₂).ob.getD (B.idxOf x) false = true :=
            outBits_true hxB hy₂
          exact absurd ⟨hb₁, hb₂⟩ ((compat_no_double hcompat hk).2)
        · exact absurd (hA.2 x ((mem_endsOf.2 (Or.inl ⟨z, h₁.1 x z hz₁⟩)))
          (mem_endsOf.2 (Or.inl ⟨y, h₂.1 x y hy₂⟩))) hxB
      · exact h₂.2.1 x y z hy₂ hz₂
  · -- incoming degrees
    intro x y z hy hz
    rcases unionR_true.1 hy with hy₁ | hy₂
    · rcases unionR_true.1 hz with hz₁ | hz₂
      · exact h₁.2.2.1 x y z hy₁ hz₁
      · by_cases hxB : x ∈ B
        · have hk : B.idxOf x < (stateOf S₁ B lam₁).ib.length := by
            rw [hlen₁]; exact idxOf_lt_length hxB
          have hb₁ : (stateOf S₁ B lam₁).ib.getD (B.idxOf x) false = true :=
            inBits_true hxB hy₁
          have hb₂ : (stateOf S₂ B lam₂).ib.getD (B.idxOf x) false = true :=
            inBits_true hxB hz₂
          exact absurd ⟨hb₁, hb₂⟩ ((compat_no_double hcompat hk).1)
        · exact absurd (hA.2 x ((mem_endsOf.2 (Or.inr ⟨y, h₁.1 y x hy₁⟩)))
          (mem_endsOf.2 (Or.inr ⟨z, h₂.1 z x hz₂⟩))) hxB
    · rcases unionR_true.1 hz with hz₁ | hz₂
      · by_cases hxB : x ∈ B
        · have hk : B.idxOf x < (stateOf S₁ B lam₁).ib.length := by
            rw [hlen₁]; exact idxOf_lt_length hxB
          have hb₁ : (stateOf S₁ B lam₁).ib.getD (B.idxOf x) false = true :=
            inBits_true hxB hz₁
          have hb₂ : (stateOf S₂ B lam₂).ib.getD (B.idxOf x) false = true :=
            inBits_true hxB hy₂
          exact absurd ⟨hb₁, hb₂⟩ ((compat_no_double hcompat hk).1)
        · exact absurd (hA.2 x ((mem_endsOf.2 (Or.inr ⟨z, h₁.1 z x hz₁⟩)))
          (mem_endsOf.2 (Or.inr ⟨y, h₂.1 y x hy₂⟩))) hxB
      · exact h₂.2.2.1 x y z hy₂ hz₂
  · -- the labeling
    rcases unionR_true.1 hc with hc₁ | hc₂
    · obtain ⟨hx, hy⟩ := hends₁ x y hc₁
      constructor
      · intro hs
        rcases unionR_true.1 hs with hs' | hs'
        · exact ((hmono₁ x hx y hy).2).2 ((h₁.2.2.2 x y hc₁).1 hs')
        · by_cases hs₁ : S₁ x y = true
          · exact ((hmono₁ x hx y hy).2).2 ((h₁.2.2.2 x y hc₁).1 hs₁)
          · exact absurd (h₂.1 x y hs') (Bool.eq_false_iff.1 (hA.1 x y hc₁))
      · intro hs
        have hs₁ : S₁ x y = false := by
          cases hS : S₁ x y with
          | false => rfl
          | true => rw [unionR_true.2 (Or.inl hS)] at hs; exact Bool.noConfusion hs
        have hle := ((hmono₁ x hx y hy).1).2 (le_of_lt ((h₁.2.2.2 x y hc₁).2 hs₁))
        have hne : lam x ≠ lam y := fun heq => by
          have h3 := ((hmono₁ x hx y hy).2).1 heq
          have h4 := (h₁.2.2.2 x y hc₁).2 hs₁
          rw [h3] at h4
          exact absurd h4 (Nat.lt_irrefl _)
        exact Nat.lt_of_le_of_ne hle hne
    · obtain ⟨hx, hy⟩ := hends₂ x y hc₂
      constructor
      · intro hs
        rcases unionR_true.1 hs with hs' | hs'
        · by_cases hs₂ : S₂ x y = true
          · exact ((hmono₂ x hx y hy).2).2 ((h₂.2.2.2 x y hc₂).1 hs₂)
          · exact absurd (h₁.1 x y hs') (Bool.eq_false_iff.1 ((apart_symm hA).1 x y hc₂))
        · exact ((hmono₂ x hx y hy).2).2 ((h₂.2.2.2 x y hc₂).1 hs')
      · intro hs
        have hs₂ : S₂ x y = false := by
          cases hS : S₂ x y with
          | false => rfl
          | true => rw [unionR_true.2 (Or.inr hS)] at hs; exact Bool.noConfusion hs
        have hle := ((hmono₂ x hx y hy).1).2 (le_of_lt ((h₂.2.2.2 x y hc₂).2 hs₂))
        have hne : lam x ≠ lam y := fun heq => by
          have h3 := ((hmono₂ x hx y hy).2).1 heq
          have h4 := (h₂.2.2.2 x y hc₂).2 hs₂
          rw [h3] at h4
          exact absurd h4 (Nat.lt_irrefl _)
        exact Nat.lt_of_le_of_ne hle hne
  · refine ext_getD 0 (by rw [codeL_length, codeL_length]) fun p hp => ?_
    have hpB : p < B.length := by rw [codeL_length] at hp; exact hp
    rw [codeL_getD B lam hpB, codeL_getD B lam₁ hpB]
    refine congrArg _ (List.filter_congr fun y hy => ?_)
    rw [decide_eq_decide]
    exact ((hB y (List.mem_toFinset.2 hy)) B[p]
      (List.mem_toFinset.2 (List.getElem_mem hpB))).1

/-- The state of the union of two selections is the merge of their states when the labelings
have the same code on the bag. -/
theorem merge_stateOf (B : List V) (S₁ S₂ : V → V → Bool) (lam₁ lam₂ : V → ℕ) :
    stateOf (unionR S₁ S₂) B lam₁ = merge (stateOf S₁ B lam₁) (stateOf S₂ B lam₂) := by
  show State.mk (codeL B lam₁) (inBits (unionR S₁ S₂) B) (outBits (unionR S₁ S₂) B) =
    State.mk (codeL B lam₁) (zipOr (inBits S₁ B) (inBits S₂ B)) (zipOr (outBits S₁ B) (outBits S₂ B))
  rw [State.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · show inBits (unionR S₁ S₂) B =
      zipOr (B.map fun x => decide (∃ y, S₁ y x = true)) (B.map fun x => decide (∃ y, S₂ y x = true))
    rw [zipOr_map]
    show (B.map fun x => decide (∃ y, unionR S₁ S₂ y x = true)) = _
    refine List.map_congr_left fun x _ => ?_
    exact decide_exists_or (fun y => S₁ y x) (fun y => S₂ y x)
  · show outBits (unionR S₁ S₂) B =
      zipOr (B.map fun x => decide (∃ y, S₁ x y = true)) (B.map fun x => decide (∃ y, S₂ x y = true))
    rw [zipOr_map]
    show (B.map fun x => decide (∃ y, unionR S₁ S₂ x y = true)) = _
    refine List.map_congr_left fun x _ => ?_
    exact decide_exists_or (fun y => S₁ x y) (fun y => S₂ x y)

omit [DecidableEq V] in
/-- Two selections with the same selected arcs entering and leaving the bag elements have the
same state. -/
theorem stateOf_eq_of_bits {S S' : V → V → Bool} (B : List V) (lam : V → ℕ)
    (hin : ∀ x, (∃ y, S y x = true) ↔ ∃ y, S' y x = true)
    (hout : ∀ x, (∃ y, S x y = true) ↔ ∃ y, S' x y = true) :
    stateOf S B lam = stateOf S' B lam := by
  show State.mk (codeL B lam) (inBits S B) (outBits S B) =
    State.mk (codeL B lam) (inBits S' B) (outBits S' B)
  rw [State.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · show (B.map fun x => decide (∃ y, S y x = true)) = B.map fun x => decide (∃ y, S' y x = true)
    refine List.map_congr_left fun x _ => ?_
    congr 1
    exact propext (hin x)
  · show (B.map fun x => decide (∃ y, S x y = true)) = B.map fun x => decide (∃ y, S' x y = true)
    refine List.map_congr_left fun x _ => ?_
    congr 1
    exact propext (hout x)

/-- The values with which `join` keys the state `s`. -/
def joinVals (T T' : Table) (s : State) : List ℕ :=
  T.flatMap fun e =>
    (T'.filter fun e' => compat e.1 e'.1 && stateEq (merge e.1 e'.1) s).map fun e' => e.2 + e'.2

theorem join_eq (U : List State) (T T' : Table) :
    join U T T' = U.flatMap fun s =>
      bif 0 < (joinVals T T' s).length then [(s, maxList (joinVals T T' s))] else [] :=
  rfl

theorem mem_joinVals {T T' : Table} {s : State} {w : ℕ} :
    w ∈ joinVals T T' s ↔ ∃ e ∈ T, ∃ e' ∈ T', compat e.1 e'.1 = true ∧
      stateEq (merge e.1 e'.1) s = true ∧ w = e.2 + e'.2 := by
  simp only [joinVals, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨e, he, e', he', hc, hm, rfl⟩
    exact ⟨e, he, e', he', hc, hm, rfl⟩
  · rintro ⟨e, he, e', he', hc, hm, rfl⟩
    exact ⟨e, he, e', he', hc, hm, rfl⟩

/-- **The join of two tables is correct for the union of two relations of arcs that are apart
with respect to the bag.** -/
theorem join_correct (B : List V) (hb : B.Nodup) (E₁ E₂ : V → V → Bool) (hA : Apart B E₁ E₂)
    {U : List State} (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length) {T₁ T₂ : Table}
    (h₁ : Correct wt E₁ B T₁) (h₂ : Correct wt E₂ B T₂) :
    Correct wt (unionR E₁ E₂) B (join U T₁ T₂) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨s, w⟩ := e
    obtain ⟨hsU, hv'⟩ := flatMax_mem_vals (s := s) (w := w) (f := joinVals T₁ T₂)
      (join_eq U T₁ T₂ ▸ he)
    obtain ⟨v', hv', rfl⟩ := hv'
    obtain ⟨e₁, he₁, e₂, he₂, hc, hm, rfl⟩ := (mem_joinVals).1 hv'
    obtain ⟨S₁, lam₁, hr₁, hle₁, hst₁⟩ := h₁.real e₁ he₁
    obtain ⟨S₂, lam₂, hr₂, hle₂, hst₂⟩ := h₂.real e₂ he₂
    have hcomp : compat (stateOf S₁ B lam₁) (stateOf S₂ B lam₂) = true := by
      rw [← hst₁, ← hst₂]; exact hc
    obtain ⟨lam, hr, hlam⟩ := exists_glue_real B hb E₁ E₂ hA hr₁ hr₂ hcomp
    refine ⟨unionR S₁ S₂, lam, hr, ?_, ?_⟩
    · rw [weight_union wt (S := unionR S₁ S₂) (S₁ := S₁) (S₂ := S₂)
      (fun x y => unionR_true) (fun x y h => Bool.eq_false_iff.2 fun hs => by
        have h2 := hr₂.1 x y hs
        rw [hA.1 x y (hr₁.1 x y h)] at h2
        exact Bool.noConfusion h2)]
      omega
    · show s = stateOf (unionR S₁ S₂) B lam
      rw [← (stateEq_iff _ _).1 hm, hst₁, hst₂, ← merge_stateOf B S₁ S₂ lam₁ lam₂]
      have hst : stateOf (unionR S₁ S₂) B lam₁ = stateOf (unionR S₁ S₂) B lam := by
        show State.mk (codeL B lam₁) (inBits (unionR S₁ S₂) B) (outBits (unionR S₁ S₂) B) =
          State.mk (codeL B lam) (inBits (unionR S₁ S₂) B) (outBits (unionR S₁ S₂) B)
        rw [State.mk.injEq]
        exact ⟨hlam.symm, rfl, rfl⟩
      rw [hst]
  · intro S lam hr
    -- every realized selection for the union splits along the two relations
    have hS₁ : ∀ x y, (S x y && E₁ x y) = true → S x y = true := by
      intro x y h
      rw [Bool.and_eq_true] at h
      exact h.1
    have hS₂ : ∀ x y, (S x y && E₂ x y) = true → S x y = true := by
      intro x y h
      rw [Bool.and_eq_true] at h
      exact h.1
    have hr₁ : Real E₁ (fun x y => S x y && E₁ x y) lam := by
      refine ⟨fun x y h => by rw [Bool.and_eq_true] at h; exact h.2,
        fun x y z hy hz => hr.2.1 x y z (hS₁ x y hy) (hS₁ x z hz),
        fun x y z hy hz => hr.2.2.1 x y z (hS₁ y x hy) (hS₁ z x hz), fun x y hc => ?_⟩
      constructor
      · intro h
        exact (hr.2.2.2 x y (unionR_true.2 (Or.inl hc))).1 (hS₁ x y h)
      · intro h
        refine (hr.2.2.2 x y (unionR_true.2 (Or.inl hc))).2 ?_
        refine Bool.eq_false_iff.2 ?_
        intro hs
        change (S x y && E₁ x y) = false at h
        rw [hs, hc, Bool.true_and] at h
        exact Bool.noConfusion h
    have hr₂ : Real E₂ (fun x y => S x y && E₂ x y) lam := by
      refine ⟨fun x y h => by rw [Bool.and_eq_true] at h; exact h.2,
        fun x y z hy hz => hr.2.1 x y z (hS₂ x y hy) (hS₂ x z hz),
        fun x y z hy hz => hr.2.2.1 x y z (hS₂ y x hy) (hS₂ z x hz), fun x y hc => ?_⟩
      constructor
      · intro h
        exact (hr.2.2.2 x y (unionR_true.2 (Or.inr hc))).1 (hS₂ x y h)
      · intro h
        refine (hr.2.2.2 x y (unionR_true.2 (Or.inr hc))).2 ?_
        refine Bool.eq_false_iff.2 ?_
        intro hs
        change (S x y && E₂ x y) = false at h
        rw [hs, hc, Bool.true_and] at h
        exact Bool.noConfusion h
    obtain ⟨w₁, hw₁, hle₁⟩ := h₁.cover _ lam hr₁
    obtain ⟨w₂, hw₂, hle₂⟩ := h₂.cover _ lam hr₂
    -- the two states are compatible: no slot is used twice, since the relations are apart
    have hcompat : compat (stateOf (fun x y => S x y && E₁ x y) B lam)
        (stateOf (fun x y => S x y && E₂ x y) B lam) = true := by
      unfold compat
      rw [Bool.and_eq_true]
      refine ⟨(eqN_iff _ _).2 rfl, ?_⟩
      rw [List.all_eq_true]
      intro k hk
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      have hkB : k < B.length := by
        rw [stateOf, inBits_length] at hk
        exact List.mem_range.1 hk
      constructor
      · refine Bool.eq_false_iff.2 ?_
        intro h
        rw [Bool.and_eq_true] at h
        obtain ⟨hb₁, hb₂⟩ := h
        rw [show (stateOf (fun x y => S x y && E₁ x y) B lam).ib =
            inBits (fun x y => S x y && E₁ x y) B from rfl, inBits_getD' hkB, decide_eq_true_eq] at hb₁
        rw [show (stateOf (fun x y => S x y && E₂ x y) B lam).ib =
            inBits (fun x y => S x y && E₂ x y) B from rfl, inBits_getD' hkB, decide_eq_true_eq] at hb₂
        obtain ⟨y, hy⟩ := hb₁
        obtain ⟨z, hz⟩ := hb₂
        rw [Bool.and_eq_true] at hy hz
        have hyz : y = z := hr.2.2.1 B[k] y z hy.1 hz.1
        rw [← hyz] at hz
        exact absurd hz.2 (Bool.eq_false_iff.1 (hA.1 y B[k] hy.2))
      · refine Bool.eq_false_iff.2 ?_
        intro h
        rw [Bool.and_eq_true] at h
        obtain ⟨hb₁, hb₂⟩ := h
        rw [show (stateOf (fun x y => S x y && E₁ x y) B lam).ob =
            outBits (fun x y => S x y && E₁ x y) B from rfl, outBits_getD' hkB, decide_eq_true_eq] at hb₁
        rw [show (stateOf (fun x y => S x y && E₂ x y) B lam).ob =
            outBits (fun x y => S x y && E₂ x y) B from rfl, outBits_getD' hkB, decide_eq_true_eq] at hb₂
        obtain ⟨y, hy⟩ := hb₁
        obtain ⟨z, hz⟩ := hb₂
        rw [Bool.and_eq_true] at hy hz
        have hyz : y = z := hr.2.1 B[k] y z hy.1 hz.1
        rw [← hyz] at hz
        exact absurd hz.2 (Bool.eq_false_iff.1 (hA.1 B[k] y hy.2))
    obtain ⟨hwT, hval⟩ := mem_flatMax (f := joinVals T₁ T₂)
      ((hU _).2 (stateOf_mem_allStates S B lam hb))
      (mem_joinVals.2 ⟨(stateOf (fun x y => S x y && E₁ x y) B lam, w₁), hw₁,
        (stateOf (fun x y => S x y && E₂ x y) B lam, w₂), hw₂, hcompat,
        (stateEq_iff _ _).2 (by
          rw [← merge_stateOf B _ _ lam lam]
          refine stateOf_eq_of_bits B lam ?_ ?_
          · intro x
            constructor
            · rintro ⟨y, hy⟩
              rcases unionR_true.1 hy with hy' | hy'
              · have hy'' : (S y x && E₁ y x) = true := hy'
                rw [Bool.and_eq_true] at hy''
                exact ⟨y, hy''.1⟩
              · have hy'' : (S y x && E₂ y x) = true := hy'
                rw [Bool.and_eq_true] at hy''
                exact ⟨y, hy''.1⟩
            · rintro ⟨y, hy⟩
              rcases unionR_true.1 (hr.1 y x hy) with h | h
              · exact ⟨y, unionR_true.2 (Or.inl (by
                  show (S y x && E₁ y x) = true
                  rw [hy, h]
                  rfl))⟩
              · exact ⟨y, unionR_true.2 (Or.inr (by
                  show (S y x && E₂ y x) = true
                  rw [hy, h]
                  rfl))⟩
          · intro x
            constructor
            · rintro ⟨y, hy⟩
              rcases unionR_true.1 hy with hy' | hy'
              · have hy'' : (S x y && E₁ x y) = true := hy'
                rw [Bool.and_eq_true] at hy''
                exact ⟨y, hy''.1⟩
              · have hy'' : (S x y && E₂ x y) = true := hy'
                rw [Bool.and_eq_true] at hy''
                exact ⟨y, hy''.1⟩
            · rintro ⟨y, hy⟩
              rcases unionR_true.1 (hr.1 x y hy) with h | h
              · exact ⟨y, unionR_true.2 (Or.inl (by
                  show (S x y && E₁ x y) = true
                  rw [hy, h]
                  rfl))⟩
              · exact ⟨y, unionR_true.2 (Or.inr (by
                  show (S x y && E₂ x y) = true
                  rw [hy, h]
                  rfl))⟩), rfl⟩)
    refine ⟨_, hwT, ?_⟩
    have hcard : selectionWeight wt S = selectionWeight wt (fun x y => S x y && E₁ x y) + selectionWeight wt (fun x y => S x y && E₂ x y) := by
      refine weight_union wt (fun x y => ?_) ?_
      · constructor
        · intro hs
          rcases unionR_true.1 (hr.1 x y hs) with h | h
          · exact Or.inl (by
              show (S x y && E₁ x y) = true
              simp [hs, h])
          · exact Or.inr (by
              show (S x y && E₂ x y) = true
              simp [hs, h])
        · rintro (h1 | h2)
          · have h1' : S x y = true := by rw [Bool.and_eq_true] at h1; exact h1.1
            exact h1'
          · have h2' : S x y = true := by rw [Bool.and_eq_true] at h2; exact h2.1
            exact h2'
      · intro x y h1
        rw [Bool.and_eq_true] at h1
        refine Bool.eq_false_iff.2 ?_
        intro h2
        rw [Bool.and_eq_true] at h2
        exact absurd h2.2 (Bool.eq_false_iff.1 (hA.1 x y h1.2))
    have hval' : w₁ + w₂ ≤ maxList (joinVals T₁ T₂ (stateOf S B lam)) := hval
    rw [hcard]
    exact (Nat.add_le_add hle₁ hle₂).trans hval'

end Steps

end HasseJump
