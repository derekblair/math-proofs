import Mathlib

set_option linter.unusedSectionVars false

namespace ModularRankPolynomial
open Polynomial
open scoped BigOperators

/-- The rank generating polynomial of a finite family of distinct objects. -/
noncomputable def rankPoly {A : Type*} (family : Finset A) (rank : A → ℕ) : ℕ[X] :=
  ∑ a ∈ family, monomial (rank a) 1

theorem rankPoly_coeff {A : Type*} (family : Finset A) (rank : A → ℕ) (p : ℕ) :
    (rankPoly family rank).coeff p = (family.filter (fun a => rank a = p)).card := by
  rw [rankPoly, finsetSum_coeff, Finset.card_filter]
  simp only [coeff_monomial]

theorem rankPoly_degree_bound {A : Type*} (family : Finset A) (rank : A → ℕ)
    (b : ℕ) (bound : ∀ a ∈ family, rank a ≤ b) :
    (rankPoly family rank).natDegree ≤ b := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro p hp
  rw [rankPoly_coeff]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp ha
  exact (not_le_of_gt hp) (he ▸ bound a hm)

theorem rankPoly_eval {A : Type*} (family : Finset A) (rank : A → ℕ) (x : ℕ) :
    (rankPoly family rank).eval x = ∑ a ∈ family, x^(rank a) := by
  simp [rankPoly, eval_finsetSum]

/-- The weighting identity over the rational evaluation field. -/
theorem rankPoly_eval_rat {A : Type*} (family : Finset A) (rank : A → ℕ) (x : ℚ) :
    (rankPoly family rank).eval₂ (Nat.castRingHom ℚ) x =
      ∑ a ∈ family, x^(rank a) := by
  simp [rankPoly, eval₂_finsetSum]

/-- In actual words containing the marked label, the zero-based occurrence
rank is bounded by length minus one. -/
noncomputable def wordPoly {V : Type*} [DecidableEq V]
    (family : Finset (List V)) (marked : V) : ℕ[X] :=
  rankPoly family (fun w => w.idxOf marked)

theorem wordPoly_coeff {V : Type*} [DecidableEq V] (family : Finset (List V))
    (marked : V) (p : ℕ) :
    (wordPoly family marked).coeff p = (family.filter (fun w => w.idxOf marked = p)).card :=
  rankPoly_coeff family _ p

theorem wordPoly_degree_bound {V : Type*} [DecidableEq V] (family : Finset (List V))
    (marked : V) (n : ℕ)
    (lengths : ∀ w ∈ family, w.length = n) (present : ∀ w ∈ family, marked ∈ w) :
    (wordPoly family marked).natDegree ≤ n - 1 := by
  apply rankPoly_degree_bound
  intro w hw
  have h := List.idxOf_lt_length_iff.mpr (present w hw)
  rw [lengths w hw] at h
  omega

/-- The marked type's actual occurrence positions in the quotient word. -/
def occurrences {T : Type*} [DecidableEq T] {n : ℕ} (word : Fin n → T) (marked : T) :
    Finset (Fin n) := Finset.univ.filter (fun p => word p = marked)

/-- Pick the r-th occurrence, in the quotient's actual position order. -/
def occurrencePosition {T : Type*} [DecidableEq T] {n m : ℕ}
    (word : Fin n → T) (marked : T) (multiplicity : (occurrences word marked).card = m) :
    Fin m ↪o Fin n := (occurrences word marked).orderEmbOfFin multiplicity

theorem occurrencePosition_type {T : Type*} [DecidableEq T] {n m : ℕ}
    (word : Fin n → T) (marked : T) (multiplicity : (occurrences word marked).card = m)
    (r : Fin m) : word (occurrencePosition word marked multiplicity r) = marked :=
  (Finset.mem_filter.mp ((occurrences word marked).orderEmbOfFin_mem multiplicity r)).2

theorem occurrencePosition_sorted_index {T : Type*} [DecidableEq T] {n m : ℕ}
    (word : Fin n → T) (marked : T) (multiplicity : (occurrences word marked).card = m)
    (r : Fin m) :
    ((occurrences word marked).sort (· ≤ ·)).idxOf
      (occurrencePosition word marked multiplicity r) = r.val := by
  let iso := (occurrences word marked).orderIsoOfFin multiplicity
  have h := Finset.orderIsoOfFin_symm_apply (occurrences word marked) multiplicity (iso r)
  simpa only [iso, OrderIso.symm_apply_apply, Finset.coe_orderIsoOfFin_apply, occurrencePosition] using h.symm

section Regroup
variable {Q L : Type*} [DecidableEq Q] [DecidableEq L] {n m : ℕ}

/-- Global zero-based insertion rank is the position of the local marked
vertex's occurrence in the independently selected quotient word. -/
noncomputable def composedRankPoly (outer : Finset Q) (inner : Finset L)
    (localRank : L → Fin m) (pick : Q → Fin m → Fin n) : ℕ[X] :=
  rankPoly (outer ×ˢ inner) (fun x => (pick x.1 (localRank x.2)).val)

theorem composedRankPoly_bound (outer : Finset Q) (inner : Finset L)
    (localRank : L → Fin m) (pick : Q → Fin m → Fin n) :
    (composedRankPoly outer inner localRank pick).natDegree ≤ n-1 := by
  apply rankPoly_degree_bound
  intro x _
  have h := (pick x.1 (localRank x.2)).isLt
  omega

/-- Group labelled-product outcomes by the child's internal rank. The
result is the dot product of child-rank counts and quotient slot counts. -/
theorem composedRankPoly_coeff (outer : Finset Q) (inner : Finset L)
    (localRank : L → Fin m) (pick : Q → Fin m → Fin n) (p : ℕ) :
    (composedRankPoly outer inner localRank pick).coeff p =
      ∑ r : Fin m, (inner.filter (fun l => localRank l = r)).card *
        (outer.filter (fun q => (pick q r).val = p)).card := by
  rw [composedRankPoly, rankPoly_coeff]
  let good := (outer ×ˢ inner).filter (fun x => (pick x.1 (localRank x.2)).val = p)
  change good.card = _
  have h := Finset.sum_card_fiberwise_eq_card_filter good
    (Finset.univ : Finset (Fin m)) (fun x : Q × L => localRank x.2)
  simp only [Finset.mem_univ, Finset.filter_true] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro r _
  have he : good.filter (fun x => localRank x.2 = r) =
      (outer.filter (fun q => (pick q r).val = p)) ×ˢ
        (inner.filter (fun l => localRank l = r)) := by
    ext x
    simp only [good, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ho, hi⟩, hp⟩, hr⟩
      exact ⟨⟨ho, hr ▸ hp⟩, ⟨hi, hr⟩⟩
    · rintro ⟨⟨ho, hp⟩, ⟨hi, hr⟩⟩
      exact ⟨⟨⟨ho, hi⟩, hr.symm ▸ hp⟩, hr⟩
  rw [he, Finset.card_product, Nat.mul_comm]


/-- The regrouped result for actual quotient type words and the order
embedding of their marked-type occurrence positions. -/
theorem quotientWordRankCoeff {T : Type*} [DecidableEq T]
    (outer : Finset Q) (inner : Finset L)
    (word : Q → Fin n → T) (markedType : T)
    (mult : ∀ q, (occurrences (word q) markedType).card = m)
    (localRank : L → Fin m) (p : ℕ) :
    (composedRankPoly outer inner localRank
        (fun q r => occurrencePosition (word q) markedType (mult q) r)).coeff p =
      ∑ r : Fin m, (inner.filter (fun l => localRank l = r)).card *
        (outer.filter
          (fun q => (occurrencePosition (word q) markedType (mult q) r).val = p)).card :=
  composedRankPoly_coeff outer inner localRank _ p

end Regroup


/-- Distinct rational weighted evaluations determine every rank count when
the number of samples exceeds the common rank bound. This is uniqueness,
not an executable interpolation or bit-complexity result. -/
theorem rankCounts_identified_by_samples {A B J : Type*} [Fintype J]
    (a : Finset A) (b : Finset B) (ra : A → ℕ) (rb : B → ℕ) (bound : ℕ)
    (ha : ∀ x ∈ a, ra x ≤ bound) (hb : ∀ y ∈ b, rb y ≤ bound)
    (x : J → ℚ) (distinct : Function.Injective x)
    (enough : bound < Fintype.card J)
    (weighted : ∀ j, (∑ y ∈ a, (x j)^(ra y)) = ∑ y ∈ b, (x j)^(rb y))
    (p : ℕ) :
    (a.filter (fun y => ra y = p)).card = (b.filter (fun y => rb y = p)).card := by
  let f := Nat.castRingHom ℚ
  have heval (j : J) :
      ((rankPoly a ra).map f).eval (x j) = ((rankPoly b rb).map f).eval (x j) := by
    rw [eval_map, eval_map, rankPoly_eval_rat, rankPoly_eval_rat]
    exact weighted j
  have hmax : max ((rankPoly a ra).map f).natDegree ((rankPoly b rb).map f).natDegree
      < Fintype.card J :=
    lt_of_le_of_lt (max_le
      (natDegree_map_le.trans (rankPoly_degree_bound a ra bound ha))
      (natDegree_map_le.trans (rankPoly_degree_bound b rb bound hb))) enough
  have he := eq_of_natDegree_lt_card_of_eval_eq _ _ distinct heval hmax
  have hc := congrArg (fun poly : ℚ[X] => poly.coeff p) he
  rw [coeff_map, coeff_map, rankPoly_coeff, rankPoly_coeff] at hc
  exact (Nat.cast_injective (R := ℚ)) hc

#print axioms rankCounts_identified_by_samples
#print axioms rankPoly_eval_rat
#print axioms quotientWordRankCoeff
#print axioms rankPoly_coeff
#print axioms wordPoly_degree_bound
#print axioms rankPoly_eval
#print axioms occurrencePosition_sorted_index
#print axioms composedRankPoly_coeff
end ModularRankPolynomial
