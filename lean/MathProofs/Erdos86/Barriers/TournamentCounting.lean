import MathProofs.Erdos86.Barriers.Seeds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting with tournament outdegrees

Let `a` be a tournament matrix over `F₂` (`IsTournament a`) on `Fin n`. Write `O_i = outNbrs a i`
for the out-neighbourhood `{j : a_{ij} = 1}` of `i` and `d_i = |O_i|` for its outdegree. This module
proves three facts about outdegrees that the proof of PROOF.md Theorem 1 uses. They replace that
proof's sorted-outdegree estimates.

* `card_filter_outNbrs_eq_empty_le_one`: at most one vertex has outdegree `0`.
* `sum_pow_mul_pow_le` (a Kraft-type inequality): for every `t`,
  `Σ_i t^{d_i} (t + 1)^{n - 1 - d_i} ≤ (t + 1)^n`, that is, `Σ_i (t/(t+1))^{d_i} ≤ t + 1`.
  Colour the vertices with `t + 1` colours. The colourings in which `i` has colour `0` and every
  out-neighbour of `i` has a nonzero colour are disjoint for distinct `i`, because of two such
  vertices one beats the other.
* `sq_sum_le` (a quadratic mass bound): if `A_i ≤ M` for every `i`, then
  `(Σ_i A_i)^2 ≤ M Σ_i (2 d_i + 1) A_i`. Expand the square. Bound `A_i A_j` by `M A_i` when `i`
  beats `j` or `i = j`, and by `M A_j` when `j` beats `i`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

/-- The out-neighbourhood `O_i = {j : a_{ij} = 1}` of `i` for the tournament matrix `a`. -/
def outNbrs {n : ℕ} (a : Fin n → Fin n → ZMod 2) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => a i j = 1

namespace TournamentCounting

variable {n : ℕ} {a : Fin n → Fin n → ZMod 2}

theorem mem_outNbrs {i j : Fin n} : j ∈ outNbrs a i ↔ a i j = 1 := by
  simp [outNbrs]

/-- A vertex does not beat itself. -/
theorem ne_of_eq_one (ha : IsTournament a) {i j : Fin n} (h : a i j = 1) : i ≠ j := by
  rintro rfl
  rw [ha.1 i] at h
  exact absurd h (by decide)

/-- If `i` beats `j` then `j` does not beat `i`. -/
theorem eq_zero_of_eq_one (ha : IsTournament a) {i j : Fin n} (h : a i j = 1) : a j i = 0 := by
  have h2 := ha.2 i j (ne_of_eq_one ha h)
  rw [h] at h2
  calc a j i = 1 + a j i - 1 := (add_sub_cancel_left 1 (a j i)).symm
    _ = 0 := by rw [h2, sub_self]

/-- Of two distinct vertices, one beats the other. -/
theorem eq_one_or_eq_one (ha : IsTournament a) {i j : Fin n} (hij : i ≠ j) :
    a i j = 1 ∨ a j i = 1 := by
  have h := ha.2 i j hij
  have hcases : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  rcases hcases (a i j) with h1 | h1
  · right
    rw [h1, zero_add] at h
    exact h
  · exact Or.inl h1

theorem not_mem_outNbrs_self (ha : IsTournament a) (i : Fin n) : i ∉ outNbrs a i := by
  rw [mem_outNbrs, ha.1 i]
  decide

theorem outNbrs_subset_erase (ha : IsTournament a) (i : Fin n) : outNbrs a i ⊆ univ.erase i :=
  fun j hj => mem_erase.2 ⟨fun h => not_mem_outNbrs_self ha i (h ▸ hj), mem_univ j⟩

/-- `d_i ≤ n - 1`. -/
theorem card_outNbrs_le (ha : IsTournament a) (i : Fin n) : (outNbrs a i).card ≤ n - 1 := by
  have h := card_le_card (outNbrs_subset_erase ha i)
  rwa [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h

/-- At most one vertex of a tournament has outdegree `0`. -/
theorem card_filter_outNbrs_eq_empty_le_one (ha : IsTournament a) :
    (univ.filter fun i => outNbrs a i = ∅).card ≤ 1 := by
  refine card_le_one.2 fun i hi i' hi' => ?_
  by_contra hne
  rw [mem_filter] at hi hi'
  rcases eq_one_or_eq_one ha hne with h | h
  · have h' : i' ∈ outNbrs a i := mem_outNbrs.2 h
    rw [hi.2] at h'
    exact notMem_empty _ h'
  · have h' : i ∈ outNbrs a i' := mem_outNbrs.2 h
    rw [hi'.2] at h'
    exact notMem_empty _ h'

/-- The colourings in which `i` has colour `0` and every out-neighbour of `i` a nonzero colour. -/
def sinkColourings (a : Fin n → Fin n → ZMod 2) (t : ℕ) (i : Fin n) :
    Finset (Fin n → Fin (t + 1)) :=
  Fintype.piFinset fun j => if j = i then {0} else if a i j = 1 then univ.erase 0 else univ

theorem card_sinkColourings (ha : IsTournament a) (t : ℕ) (i : Fin n) :
    (sinkColourings a t i).card =
      t ^ (outNbrs a i).card * (t + 1) ^ (n - 1 - (outNbrs a i).card) := by
  rw [sinkColourings, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl,
    card_singleton, one_mul]
  have hsub : ∀ j ∈ univ.erase i,
      (if j = i then ({0} : Finset (Fin (t + 1)))
        else if a i j = 1 then univ.erase 0 else univ).card = if a i j = 1 then t else t + 1 := by
    intro j hj
    rw [ite_eq_right (ne_of_mem_erase hj)]
    split_ifs
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    · rw [card_univ, Fintype.card_fin]
  have hO : (univ.erase i).filter (fun j => a i j = 1) = outNbrs a i := by
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_outNbrs]
    exact ⟨fun h => h.2, fun h => ⟨(ne_of_eq_one ha h).symm, h⟩⟩
  have hsplit := card_filter_add_card_filter_not (s := univ.erase i) (fun j => a i j = 1)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hO] at hsplit
  rw [prod_congr rfl hsub, prod_ite, prod_const, prod_const, hO]
  congr 2
  omega

/-- Sink colourings of distinct vertices are distinct: of two vertices one beats the other. -/
theorem disjoint_sinkColourings (ha : IsTournament a) (t : ℕ) {i i' : Fin n} (hii' : i ≠ i') :
    Disjoint (sinkColourings a t i) (sinkColourings a t i') := by
  refine disjoint_left.2 fun c hc hc' => ?_
  rw [sinkColourings, Fintype.mem_piFinset] at hc hc'
  have hci := hc i
  have hci' := hc' i'
  rw [ite_eq_left rfl, mem_singleton] at hci hci'
  rcases eq_one_or_eq_one ha hii' with h | h
  · have h1 := hc i'
    rw [ite_eq_right hii'.symm, ite_eq_left h, mem_erase] at h1
    exact h1.1 hci'
  · have h1 := hc' i
    rw [ite_eq_right hii', ite_eq_left h, mem_erase] at h1
    exact h1.1 hci

/-- **A Kraft-type inequality for tournaments.** For every `t`,
`Σ_i t^{d_i} (t + 1)^{n - 1 - d_i} ≤ (t + 1)^n`. -/
theorem sum_pow_mul_pow_le (ha : IsTournament a) (t : ℕ) :
    ∑ i, t ^ (outNbrs a i).card * (t + 1) ^ (n - 1 - (outNbrs a i).card) ≤ (t + 1) ^ n := by
  have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (sinkColourings a t) :=
    fun i _ i' _ hii' => disjoint_sinkColourings ha t hii'
  calc ∑ i, t ^ (outNbrs a i).card * (t + 1) ^ (n - 1 - (outNbrs a i).card)
      = ∑ i, (sinkColourings a t i).card := by
        simp only [card_sinkColourings ha]
    _ = (univ.biUnion (sinkColourings a t)).card := (card_biUnion hdisj).symm
    _ ≤ (univ : Finset (Fin n → Fin (t + 1))).card := card_le_univ _
    _ = (t + 1) ^ n := by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Quadratic mass bound.** If `A_i ≤ M` for every `i`, then
`(Σ_i A_i)^2 ≤ M Σ_i (2 d_i + 1) A_i`. -/
theorem sq_sum_le (ha : IsTournament a) (A : Fin n → ℕ) {M : ℕ} (hA : ∀ i, A i ≤ M) :
    (∑ i, A i) ^ 2 ≤ M * ∑ i, (2 * (outNbrs a i).card + 1) * A i := by
  have hpair : ∀ i j, A i * A j ≤ M * ((if i = j then A i else 0) +
      (if a i j = 1 then A i else 0) + (if a j i = 1 then A j else 0)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 : ¬ a i i = 1 := by rw [ha.1 i]; decide
      rw [ite_eq_left rfl, ite_eq_right h1, add_zero, add_zero]
      exact Nat.mul_le_mul_right _ (hA i)
    · rw [ite_eq_right hij, zero_add]
      rcases eq_one_or_eq_one ha hij with h | h
      · rw [ite_eq_left h]
        calc A i * A j ≤ A i * M := Nat.mul_le_mul_left _ (hA j)
          _ = M * A i := mul_comm _ _
          _ ≤ M * (A i + if a j i = 1 then A j else 0) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      · rw [ite_eq_left h]
        calc A i * A j ≤ M * A j := Nat.mul_le_mul_right _ (hA i)
          _ ≤ M * ((if a i j = 1 then A i else 0) + A j) :=
              Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hdeg : ∀ i, ∑ j, (if a i j = 1 then A i else 0) = (outNbrs a i).card * A i := by
    intro i
    rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul]
    rfl
  have hdiag : ∀ i, ∑ j, (if i = j then A i else 0) = A i := by
    intro i
    rw [sum_ite_eq univ i (fun _ => A i), ite_eq_left (mem_univ i)]
  calc (∑ i, A i) ^ 2 = ∑ i, ∑ j, A i * A j := by rw [sq, sum_mul_sum]
    _ ≤ ∑ i, ∑ j, M * ((if i = j then A i else 0) + (if a i j = 1 then A i else 0) +
          (if a j i = 1 then A j else 0)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ = M * ∑ i, (2 * (outNbrs a i).card + 1) * A i := by
        simp only [← mul_sum]
        congr 1
        simp only [sum_add_distrib]
        rw [sum_comm (s := univ) (t := univ) (f := fun i j => if a j i = 1 then A j else 0)]
        simp only [hdiag, hdeg, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring

end TournamentCounting

end MathProofs.Erdos86.Barriers
