import MathProofs.Erdos151.RamseyTripleContacts

/-! Count walks with both endpoints among four triples. Use two
different linear lower bounds for the same sum over middle vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleWalks

variable {A : SimpleGraph Point} {U T : Finset Point} {q w : Point → ℕ}

private theorem middle_cost (n v : ℕ) (cap : n ≤ 4) (one : v ≤ 1) :
    5*n + 4*v ≤ n*n + 6 + 2*(n*v) ∧ 3*n ≤ n*n + 2 := by
  interval_cases n <;> interval_cases v <;> decide

theorem four_moments (h : Thin A univ 8) (sub : T ⊆ U) (four : T.card = 4)
    (deg : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + q x)
    (one : ∀ x ∈ T, q x ≤ 1) :
    let b := ∑ x ∈ T, q x
    2*links A T U ≤ 3*U.card + b ∧ links A T U + mass A T ≤ U.card + 8 + b := by
  have each (x) (_ : x ∈ U) :
      let n := (neighborsIn A T x).card
      let v := if x ∈ T then q x else 0
      let cost := n*n + 2*(if x ∈ T then n*q x else 0)
      (5*n + 4*v ≤ cost + 6) ∧
      (3*n + 2*(if x ∈ T then n else 0) + 4*v ≤ cost + 2 + (if x ∈ T then 4 else 0)) := by
    have cap : (neighborsIn A T x).card ≤ 4 := (card_le_card (filter_subset _ T)).trans four.le
    by_cases i : x ∈ T
    · have := (middle_cost _ _ cap (one x i)).1
      simp only [if_pos i]
      omega
    have := middle_cost _ 0 cap (by decide)
    simp only [if_neg i,mul_zero] at *
    omega
  have a := sum_le_sum fun x i => (each x i).1
  have b := sum_le_sum fun x i => (each x i).2
  have flip : (∑ x ∈ U, (neighborsIn A T x).card) = links A T U := links_flip A U T
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,smul_eq_mul,four,flip] at a b
  have bound := edge_moment h U deg
  rw [four] at bound
  dsimp only [mass]
  omega

theorem four_weight (h : Thin A univ 8) (sub : T ⊆ U) (four : T.card = 4)
    (shape : ∀ x ∈ U, w x = 1 + if x ∈ T then 1 else 0)
    (deg : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + q x)
    (one : ∀ x ∈ T, q x ≤ 1) :
    let W := Heavy.total A w U U
    let b := ∑ x, q x
    2*W ≤ 2*mass A U + 5*U.card + 16 + 3*b ∧
    3*W ≤ 4*mass A U + 4*U.card + 32 + 4*b := by
  obtain ⟨first,second⟩ := four_moments h sub four deg one
  have := sum_le_sum_of_subset (f := q) (subset_univ T)
  have := expand A sub shape
  have := split_weight A sub shape
  dsimp only
  omega

end Erdos151.MarkSums.TripleWalks
