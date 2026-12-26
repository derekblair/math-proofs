import MathProofs.Erdos151.RamseyLowPairs

/-! Count length-two walks inside a set U of low-degree vertices.
Vertices in T have ambient degree at most 5 + q, where the application
charges one for a degree-six triple and zero for a degree-five triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleWalks

variable {A : SimpleGraph Point} {U T : Finset Point} {q : Point → ℕ}

private theorem by_middle (A : SimpleGraph Point) (U T : Finset Point) (f : Point → ℕ) :
    (∑ x ∈ T, ∑ y ∈ neighborsIn A U x, f y) =
      ∑ y ∈ U, (neighborsIn A T y).card * f y := by
  simp only [neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x, A.Adj x y ↔ A.Adj y x from fun x => A.adj_comm x y]
  rw [← sum_filter,sum_const,smul_eq_mul]

private theorem within_common (h : Thin A univ 8) {x y : Point} (ne : x ≠ y)
    {i j : ℕ} (dx : (neighborsIn A univ x).card ≤ 5+i)
    (dy : (neighborsIn A univ y).card ≤ 5+j) :
    (label A U x y).card ≤ i+j := by
  have sub : label A U x y ⊆ label A univ x y := by
    intro z m
    exact mem_label.mpr ⟨mem_univ _,(mem_label.mp m).2⟩
  have := card_le_card sub
  have := LowPairs.common h ne dx dy (by omega)
  omega

/-- An adjacent pair of endpoints contributes no common neighbor.
Keep both unused charges, one for each orientation of the edge. -/
theorem edge_moment (h : Thin A univ 8) (U : Finset Point)
    (deg : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + q x) :
    (∑ y ∈ U, (neighborsIn A T y).card * (neighborsIn A T y).card) +
        2 * (∑ x ∈ T, q x) + 2 * (∑ x ∈ T, (neighborsIn A T x).card * q x) ≤
      links A T U + 2 * (T.card * ∑ x ∈ T, q x) := by
  have each (x) (i : x ∈ T) :
      (∑ z ∈ neighborsIn A U x, (neighborsIn A T z).card) + 2 * q x +
          (neighborsIn A T x).card * q x + (∑ y ∈ neighborsIn A T x, q y) ≤
        (neighborsIn A U x).card + T.card * q x + ∑ y ∈ T, q y := by
    have pair (y) (j : y ∈ T) :
        (label A U x y).card + (if y = x then 2 * q x else 0) +
          (if A.Adj x y then q x else 0) + (if A.Adj x y then q y else 0) ≤
          (if y = x then (neighborsIn A U x).card else 0) + q x + q y := by
      by_cases e : A.Adj x y
      · have zero : label A U x y = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z m
          exact h.tf (mem_univ _) (mem_univ _) (mem_univ z)
            e (mem_label.mp m).2.1 (mem_label.mp m).2.2
        simp only [zero,card_empty,if_pos e,if_neg e.ne.symm]
        omega
      simp only [if_neg e,add_zero]
      by_cases ne : y = x
      · subst y
        have sub : label A U x x ⊆ neighborsIn A U x := filter_subset _ _
        have := card_le_card sub
        simp only [if_pos (show x = x from rfl)]
        omega
      simp only [if_neg ne,add_zero,zero_add]
      exact within_common h ne.symm (deg x i) (deg y j)
    have total := sum_le_sum pair
    simp only [sum_add_distrib,sum_ite_eq',if_pos i] at total
    simp only [← sum_filter,sum_const,smul_eq_mul] at total
    rw [incidence_flip A (neighborsIn A U x) T]
    exact total
  have total := sum_le_sum each
  simp only [sum_add_distrib,by_middle,← mul_sum,sum_const,smul_eq_mul] at total
  unfold links
  omega

/-- The diagonal contributes one walk per incidence. The other walks
cost at most q(x) + q(y) per ordered pair of distinct endpoints. -/
theorem second_moment (h : Thin A univ 8) (U : Finset Point)
    (deg : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + q x) :
    (∑ y ∈ U, (neighborsIn A T y).card * (neighborsIn A T y).card) +
        2 * (∑ x ∈ T, q x) ≤
      links A T U + 2 * (T.card * ∑ x ∈ T, q x) := by
  have := edge_moment h U deg
  omega

/-- For an isolated triple the inequality 3n ≤ n² + 2 has two
units to spare. For a nonisolated one use the adjacent-pair term. -/
theorem triple_links (h : Thin A univ 8) (sub : T ⊆ U)
    (deg : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + q x)
    (one : ∀ x ∈ T, q x ≤ 1) :
    links A T U + 2 * (∑ x ∈ T, q x) ≤ U.card + T.card * (∑ x ∈ T, q x) := by
  have each (y) (_ : y ∈ U) :
      3 * (neighborsIn A T y).card + 2 * (if y ∈ T then q y else 0) ≤
        (neighborsIn A T y).card * (neighborsIn A T y).card + 2 +
          2 * (if y ∈ T then (neighborsIn A T y).card * q y else 0) := by
    have lim : (neighborsIn A T y).card ≤ 8 :=
      (card_le_card (filter_subset_filter _ (subset_univ T))).trans (h.deg (mem_univ y))
    have table : ∀ n ≤ 8, ∀ v ≤ 1, 3*n + 2*v ≤ n*n + 2 + 2*(n*v) := by decide +kernel
    by_cases m : y ∈ T
    · simp only [if_pos m]
      exact table _ lim _ (one y m)
    simpa only [if_neg m,mul_zero] using table _ lim 0 (by decide)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,smul_eq_mul] at total
  have flip : (∑ y ∈ U, (neighborsIn A T y).card) = links A T U := links_flip A U T
  rw [flip] at total
  have := edge_moment h U deg
  omega

/-- Count the walks from T to all of U. At x, the nonneighbors
other than x itself each receive at most 2 + q(x) walks. -/
theorem mixed_moment (h : Thin A univ 8) (sub : T ⊆ U)
    (low : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 7)
    (deg : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + q x) :
    (∑ y ∈ U, (neighborsIn A T y).card * (neighborsIn A U y).card) +
        links A T U + 2 * T.card + (∑ x ∈ T, q x) ≤
      T.card * (2 * U.card) + U.card * (∑ x ∈ T, q x) := by
  have each (x) (i : x ∈ T) :
      rowsum A U x + (neighborsIn A U x).card + 2 + q x ≤
        2 * U.card + U.card * q x := by
    have m := sub i
    have one (y) (j : y ∈ dual A U x) : (label A U x y).card ≤ 2 + q x := by
      obtain ⟨k,ne,_⟩ := mem_dual.mp j
      rw [label_symm]
      exact within_common h ne (i := 2) (low y k) (deg x i)
    have total := sum_le_sum one
    rw [sum_const,smul_eq_mul,mul_add] at total
    have size := dual_size (G := A) m
    have prod := Nat.mul_le_mul_right (q x) (show (dual A U x).card + 1 ≤ U.card by omega)
    rw [add_mul,one_mul] at prod
    have := (h.restrict (subset_univ U)).cross m
    omega
  have total := sum_le_sum each
  unfold rowsum at total
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,by_middle,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,← mul_sum] at total
  unfold links
  omega

end Erdos151.MarkSums.TripleWalks
