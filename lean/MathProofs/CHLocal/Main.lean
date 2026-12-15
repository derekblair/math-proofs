import MathProofs.CHLocal.Spread

/-!
# Local degree spread in a smallest triangle-case counterexample

The main general results are `minimum_spread`, `nonuniform` and `descent_test`.
This file adds the two outregular bounds and the gap of two when 3 divides d.
-/

noncomputable section
open Finset

namespace CHLocal.Digraph

variable {V : Type} [Fintype V] (D : Digraph V)

private theorem regular_identity (h : D.Counterexample) (d : ℤ)
    (hd : ∀ x, D.outDegree x = d) :
    3 * D.spread = D.order * d * (3 * d - D.order + 1) + D.singles +
      (∑ x, (D.inDegree x - d) ^ 2) + D.slack := by
  obtain ⟨x, hx⟩ := D.delta_attained h.1
  have he := hx.trans (hd x)
  rw [D.spread_identity h.2.1]
  simp [required, excess, variance, correction, arcs, he, hd, order]
  ring

/-- With constant outdegree, the indegree variance is still present. -/
theorem regular_spread (h : D.Smallest) (d : ℤ) (hd : ∀ x, D.outDegree x = d) :
    D.order * d * (3 * d - D.order + 1) + D.singles + (∑ x, (D.inDegree x - d) ^ 2) ≤
      3 * D.spread := by
  rw [D.regular_identity h.1 d hd]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ =>
    mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (D.local_bound h x)))

/-- Integer division is the floor because the denominator is positive. -/
theorem regular_floor (h : D.Smallest) (d : ℤ) (hd : ∀ x, D.outDegree x = d) :
    D.order * d * (4 * d - D.order - 3 * ((d - 1) / 3)) + D.singles +
      (∑ x, (D.inDegree x - d) ^ 2) ≤ 3 * D.spread := by
  have hs : D.order * d * (d - 1 - 3 * ((d - 1) / 3)) ≤ D.slack := by
    rw [mul_assoc, ← show (∑ _x : V, d * (d - 1 - 3 * ((d - 1) / 3))) =
        D.order * (d * (d - 1 - 3 * ((d - 1) / 3))) by
      rw [sum_const, card_univ, nsmul_eq_mul, order]]
    refine sum_le_sum fun x _ => ?_
    have hm := D.local_bound h x
    rw [hd x] at hm ⊢
    have hd0 : 0 ≤ d := (hd x) ▸ (show 0 ≤ D.outDegree x from Int.natCast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by omega) hd0
  rw [D.regular_identity h.1 d hd]
  linarith only [hs]

/-- In each nonempty neighborhood a minimizer contributes zero.
If the range is at most one, the local contribution is strictly below its size. -/
theorem narrow_spread (h : D.Counterexample)
    (hn : ∀ x, ∀ y ∈ D.out x, ∀ z ∈ D.out x, D.common x z ≤ D.common x y + 1) :
    D.spread < D.arcs := by
  have hu : (univ : Finset V).Nonempty := h.1.elim fun x => ⟨x, mem_univ x⟩
  refine sum_lt_sum_of_nonempty hu fun x _ => ?_
  obtain ⟨y, hy, he⟩ := D.localMin_attained (D.out_nonempty h x)
  have hd : D.outDegree x = ∑ _z ∈ D.out x, (1 : ℤ) := by simp [outDegree]
  rw [hd]
  refine sum_lt_sum (fun z hz => ?_) ⟨y, hy, ?_⟩
  · have := hn x y hy z hz
    omega
  · omega

/-- At degree divisible by three, some internal outdegrees differ by at least two. -/
theorem regular_gap_two (h : D.Smallest) (d : ℤ) (hd : ∀ x, D.outDegree x = d)
    (hdiv : 3 ∣ d) :
    ∃ x, ∃ y ∈ D.out x, ∃ z ∈ D.out x, D.common x y + 2 ≤ D.common x z := by
  by_contra hn
  have hnarrow : D.spread < D.arcs := by
    apply D.narrow_spread h.1
    intro x y hy z hz
    have hlt : ¬ D.common x y + 2 ≤ D.common x z := fun hg => hn ⟨x, y, hy, z, hz, hg⟩
    omega
  have ha : D.arcs = D.order * d := by simp [arcs, hd, order]
  obtain ⟨x⟩ := h.1.1
  have ht := h.1.2.2 x
  rw [hd x] at ht
  have hc : 3 ≤ 4 * d - D.order - 3 * ((d - 1) / 3) := by omega
  have hd0 : 0 ≤ d := (hd x) ▸ (show 0 ≤ D.outDegree x from Int.natCast_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg (D.order_pos h.1).le hd0)
  have hv : 0 ≤ ∑ v, (D.inDegree v - d) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [ha] at hnarrow
  linarith only [hnarrow, hm, hv, D.singles_nonneg, D.regular_floor h d hd]

end CHLocal.Digraph
