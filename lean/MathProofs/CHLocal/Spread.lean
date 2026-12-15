import MathProofs.CHLocal.Count

/-!
# The exact slack in the local degree-spread inequality
-/

noncomputable section
open Finset

namespace CHLocal.Digraph

variable {V : Type} [Fintype V] (D : Digraph V)

def excess : ℤ := ∑ x, (D.outDegree x - D.delta) * D.inDegree x
def variance : ℤ := ∑ x, (D.inDegree x - D.delta) ^ 2
def correction : ℤ := D.delta * (D.arcs - D.order * D.delta)

def required : ℤ :=
  (3 * D.delta - D.order + 1) * D.arcs + D.singles +
    2 * D.excess + D.variance + D.correction

def slack : ℤ :=
  ∑ x, D.outDegree x * (D.outDegree x - 1 - 3 * D.localMin x)

theorem spread_eq :
    D.spread = D.transitive - ∑ x, D.outDegree x * D.localMin x := by
  simp only [spread, transitive, sum_sub_distrib, sum_const, nsmul_eq_mul, outDegree]

private theorem degree_square (x : V) :
    (D.outDegree x + D.inDegree x) ^ 2 =
      3 * (D.outDegree x * D.localMin x) +
      D.outDegree x * (D.outDegree x - 1 - 3 * D.localMin x) + D.outDegree x +
      2 * ((D.outDegree x - D.delta) * D.inDegree x) + (D.inDegree x - D.delta) ^ 2 +
      4 * D.delta * D.inDegree x - D.delta ^ 2 := by ring

/-- No minimality or degree threshold is used in this equality. -/
theorem spread_identity (h : D.TriangleFree) :
    3 * D.spread = D.required + D.slack := by
  have he := D.goodman h
  simp_rw [D.degree_square] at he
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, D.sum_inDegree,
    sum_const, card_univ, nsmul_eq_mul] at he
  rw [D.spread_eq]
  unfold required correction variance excess slack
  unfold order arcs at he ⊢
  linear_combination he

theorem spread_of_local (h : D.TriangleFree)
    (hl : ∀ x, 3 * D.localMin x ≤ D.outDegree x - 1) : D.required ≤ 3 * D.spread := by
  rw [D.spread_identity h]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun x _ =>
    mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (hl x))

/-- A failure of the numerical bound produces an actual smaller counterexample. -/
theorem descent_test (h : D.Counterexample) (hr : 3 * D.spread < D.required) :
    ∃ x, (D.induce (D.out x)).Counterexample ∧ Fintype.card ↥(D.out x) < Fintype.card V := by
  by_contra hn
  apply hr.not_ge
  apply D.spread_of_local h.2.1
  intro x
  by_contra! hbad
  exact hn ⟨x, D.descend h (by omega), D.smaller x⟩

/-- The full irregular bound. Both degree moments and the single-arc term are retained. -/
theorem minimum_spread (h : D.Smallest) :
    (3 * D.delta - D.order + 1) * D.arcs + D.singles +
      2 * (∑ x, (D.outDegree x - D.delta) * D.inDegree x) +
      (∑ x, (D.inDegree x - D.delta) ^ 2) +
      D.delta * (D.arcs - D.order * D.delta) ≤ 3 * D.spread :=
  D.spread_of_local h.1.2.1 (D.local_bound h)

theorem singles_nonneg : 0 ≤ D.singles :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Int.natCast_nonneg _

theorem excess_nonneg : 0 ≤ D.excess :=
  sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (D.delta_le x)) (Int.natCast_nonneg _)

theorem variance_nonneg : 0 ≤ D.variance :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem arcs_lower : D.order * D.delta ≤ D.arcs := by
  have he : (∑ _x : V, D.delta) = D.order * D.delta := by
    rw [sum_const, card_univ, nsmul_eq_mul, order]
  rw [← he]
  exact sum_le_sum fun x _ => D.delta_le x

theorem delta_pos (h : D.Counterexample) : 0 < D.delta := by
  have hn := D.order_pos h
  have ht := D.threshold h
  omega

theorem correction_nonneg (h : D.Counterexample) : 0 ≤ D.correction :=
  mul_nonneg (D.delta_pos h).le (sub_nonneg.mpr D.arcs_lower)

theorem leading_pos (h : D.Counterexample) :
    0 < (3 * D.delta - D.order + 1) * D.arcs := by
  have ht := D.threshold h
  exact mul_pos (by omega) ((mul_pos (D.order_pos h) (D.delta_pos h)).trans_le D.arcs_lower)

theorem spread_pos (h : D.Smallest) : 0 < D.spread := by
  have hr : D.required ≤ 3 * D.spread := D.minimum_spread h
  unfold required at hr
  linarith only [hr, D.leading_pos h.1, D.singles_nonneg, D.excess_nonneg,
    D.variance_nonneg, D.correction_nonneg h.1]

/-- Two vertices in one outneighborhood have different internal outdegrees. -/
theorem nonuniform (h : D.Smallest) :
    ∃ x, ∃ y ∈ D.out x, ∃ z ∈ D.out x, D.common x y < D.common x z := by
  by_contra hn
  apply (D.spread_pos h).not_ge
  refine sum_nonpos fun x _ => sum_nonpos fun z hz => ?_
  obtain ⟨y, hy, he⟩ := D.localMin_attained (D.out_nonempty h.1 x)
  rw [he]
  exact sub_nonpos.mpr (not_lt.mp fun hg => hn ⟨x, y, hy, z, hz, hg⟩)

/-- The same conclusion stated with degrees of the induced graph itself. -/
theorem nonuniform_internal (h : D.Smallest) :
    ∃ x, ∃ y z : ↥(D.out x),
      (D.induce (D.out x)).outDegree y < (D.induce (D.out x)).outDegree z := by
  obtain ⟨x, y, hy, z, hz, hlt⟩ := D.nonuniform h
  refine ⟨x, ⟨y, hy⟩, ⟨z, hz⟩, ?_⟩
  rw [D.induced_degree, D.induced_degree]
  exact hlt

end CHLocal.Digraph
