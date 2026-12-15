import MathProofs.CHLocal.Triples
import Mathlib.Tactic.LinearCombination

/-!
# The three-vertex identity

For a fixed arc, sum adjacency to each endpoint over every third
vertex, including the two endpoints. These two incidences cover each
vertex once, except for a deficit at isolated vertices and a surplus
at common neighbors. The surplus has three possible transitive orders.
-/

noncomputable section
open Finset
open scoped Classical

namespace CHLocal.Digraph

variable {V : Type} [Fintype V] (D : Digraph V)

private def edge (x y : V) : ℤ := if D.arc x y then 1 else 0
private def adj (x y : V) : ℤ := D.edge x y + D.edge y x
private def triple (x y z : V) : ℤ := D.edge x y * (D.edge x z * D.edge y z)

private theorem row (x : V) : ∑ y, D.edge x y = D.outDegree x := by
  simp [edge, outDegree, out]

private theorem column (y : V) : ∑ x, D.edge x y = D.inDegree y := by
  simp [edge, inDegree, incoming]

theorem sum_inDegree : ∑ y, D.inDegree y = D.arcs := by
  simp_rw [← D.column]
  rw [sum_comm]
  simp_rw [D.row]
  rfl

private theorem sum_out (x : V) (f : V → ℤ) :
    ∑ y, D.edge x y * f y = ∑ y ∈ D.out x, f y := by
  simp [edge, out, sum_filter, ite_mul]

private theorem common_sum (x y : V) :
    ∑ z, D.edge x z * D.edge y z = D.common x y := by
  rw [D.sum_out x (D.edge y)]
  have he : (D.out x).filter (D.arc y) = D.out x ∩ D.out y := by ext; simp
  simp [edge, common, he]

private theorem triple_sum : ∑ x, ∑ y, ∑ z, D.triple x y z = D.transitive := by
  unfold triple transitive
  simp_rw [← mul_sum, D.common_sum]
  exact sum_congr rfl fun x _ => D.sum_out x (D.common x)

private theorem triple_swap : ∑ x, ∑ y, ∑ z, D.triple x z y = D.transitive := by
  rw [← D.triple_sum]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem triple_rotate : ∑ x, ∑ y, ∑ z, D.triple z x y = D.transitive := by
  have hs (x : V) : ∑ y, ∑ z, D.triple z x y = ∑ z, ∑ y, D.triple z x y := sum_comm
  simp_rw [hs]
  rw [sum_comm, D.triple_sum]

omit [Fintype V] in
private theorem complement (x z : V) :
    1 - D.adj x z = if D.unrelated x z then 1 else 0 := by
  by_cases h : D.arc x z
  · simp [unrelated, adj, edge, h, D.asymm h]
  · by_cases h' : D.arc z x <;> simp [unrelated, adj, edge, h, h']

private theorem isolated_sum (x y : V) :
    ∑ z, (1 - D.adj x z) * (1 - D.adj y z) =
      ((univ.filter fun z => D.unrelated x z ∧ D.unrelated y z).card : ℤ) := by
  rw [natCast_card_filter]
  refine sum_congr rfl fun z _ => ?_
  rw [D.complement, D.complement]
  by_cases hx : D.unrelated x z <;> by_cases hy : D.unrelated y z <;> simp [hx, hy]

private theorem singles_sum :
    ∑ x, ∑ y, ∑ z, D.edge x y * ((1 - D.adj x z) * (1 - D.adj y z)) = D.singles := by
  unfold singles
  simp_rw [← mul_sum, D.isolated_sum]
  refine sum_congr rfl fun x _ => ?_
  exact D.sum_out x (fun y => ((univ.filter fun z =>
    D.unrelated x z ∧ D.unrelated y z).card : ℤ))

private theorem left_sum :
    ∑ x, ∑ y, ∑ z, D.edge x y * D.adj x z =
      ∑ x, D.outDegree x * (D.outDegree x + D.inDegree x) := by
  simp_rw [← mul_sum, adj, sum_add_distrib, D.row, D.column, ← sum_mul, D.row]

private theorem right_sum :
    ∑ x, ∑ y, ∑ z, D.edge x y * D.adj y z =
      ∑ y, D.inDegree y * (D.outDegree y + D.inDegree y) := by
  rw [sum_comm]
  simp_rw [← mul_sum, adj, sum_add_distrib, D.row, D.column, ← sum_mul, D.column]

private theorem order_sum :
    ∑ x, ∑ y, ∑ _z : V, D.edge x y = D.order * D.arcs := by
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, D.row, order, arcs]

omit [Fintype V] in
private theorem balance (h : D.TriangleFree) (x y z : V) :
    D.edge x y * D.adj x z + D.edge x y * D.adj y z - D.edge x y +
        D.edge x y * ((1 - D.adj x z) * (1 - D.adj y z)) =
      D.triple x y z + D.triple x z y + D.triple z x y := by
  have hc : D.edge x y * D.edge y z * D.edge z x = 0 := by
    by_cases hxy : D.arc x y
    · by_cases hyz : D.arc y z
      · simp [edge, h hxy hyz]
      · simp [edge, hyz]
    · simp [edge, hxy]
  unfold adj triple
  linear_combination hc

private theorem sum_three {f g : V → V → V → ℤ} (h : ∀ x y z, f x y z = g x y z) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ x, ∑ y, ∑ z, g x y z :=
  sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => h x y z

/-- Goodman counting with the single-arc correction and transitive orientations. -/
theorem goodman (h : D.TriangleFree) :
    3 * D.transitive =
      (∑ x, (D.outDegree x + D.inDegree x) ^ 2) - D.order * D.arcs + D.singles := by
  have he := sum_three (D.balance h)
  simp only [sum_add_distrib, sum_sub_distrib] at he
  rw [D.left_sum, D.right_sum, D.order_sum, D.singles_sum, D.triple_sum,
    D.triple_swap, D.triple_rotate, ← sum_add_distrib] at he
  have hs (x : V) : D.outDegree x * (D.outDegree x + D.inDegree x) +
      D.inDegree x * (D.outDegree x + D.inDegree x) = (D.outDegree x + D.inDegree x) ^ 2 := by
    ring
  simp_rw [hs] at he
  linarith

end CHLocal.Digraph
