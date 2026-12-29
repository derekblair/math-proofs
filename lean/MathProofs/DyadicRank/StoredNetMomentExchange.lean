import MathProofs.DyadicRank.StoredNetMomentSplit

/-! Contracting the two tables gives the original pair sum, including
the cases of an empty shore, an empty half or zero roles. -/
noncomputable section
namespace DyadicRank.StoredNet.Moment
open Finset
variable {K : Type} [CommRing K] {p R k l m n : ℕ}

def entry (h : k+l = p) (u : Fin m → K) (f : Fin m → Fin p → Fin R → K)
    (i : Fin (R^k)) (j : Fin (R^l)) :=
  ∑ x, termAt h (u x) (f x) i j

theorem exchange (h : k+l = p) (u : Fin m → K) (v : Fin n → K)
    (f : Fin m → Fin p → Fin R → K) (g : Fin n → Fin p → Fin R → K) :
    (∑ i, ∑ j, entry h u f i j * entry h v g i j) =
      ∑ x, ∑ y, u x * v y * ∏ r, ∑ z, f x r z * g y r z := by
  rw [← Fintype.sum_prod_type' (fun i j => entry h u f i j * entry h v g i j)]
  simp_rw [entry,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  exact contract h (u x) (v y) (f x) (g y)

end DyadicRank.StoredNet.Moment
