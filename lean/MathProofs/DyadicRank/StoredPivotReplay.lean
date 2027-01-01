import MathProofs.DyadicRank.StoredPivotBasis

/-! At a successful pivot, correct the coefficients of an arbitrary
target row by one multiple of the saved normalized row. The same
linear combination of residual rows represents the new error. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Matrix Finset
variable {I J K : Type} [Field K] [Fintype I]

def value (A : Matrix I J K) (c : I → K) (j : J) := ∑ i, c i * A i j

def correct (A : Matrix I J K) (v : J → K) (c : I → K) (j : J) (u : I → K) :=
  let a := v j - value A c j
  fun i => c i + a * u i

def replay (A : Matrix I J K) (v : J → K) : List (Step I J K) → (I → K) → I → K
  | [], c => c
  | e :: es, c => replay A v es (correct A v c e.col e.norm)

theorem value_correct (A : Matrix I J K) (v : J → K) (c u : I → K) (j y : J) :
    value A (correct A v c j u) y =
      value A c y + (v j - value A c j) * value A u y := by
  simp only [value,correct,add_mul,sum_add_distrib,mul_assoc,mul_sum]

theorem value_residual (A : Matrix I J K) (d : I → K) (i : I) (j y : J) :
    value (residual A i j) d y = value A d y - value A d j * (A i y / A i j) := by
  simp only [value,residual,of_apply,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]

theorem correct_step [LinearOrder J] (R : I → Finset J) (P : Matrix I I K)
    (v : J → K) (c d : I → K) (i : I) (j : J)
    (he : ∀ y, v y - value (mat K R) c y = value (P * mat K R) d y) (y : J) :
    v y - value (mat K R) (correct (mat K R) v c j (fun k => P i k / sample R P j i)) y =
      value (residual (P * mat K R) i j) d y := by
  have hu : value (mat K R) (fun k => P i k / sample R P j i) y =
      (P * mat K R) i y / (P * mat K R) i j := by
    simp only [value,sample_eq,Matrix.mul_apply,div_mul_eq_mul_div,sum_div]
  rw [value_correct,value_residual,hu,← he y,← he j]
  ring

end DyadicRank.StoredPivot
