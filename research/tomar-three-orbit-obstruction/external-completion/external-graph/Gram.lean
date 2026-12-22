import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

open Matrix

namespace ForcedExternal

theorem adjacency_polynomial {R : Type*} [Ring R] (J S Y : R)
    (hY : Y*Y = 12*Y + 48*J - 3*S)
    (hYS : Y*S = 6*J + 3*S) (hSY : S*Y = 6*J + 3*S)
    (hYJ : Y*J = 81*J) (hJY : J*Y = 81*J)
    (hSS : S*S = 9*S) (hJJ : J*J = 117*J)
    (hJS : J*S = 9*J) (hSJ : S*J = 9*J) :
    let B := 9 + J - S - Y
    B*B = 6*B + 27 + 9*J := by
  dsimp only
  calc
    _ = 81 + 18*J - 18*S - 18*Y +
          (J*J - J*S - J*Y - S*J + S*S + S*Y - Y*J + Y*S + Y*Y)  := by noncomm_ring <;> norm_num [nsmul_eq_mul] <;> abel
    _ = _ := by
      rw [hY, hYS, hSY, hYJ, hJY, hSS, hJJ, hJS, hSJ]
      noncomm_ring <;> norm_num [nsmul_eq_mul] <;> abel

section Gram
variable {U T P : Type*} [Fintype U] [Fintype T] [Fintype P]
variable [DecidableEq U] [DecidableEq T]

theorem tangent_gram_square
    (X : Matrix U T ℤ) (K : Matrix P T ℤ)
    (Ju S : Matrix U U ℤ) (Jt C : Matrix T T ℤ)
    (H : Matrix U P ℤ)
    (hgram : Xᵀ*X = 12 • (1 : Matrix T T ℤ) + Jt - C - Kᵀ*K)
    (hJ : X*Jt*Xᵀ = 81 • Ju)
    (hC : X*C*Xᵀ = 6 • Ju + 3 • S)
    (hK : X*Kᵀ = H) (hK' : K*Xᵀ = Hᵀ) (hH : H*Hᵀ = 27 • Ju) :
    let Y := X*Xᵀ
    Y*Y = 12 • Y + 48 • Ju - 3 • S := by
  dsimp only
  have hk : X*(Kᵀ*K)*Xᵀ = 27 • Ju := by
    calc
      _ = (X*Kᵀ)*(K*Xᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hK, hK', hH]
  calc
    _ = X*(Xᵀ*X)*Xᵀ := by simp only [Matrix.mul_assoc]
    _ = 12 • (X*Xᵀ) + 81 • Ju - (6 • Ju + 3 • S) - 27 • Ju := by
      rw [hgram]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJ, hC, hk]
    _ = _ := by abel

theorem reverse_gram_square
    (X : Matrix U T ℤ) (Ju S B : Matrix U U ℤ)
    (Jt C : Matrix T T ℤ) (H : Matrix U T ℤ)
    (hY : X*Xᵀ = 9 • (1 : Matrix U U ℤ) + Ju - S - B)
    (hB : B*X = 3 • (H-X)) (hH : Xᵀ*H = 9 • Jt)
    (hJ : Xᵀ*Ju*X = 81 • Jt) (hS : Xᵀ*S*X = 6 • Jt + 3 • C) :
    let Z := Xᵀ*X
    Z*Z = 12 • Z + 48 • Jt - 3 • C := by
  dsimp only
  have hb : Xᵀ*B*X = 27 • Jt - 3 • (Xᵀ*X) := by
    rw [Matrix.mul_assoc, hB, Matrix.mul_smul, Matrix.mul_sub, hH]
    abel
  calc
    _ = Xᵀ*(X*Xᵀ)*X := by simp only [Matrix.mul_assoc]
    _ = 9 • (Xᵀ*X) + 81 • Jt - (6 • Jt + 3 • C) - (27 • Jt - 3 • (Xᵀ*X)) := by
      rw [hY]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJ, hS, hb]
    _ = _ := by abel

end Gram

#print axioms adjacency_polynomial
#print axioms tangent_gram_square
#print axioms reverse_gram_square
end ForcedExternal
