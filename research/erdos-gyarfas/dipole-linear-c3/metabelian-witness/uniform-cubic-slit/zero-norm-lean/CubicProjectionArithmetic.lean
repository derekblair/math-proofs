import CubicDifference
import Mathlib.Tactic.NormNum

namespace OrderTwoSlit
variable {Q : Type*} [AddCommGroup Q]

theorem mod_three_smul (v : Q) (h : (3 : ℤ) • v = 0) (i : ℤ) :
    i • v = (i%3) • v := by
  calc
    _ = (i%3+i/3*3) • v := congrArg (fun n : ℤ => n • v) (Int.emod_add_ediv_mul i 3).symm
    _ = _ := by rw [add_zsmul,mul_zsmul,h,zsmul_zero,add_zero]

theorem nonzero_residue_smul {v : Q} (h : (3 : ℤ) • v = 0) (hn : v ≠ 0)
    {i : ℤ} (hi : i%3 ≠ 0) : i • v ≠ 0 := by
  rw [mod_three_smul v h]
  have hor : i%3=1 ∨ i%3=2 := by omega
  rcases hor with eq | eq
  · simpa [eq] using hn
  · rw [eq]
    intro e
    apply hn
    have he : (2 : ℤ) • v + v = 0 := by convert h using 1 <;> abel
    simpa [e] using he

theorem one_nonzero_residue {a b : Q}
    (ha : (3 : ℤ) • a = 0) (hb : (3 : ℤ) • b = 0)
    (han : a ≠ 0) (hbn : b ≠ 0) (i j : ℤ)
    (h : (i%3=0 ∧ j%3≠0) ∨ (i%3≠0 ∧ j%3=0)) :
    i • a + j • b ≠ 0 := by
  rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rw [mod_three_smul a ha,hi,zero_zsmul,zero_add]
    exact nonzero_residue_smul hb hbn hj
  · rw [mod_three_smul b hb,hj,zero_zsmul,add_zero]
    exact nonzero_residue_smul ha han hi

#print axioms one_nonzero_residue
end OrderTwoSlit
