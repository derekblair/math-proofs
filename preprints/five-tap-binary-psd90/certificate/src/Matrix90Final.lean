import Matrix90Rows
import Matrix90Keys
import Matrix90Mass
import BinaryBlockAdapter
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
theorem zero_mass : fiberWeight g (fun p=>Q p.1 p.2) z=900000 := by
  rw [cast_fibre forward_all cover_all nodup_all,zero_mass_int]
  norm_num
theorem five_tap_psd90_bound (a : Fin 5→ℤ) (D m : ℕ)
    (ha : ∀ r,0≤a r ∧ a r≤(D:ℤ))
    (hinj : Function.Injective (blockVal a m)) :
    (119111:ℕ)^m ≤ (((4:ℕ)^m-1)*D+1)*4500^m := by
  have hb := block_kernel_bound Q Q_psd W g diff z diff_all zero_diff unique_all
    (support_witness forward_all cover_all nodup_all witness_all) a D m ha hinj
  rw [total_mass,zero_mass] at hb
  have h : (23822200:ℕ)^m ≤ (((4:ℕ)^m-1)*D+1)*900000^m := by exact_mod_cast hb
  have h1 : (23822200:ℕ)=200*119111 := by decide
  have h2 : (900000:ℕ)=200*4500 := by decide
  rw [h1,h2,Nat.mul_pow,Nat.mul_pow,←Nat.mul_assoc,Nat.mul_comm (((4:ℕ)^m-1)*D+1),Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
theorem five_tap_binary90_bound (a : Fin 5→ℤ) (D m : ℕ)
    (ha : ∀ r,0≤a r ∧ a r≤(D:ℤ))
    (hinj : Function.Injective (binaryVal a (m*2))) :
    (119111:ℕ)^m ≤ (((4:ℕ)^m-1)*D+1)*4500^m :=
  five_tap_psd90_bound a D m ha (binary_injective_implies_block a m hinj)
#print axioms zero_mass
#print axioms five_tap_psd90_bound
#print axioms five_tap_binary90_bound
end Stencil90
