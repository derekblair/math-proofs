import Mathlib

namespace Vi6SmoothedCone
open scoped BigOperators

def kernel {ι : Type*} [Fintype ι] (g r : ι → ℕ) : ℕ :=
  ∏ i, (g i + r i).choose (r i)

theorem coordinate_elevation (g r : ℕ) :
    (g+1) * (g+1+r).choose r = (g+r+1) * (g+r).choose r := by
  have h := Nat.choose_mul_succ_eq (g+r) r
  have he : g+r+1-r=g+1 := by omega
  rw [he] at h
  convert h.symm using 1 <;> rw [Nat.mul_comm] <;> ring_nf

theorem kernel_elevation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g r : ι → ℕ) (i : ι) :
    (g i+1) * kernel (Function.update g i (g i+1)) r =
      (g i+r i+1) * kernel g r := by
  unfold kernel
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  simp only [Function.update_self]
  have heq :
    (∏ j ∈ (Finset.univ : Finset ι).erase i,
       (Function.update g i (g i+1) j + r j).choose (r j)) =
    (∏ j ∈ (Finset.univ : Finset ι).erase i, (g j+r j).choose (r j)) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq, ← mul_assoc, coordinate_elevation, mul_assoc]

theorem sum_elevation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g r : ι → ℕ) :
    (∑ i, (g i+1) * kernel (Function.update g i (g i+1)) r) =
      ((∑ i, g i)+(∑ i, r i)+Fintype.card ι)*kernel g r := by
  simp only [kernel_elevation, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  simp

#print axioms coordinate_elevation
#print axioms kernel_elevation
#print axioms sum_elevation
end Vi6SmoothedCone
