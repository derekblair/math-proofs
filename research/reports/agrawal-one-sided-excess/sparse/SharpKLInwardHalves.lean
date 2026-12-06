import SharpKLScaledStirling
import SharpKLOutwardBase

namespace SharpKL
open Real Set
open scoped BigOperators

private theorem split_reflected_halves {f : ℕ → ℝ} (n : ℕ)
    (hf : ∀ j≤n, 0≤f j) :
    (∑ j ∈ Finset.range (n+1), f j) ≤
      f 0+f n+(∑ j ∈ Finset.range (n/2), f (j+1))+
        (∑ j ∈ Finset.range (n/2), f (n-(j+1))) := by
  let m := n/2
  have he : m+1+(n-m)=n+1 := by dsimp [m]; omega
  rw [←he,Finset.sum_range_add]
  have hr : (∑ j ∈ Finset.range (n-m), f (m+1+j)) =
      ∑ j ∈ Finset.range (n-m), f (n-j) := by
    rw [←Finset.sum_range_reflect (fun j => f (m+1+j)) (n-m)]
    apply Finset.sum_congr rfl
    intro j hj
    have hh := Finset.mem_range.mp hj
    rw [show m+1+(n-m-1-j)=n-j by omega]
  rw [hr]
  have ha : (∑ j ∈ Finset.range (n-m), f (n-j)) ≤
      ∑ j ∈ Finset.range (m+1), f (n-j) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by dsimp [m]; omega)
    · intro j _ _
      exact hf _ (Nat.sub_le _ _)
  rw [Finset.sum_range_succ'] at ha
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero] at ha
  change ((∑ j ∈ Finset.range m, f (j+1))+f 0) +
    (∑ j ∈ Finset.range (n-m), f (n-j)) ≤ _
  linarith only [ha]

noncomputable def inwardLeftZ (p σ y : ℝ) : ℝ := σ*unitUpperKL p (y/2)

noncomputable def inwardRightZ (p σ y : ℝ) : ℝ := σ*unitUpperKL p (1-y/2)

noncomputable def inwardLeftG (p σ y : ℝ) : ℝ := kernel (inwardLeftZ p σ y)

noncomputable def inwardRightG (p σ y : ℝ) : ℝ := kernel (inwardRightZ p σ y)

theorem gated_kernel_nonneg {n j : ℕ} (hn : 0<n) (hjn : j≤n)
    {p a : ℝ} (hp : 0<p) (hp' : p<1) (ha : 0≤a) :
    0≤gatedKernel n j p a := by
  unfold gatedKernel
  split
  · rename_i hj
    unfold kernel
    exact mul_nonneg (mul_nonneg ha (binScore_nonneg_signed hn hjn hp hp' hj.le)) (exp_pos _).le
  · exact le_rfl

/-- Exact reduction of the inward signed binomial sum to two nonsingular
positive mesh sums, with explicit upper endpoint and no lower endpoint.
The midpoint can occur in both sums, which only increases the bound. -/
theorem inward_lattice_halves {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) :
    let B := (n:ℝ)/2
    let σ := a*(n:ℝ)
    let g := inwardLeftG p σ
    let h := inwardRightG p σ
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤
      2*sqrt a*(h 0) +
      sqrt (σ/π)*
        ((∑ j ∈ Finset.range (n/2), (1/B)/sqrt (((j+1:ℕ):ℝ)/B)*
          (g (((j+1:ℕ):ℝ)/B)*jacWeight (1/2) (((j+1:ℕ):ℝ)/B))) +
        (∑ j ∈ Finset.range (n/2), (1/B)/sqrt (((j+1:ℕ):ℝ)/B)*
          (h (((j+1:ℕ):ℝ)/B)*jacWeight (1/2) (((j+1:ℕ):ℝ)/B)))) := by
  dsimp only
  let B := (n:ℝ)/2
  let σ := a*(n:ℝ)
  let g := inwardLeftG p σ
  let h := inwardRightG p σ
  let F := fun j => fittedMass n j*gatedKernel n j p a
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hB : 0<B := by dsimp [B]; positivity
  have hF (j : ℕ) (hj : j≤n) : 0≤F j := mul_nonneg (by unfold fittedMass; positivity)
    (gated_kernel_nonneg hn hj hp hp' ha)
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hn hp hp']
  have hS := mul_le_mul_of_nonneg_left (split_reflected_halves n hF) (show 0≤2*sqrt a by positivity)
  have hF0 : F 0=0 := by
    have h0 : ¬(n:ℝ)*p<0 := not_lt.mpr (by positivity)
    simp only [F,gatedKernel,Nat.cast_zero,ite_eq_right h0,mul_zero]
  have hFn : F n=h 0 := by
    have hfit : fittedMass n n=1 := by simp [fittedMass,hnR.ne']
    dsimp [F,h,inwardRightG,inwardRightZ]
    rw [hfit,one_mul,gatedKernel_to_continuum hn le_rfl,div_self hnR.ne']
    simp [σ]
  rw [hF0,hFn,zero_add,mul_add,mul_add] at hS
  have hBρ : B/(n:ℝ)=1/2 := by dsimp [B]; field_simp [hnR.ne']
  have hσB : 2*a*B=σ := by dsimp [B,σ]; ring
  have hP (j : ℕ) (hj : j<n/2) : j+1<n := by omega
  have hScale (j : ℕ) (hj : j<n/2) :=
    fitted_mass_stirling_scaled (n:=n) (k:=j+1) (by omega) (hP j hj) ha hB
  have hGateL (j : ℕ) (hjn : j≤n) :
      gatedKernel n j p a=g ((j:ℝ)/B) := by
    dsimp [g,inwardLeftG,inwardLeftZ,σ,B]
    rw [gatedKernel_to_continuum hn hjn]
    congr 2
    field_simp [hnR.ne']
  have hGateR (j : ℕ) (hjn : j≤n) :
      gatedKernel n (n-j) p a=h ((j:ℝ)/B) := by
    dsimp [h,inwardRightG,inwardRightZ,σ,B]
    rw [gatedKernel_to_continuum hn (Nat.sub_le _ _),Nat.cast_sub hjn]
    congr 2
    field_simp [hnR.ne']
  have hL :
      2*sqrt a*(∑ j ∈ Finset.range (n/2),F (j+1)) ≤
        sqrt (σ/π)*(∑ j ∈ Finset.range (n/2), (1/B)/sqrt (((j+1:ℕ):ℝ)/B)*
          (g (((j+1:ℕ):ℝ)/B)*jacWeight (1/2) (((j+1:ℕ):ℝ)/B))) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hK := (hP j hj').le
    have hs := hScale j hj'
    rw [hBρ,hσB] at hs
    have hG := gated_kernel_nonneg hn hK hp hp' ha
    rw [hGateL (j+1) hK] at hG
    have ht := mul_le_mul_of_nonneg_right hs hG
    dsimp [F]
    rw [hGateL (j+1) hK]
    convert ht using 1 <;> ring
  have hR :
      2*sqrt a*(∑ j ∈ Finset.range (n/2),F (n-(j+1))) ≤
        sqrt (σ/π)*(∑ j ∈ Finset.range (n/2), (1/B)/sqrt (((j+1:ℕ):ℝ)/B)*
          (h (((j+1:ℕ):ℝ)/B)*jacWeight (1/2) (((j+1:ℕ):ℝ)/B))) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hK := (hP j hj').le
    have hs := hScale j hj'
    rw [hBρ,hσB] at hs
    have hG := gated_kernel_nonneg hn (Nat.sub_le n (j+1)) hp hp' ha
    rw [hGateR (j+1) hK] at hG
    have ht := mul_le_mul_of_nonneg_right hs hG
    dsimp [F]
    rw [fitted_mass_reflect hK,hGateR (j+1) hK]
    convert ht using 1 <;> ring
  change 2*sqrt a*(∑ j ∈ Finset.range (n+1),F j) ≤ _
  rw [mul_add]
  dsimp only [B,σ,g,h] at hS hL hR
  linarith only [hS,hL,hR]

#print axioms inward_lattice_halves
end SharpKL
