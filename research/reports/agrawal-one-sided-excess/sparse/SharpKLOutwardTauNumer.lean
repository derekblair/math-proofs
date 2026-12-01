import SharpKLOutwardTauBand
import SharpKLOutwardDirectPrefix

namespace SharpKL
open Real Set SharpKL.Cover
open scoped BigOperators
set_option maxRecDepth 15000

def outwardTauRoot18 (T₁ Q₀ D B : ℕ) : ℕ := min capScale18 (rootRat18 (T₁*D) (B*Q₀))

def outwardTauNumer18 (P₀ P₁ R Q₀ Q₁ D T₀ T₁ B : ℕ) : ℕ :=
  2*outwardTauRoot18 T₁ Q₀ D B*(∑ k ∈ Finset.range (Q₁/D+1),
    outwardMidWeight18 P₁ R Q₀ D k*outwardTauBand18 P₀ P₁ R Q₀ Q₁ D T₀ T₁ B k)

theorem outwardTauNumer18_sound {P₀ P₁ R Q₀ Q₁ D T₀ T₁ B n : ℕ} {p a : ℝ}
    (hn : 0<n) (hP₀r : P₀<R) (hP₁r : P₁<R)
    (hQ₀ : 0<Q₀) (hQ₁ : 0<Q₁) (hD : 0<D) (hB : 0<B)
    (hR₀ : R*Q₀≤2^129) (hR₁ : R*Q₁≤2^129) (hR : R≤2^129)
    (hp : 0<p) (hp' : p≤1/2)
    (hP : p∈Icc ((P₀:ℝ)/(R:ℝ)) ((P₁:ℝ)/(R:ℝ)))
    (hQ : (n:ℝ)*p∈Icc ((Q₀:ℝ)/(D:ℝ)) ((Q₁:ℝ)/(D:ℝ)))
    (hA : a∈Icc (0:ℝ) 1)
    (hT : a*((n:ℝ)*p)∈Icc ((T₀:ℝ)/(B:ℝ)) ((T₁:ℝ)/(B:ℝ))) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤
      (outwardTauNumer18 P₀ P₁ R Q₀ Q₁ D T₀ T₁ B:ℝ)/(capScale18:ℝ)^3 := by
  let q := (n:ℝ)*p
  let V := fun k => outwardMidWeight18 P₁ R Q₀ D k*outwardTauBand18 P₀ P₁ R Q₀ Q₁ D T₀ T₁ B k
  have hn₀ : 0<n := by omega
  have ha : 0≤a := hA.1
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hq : 0<q := by dsimp [q]; positivity
  have hF : ⌊q⌋₊≤Q₁/D := by
    apply (Nat.le_div_iff_mul_le hD).2
    have h := (Nat.floor_le hq.le).trans hQ.2
    exact_mod_cast (le_div_iff₀ (by exact_mod_cast hD : (0:ℝ)<D)).1 h
  rw [outward_direct_prefix_full hn₀ hp hp']
  change 2*sqrt a*(∑ k ∈ Finset.range (⌊q⌋₊+1), fittedMass n k*
      kernel (a*q*outwardShapeClosed p ((k:ℝ)/q)))≤_
  have hS : (∑ k ∈ Finset.range (⌊q⌋₊+1), fittedMass n k*
      kernel (a*q*outwardShapeClosed p ((k:ℝ)/q)))≤
      (∑ k ∈ Finset.range (Q₁/D+1),(V k:ℝ))/(capScale18:ℝ)^2 := by
    rw [Finset.sum_div]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hF 1)) (fun k _ _ => by positivity))
    apply Finset.sum_le_sum
    intro k hk
    have hk₀ : k≤⌊q⌋₊ := by have h := Finset.mem_range.mp hk; omega
    have hK₀ : (k:ℝ)≤q := (by exact_mod_cast hk₀ : (k:ℝ)≤⌊q⌋₊).trans (Nat.floor_le hq.le)
    have hB₀ := outwardTauBand18_sound hP₀r hP₁r hQ₀ hQ₁ hD hB hR₀ hR₁ hR hP hQ hT hK₀
    have hW := outwardMidWeight18_sound hP₁r hQ₀ hD hn hp hp' hP.2 hQ.1 hK₀
    have hKp : 0≤kernel (a*q*outwardShapeClosed p ((k:ℝ)/q)) := by
      unfold kernel
      have hR := outwardShapeClosed_nonneg hp.le (by linarith only [hp'])
        (show ((k:ℝ)/q)∈Icc 0 1 from ⟨by positivity,(div_le_one hq).2 hK₀⟩)
      positivity
    exact (mul_le_mul hW hB₀ hKp (by positivity)).trans_eq (by dsimp [V]; push_cast; ring)
  have hRr : sqrt a≤(outwardTauRoot18 T₁ Q₀ D B:ℝ)/(capScale18:ℝ) := by
    have hBr : (0:ℝ)<B := by exact_mod_cast hB
    have hDr : (0:ℝ)<D := by exact_mod_cast hD
    have hQr : (0:ℝ)<Q₀ := by exact_mod_cast hQ₀
    have hA₁ : a≤((T₁*D:ℕ):ℝ)/((B*Q₀:ℕ):ℝ) := by
      push_cast
      have h := (mul_le_mul_of_nonneg_left hQ.1 ha).trans hT.2
      have h' := (div_le_div_iff₀ hDr hBr).1 (show (a*(Q₀:ℝ))/(D:ℝ)≤(T₁:ℝ)/(B:ℝ) by
        rwa [mul_div_assoc])
      apply (le_div_iff₀ (mul_pos hBr hQr)).2
      linarith only [h']
    have h₂ := rootRat18_sound (Nat.mul_pos hB hQ₀) ha hA₁
    have h₁ : sqrt a≤1 := by simpa only [sqrt_one] using sqrt_le_sqrt hA.2
    unfold outwardTauRoot18
    rw [Nat.cast_min, ←min_div_div_right hC.le,div_self hC.ne']
    exact le_min h₁ h₂
  have hE : 0≤(∑ k ∈ Finset.range (Q₁/D+1),(V k:ℝ))/(capScale18:ℝ)^2 := by positivity
  calc
    _ ≤ (2*sqrt a)*((∑ k ∈ Finset.range (Q₁/D+1),(V k:ℝ))/(capScale18:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ (2*(outwardTauRoot18 T₁ Q₀ D B:ℝ)/(capScale18:ℝ))*
        ((∑ k ∈ Finset.range (Q₁/D+1),(V k:ℝ))/(capScale18:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ hE
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hRr (by norm_num)
    _ = _ := by
      unfold outwardTauNumer18
      push_cast
      simp only [V,Nat.cast_mul]
      ring

#print axioms outwardTauNumer18_sound
end SharpKL
