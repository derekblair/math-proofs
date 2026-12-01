import SharpKLInwardWedgeBand
import SharpKLInwardWedgeWeight

namespace SharpKL
open Real Set
open scoped BigOperators
set_option maxRecDepth 15000


def wedgePrefixNumer18 (P₀ P₁ Q A₀ A₁ B : ℕ) : ℕ :=
  2*rootRat18 A₁ B*
    (∑ j ∈ Finset.range 767, wedgeFittedWeight18 (j+1)*wedgeBand18 P₀ P₁ Q A₀ A₁ B (j+1))

theorem wedgePrefixNumer18_sound {P₀ P₁ Q A₀ A₁ B n : ℕ} {p a : ℝ}
    (hn : 1024≤n) (hP₀ : 0<P₀) (hP₁ : 0<P₁) (hQ : 0<Q) (hB : 0<B) (hsize : Q≤192*P₀)
    (hp : 0<p) (hp₁ : p<1)
    (hq : (n:ℝ)*p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (ha : a∈Icc ((A₀:ℝ)/(B:ℝ)) ((A₁:ℝ)/(B:ℝ))) :
    2*sqrt a*(∑ j ∈ Finset.range 768, fittedMass n j*gatedKernel n j p a) ≤
      (wedgePrefixNumer18 P₀ P₁ Q A₀ A₁ B:ℝ)/(capScale18:ℝ)^3 := by
  let v := fun j => wedgeFittedWeight18 (j+1)*wedgeBand18 P₀ P₁ Q A₀ A₁ B (j+1)
  have ha₀ : 0≤a := (by positivity : 0≤(A₀:ℝ)/(B:ℝ)).trans ha.1
  have hG : gatedKernel n 0 p a=0 := by
    unfold gatedKernel
    simp only [Nat.cast_zero,not_lt.mpr (show 0≤(n:ℝ)*p by positivity),ite_false]
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hE : 0≤(∑ j ∈ Finset.range 767, (v j:ℝ))/(capScale18:ℝ)^2 := by positivity
  have hS : (∑ j ∈ Finset.range 768, fittedMass n j*gatedKernel n j p a)≤
      (∑ j ∈ Finset.range 767, (v j:ℝ))/(capScale18:ℝ)^2 := by
    rw [show (768:ℕ)=767+1 by decide,Finset.sum_range_succ',hG,mul_zero,add_zero,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hj₁ := Finset.mem_range.mp hj
    have hk : 0<j+1 := by omega
    have hk₁ : j+1<768 := by omega
    have hF := wedgeFittedWeight18_sound hn hk hk₁
    have hK := wedgeBand18_sound hn hk hk₁ hP₀ hP₁ hQ hB hsize hp hp₁ hq ha
    have hG0 : 0≤gatedKernel n (j+1) p a := by
      unfold gatedKernel kernel
      split
      · rename_i hh
        have hB0 := binScore_nonneg_signed (by omega : 0<n) (by omega : j+1≤n) hp hp₁ hh.le
        exact mul_nonneg (mul_nonneg ha₀ hB0) (exp_pos _).le
      · exact le_rfl
    exact (mul_le_mul hF hK hG0 (by positivity)).trans_eq (by
      dsimp [v]
      push_cast
      ring)
  have hR := rootRat18_sound hB ha₀ ha.2
  calc
    _ ≤ (2*sqrt a)*((∑ j ∈ Finset.range 767, (v j:ℝ))/(capScale18:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ (2*((rootRat18 A₁ B:ℕ):ℝ)/(capScale18:ℝ))*
        ((∑ j ∈ Finset.range 767, (v j:ℝ))/(capScale18:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ hE
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hR (by norm_num)
    _ = _ := by
      unfold wedgePrefixNumer18
      push_cast
      simp only [v,Nat.cast_mul]

      ring

#print axioms wedgePrefixNumer18_sound
end SharpKL
