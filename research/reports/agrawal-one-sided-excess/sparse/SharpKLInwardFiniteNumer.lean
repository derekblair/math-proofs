import SharpKLInwardFiniteWeight
import SharpKLInwardFiniteAtom

namespace SharpKL
open Real Set
open scoped BigOperators
set_option maxRecDepth 15000

def inwardFiniteCore18 (m M P₀ P₁ Q A₀ A₁ k : ℕ) : ℕ :=
  if P₀<k*Q then inwardFiniteWeight18 m k*inwardFiniteBand18 m M k P₀ P₁ Q A₀ A₁ else 0

def inwardFiniteNumer18 (m M P₀ P₁ Q A₀ A₁ : ℕ) : ℕ :=
  2*rootRat18 A₁ tiltScale17*(∑ k ∈ Finset.range M, inwardFiniteCore18 m M P₀ P₁ Q A₀ A₁ k
    )+2*rootRat18 A₁ tiltScale17*(capScale18*inwardFiniteAtom18 m M P₀ P₁ Q A₀ A₁)

theorem inwardFiniteNumer18_sound {m M n P₀ P₁ Q A₀ A₁ : ℕ} {p a : ℝ}
    (hm₀ : 0<m) (hm : m≤n) (hM : n≤M) (hN : M≤2^129) (hS : M*Q≤2^129)
    (hP₀ : 0<P₀) (hP₁ : 0<P₁) (hQ : 0<Q)
    (hp : 0<p) (hp' : p≤1/2)
    (hq : (n:ℝ)*p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (ha : a∈Icc ((A₀:ℝ)/(tiltScale17:ℝ)) ((A₁:ℝ)/(tiltScale17:ℝ))) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤
      (inwardFiniteNumer18 m M P₀ P₁ Q A₀ A₁:ℝ)/(capScale18:ℝ)^3 := by
  let v := fun k => inwardFiniteCore18 m M P₀ P₁ Q A₀ A₁ k
  let T := inwardFiniteAtom18 m M P₀ P₁ Q A₀ A₁
  let R := rootRat18 A₁ tiltScale17
  have hn : 0<n := hm₀.trans_le hm
  have hNr : (0:ℝ)<n := by exact_mod_cast hn
  have hp₁ : p<1 := by linarith only [hp']
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have ha₀ : 0≤a := (by positivity : 0≤(A₀:ℝ)/(tiltScale17:ℝ)).trans ha.1
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hCore : (∑ k ∈ Finset.range n, fittedMass n k*gatedKernel n k p a)≤
      (∑ k ∈ Finset.range M,(v k:ℝ))/(capScale18:ℝ)^2 := by
    rw [Finset.sum_div]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hM) (fun k _ _ => by positivity))
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k<n := Finset.mem_range.mp hk
    by_cases hN₀ : P₀<k*Q
    · have hK : 0<k := by
        by_contra! hh
        have hh' : k=0 := by omega
        simp [hh'] at hN₀
      have hB := inwardFiniteBand18_sound hm hM hN hS hK hkn hP₀ hP₁ hQ hp hp₁ hq ha
      have hW := inwardFiniteWeight18_sound hm hK hkn
      have hG : 0≤gatedKernel n k p a := by
        unfold gatedKernel kernel
        split
        · rename_i h
          exact mul_nonneg (mul_nonneg ha₀ (binScore_nonneg_signed hn hkn.le hp hp₁ h.le)) (exp_pos _).le
        · exact le_rfl
      exact (mul_le_mul hW hB hG (by positivity)).trans_eq (by
        unfold v inwardFiniteCore18
        rw [if_pos hN₀]
        push_cast
        ring)
    · have hK : (k:ℝ)≤(P₀:ℝ)/(Q:ℝ) := (le_div_iff₀ hQr).2 (by exact_mod_cast le_of_not_gt hN₀)
      have hh : ¬(n:ℝ)*p<(k:ℝ) := not_lt.mpr (hK.trans hq.1)
      unfold gatedKernel v inwardFiniteCore18
      simp only [if_neg hh,if_neg hN₀,mul_zero,Nat.cast_zero,zero_div,le_refl]
  have hAtom := inwardFiniteAtom18_sound hm₀ hm hM hN hS hP₀ hP₁ hQ hp hp' hq ha
  have hs : (∑ k ∈ Finset.range n,fittedMass n k*gatedKernel n k p a)+gatedKernel n n p a≤
      (∑ k ∈ Finset.range M,(v k:ℝ))/(capScale18:ℝ)^2+(T:ℝ)/(capScale18:ℝ) :=
    add_le_add hCore hAtom
  have hRt := rootRat18_sound (by decide : 0<tiltScale17) ha₀ ha.2
  have hPos : 0≤(∑ k ∈ Finset.range M,(v k:ℝ))/(capScale18:ℝ)^2+(T:ℝ)/(capScale18:ℝ) := by positivity
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hn hp hp₁,Finset.sum_range_succ]
  have hF : fittedMass n n=1 := by simp [fittedMass,hNr.ne']
  rw [hF,one_mul]
  calc
    _ ≤ (2*sqrt a)*((∑ k ∈ Finset.range M,(v k:ℝ))/(capScale18:ℝ)^2+(T:ℝ)/(capScale18:ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (2*((R:ℝ)/(capScale18:ℝ)))*
        ((∑ k ∈ Finset.range M,(v k:ℝ))/(capScale18:ℝ)^2+(T:ℝ)/(capScale18:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRt (by norm_num)) hPos
    _ = _ := by
      unfold inwardFiniteNumer18
      push_cast
      simp only [R,T,v]
      field_simp [hC.ne'] <;> ring

#print axioms inwardFiniteNumer18_sound
end SharpKL
