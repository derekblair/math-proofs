import SharpKLOutwardShapeTicks

namespace SharpKL
open Real Set MeasureTheory SharpKL.Cover
open scoped BigOperators

def rootRat18 (U V : ℕ) : ℕ := Nat.sqrt ((capScale18^2*U)/V)+1

theorem rootRat18_sound {U V : ℕ} {z : ℝ} (hV : 0<V) (hz : 0≤z)
    (h : z≤(U:ℝ)/(V:ℝ)) : sqrt z≤(rootRat18 U V:ℝ)/(capScale18:ℝ) := by
  have hN : capScale18^2*U<(rootRat18 U V)^2*V := by
    apply (Nat.div_lt_iff_lt_mul hV).1
    exact Nat.lt_succ_sqrt' _
  have hR : (capScale18:ℝ)^2*(U:ℝ)<(rootRat18 U V:ℝ)^2*(V:ℝ) := by exact_mod_cast hN
  have hVp : (0:ℝ)<V := by exact_mod_cast hV
  have hS : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hY := mul_le_mul_of_nonneg_left ((le_div_iff₀ hVp).1 h)
    (show 0≤(capScale18:ℝ)^2 from sq_nonneg _)
  have hSq : (sqrt z*(capScale18:ℝ))^2≤(rootRat18 U V:ℝ)^2 := by
    rw [mul_pow,sq_sqrt hz]
    apply le_of_mul_le_mul_right _ hVp
    calc
      _ = (capScale18:ℝ)^2*(z*(V:ℝ)) := by ring
      _ ≤ (capScale18:ℝ)^2*(U:ℝ) := hY
      _ ≤ _ := hR.le
  apply (le_div_iff₀ hS).2
  apply nonneg_le_nonneg_of_sq_le_sq (Nat.cast_nonneg _)
  simpa only [pow_two] using hSq

def jacWeightRat18 (P Q K D : ℕ) : ℕ := rootRat18 (Q*D) (Q*D-P*K)

theorem jacWeightRat18_sound {P Q K D : ℕ} (hP : P<Q) (hK : K≤D) (hD : 0<D) :
    jacWeight ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ))≤(jacWeightRat18 P Q K D:ℝ)/(capScale18:ℝ) := by
  have hQR : (0:ℝ)<Q := by exact_mod_cast (Nat.zero_lt_of_lt hP)
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hk : P*K<Q*D :=
    (Nat.mul_le_mul_left P hK).trans_lt (Nat.mul_lt_mul_of_pos_right hP hD)
  have hden : (0:ℝ)<((Q*D-P*K:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hk)
  have hR : (0:ℝ)<(Q:ℝ)*(D:ℝ)-(P:ℝ)*(K:ℝ) := by
    push_cast [Nat.cast_sub hk.le] at hden
    exact hden
  have hE : 1-((P:ℝ)/(Q:ℝ))*((K:ℝ)/(D:ℝ)) =
      ((Q*D-P*K:ℕ):ℝ)/((Q*D:ℕ):ℝ) := by
    rw [Nat.cast_sub hk.le]
    push_cast
    field_simp [hQR.ne',hDR.ne']
  unfold jacWeight jacWeightRat18
  rw [hE,←sqrt_inv,inv_div]
  exact rootRat18_sound (Nat.sub_pos_of_lt hk) (by positivity) le_rfl

def outwardCellKernel18 (P₀ P₁ Q A₀ A₁ N j : ℕ) : ℕ :=
  bandCap18 (A₀*shapeLower18 P₀ Q ((j+1)^2) (N^2))
            (A₁*shapeUpper18 P₁ Q (j^2) (N^2))

private theorem join_tick_scales (A L : ℕ) :
    ((A*L:ℕ):ℝ)/(bandScale35:ℝ) = ((A:ℝ)/(tiltScale17:ℝ))*((L:ℝ)/2^18) := by
  push_cast
  norm_num [bandScale35,tiltScale17]
  ring

private theorem cellL_nat (N j : ℕ) : cellL N j=((j^2:ℕ):ℝ)/((N^2:ℕ):ℝ) := by
  unfold cellL
  simp [div_pow]
private theorem cellR_nat (N j : ℕ) : cellR N j=(((j+1)^2:ℕ):ℝ)/((N^2:ℕ):ℝ) := by
  unfold cellR
  simp [div_pow]

theorem outwardCellKernel18_sound {P₀ P₁ Q A₀ A₁ N j : ℕ} {z : ℝ}
    (hP₀ : P₀<Q) (hP₁ : P₁<Q) (hN : 0<N) (hj : j<N)
    (hSize : Q*N^2≤2^129) (hQSize : Q≤2^129)
    (hz : z∈Icc (((A₀:ℝ)/(tiltScale17:ℝ))*outwardShapeClosed ((P₀:ℝ)/(Q:ℝ)) (cellR N j))
      (((A₁:ℝ)/(tiltScale17:ℝ))*outwardShapeClosed ((P₁:ℝ)/(Q:ℝ)) (cellL N j))) :
    kernel z≤(outwardCellKernel18 P₀ P₁ Q A₀ A₁ N j:ℝ)/(capScale18:ℝ) := by
  have hKL : j^2≤N^2 := Nat.pow_le_pow_left hj.le _
  have hKR : (j+1)^2≤N^2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hj) _
  have hDp : 0<N^2 := Nat.pow_pos hN
  have hL := outwardShapeTicks18_sound hP₀ hKR hDp hSize hQSize
  have hR := outwardShapeTicks18_sound hP₁ hKL hDp hSize hQSize
  unfold outwardCellKernel18
  apply bandCap18_sound
  · rw [join_tick_scales]
    apply le_trans _ hz.1
    rw [cellR_nat]
    exact mul_le_mul_of_nonneg_left hL.1 (by positivity)
  · apply hz.2.trans
    rw [join_tick_scales,cellL_nat]
    exact mul_le_mul_of_nonneg_left hR.2 (by positivity)

def outwardIntegralInt (P₀ P₁ Q A₀ A₁ N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, outwardCellKernel18 P₀ P₁ Q A₀ A₁ N j *
    jacWeightRat18 P₁ Q ((j+1)^2) (N^2)

theorem outwardIntegralInt_sound {P₀ P₁ Q A₀ A₁ N : ℕ} {p σ : ℝ}
    (hP₀ : P₀<Q) (hP₁ : P₁<Q) (hN : 0<N) (hp : 0<p)
    (hSize : Q*N^2≤2^129) (hQSize : Q≤2^129)
    (hP : p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (hτ : σ*p∈Icc ((A₀:ℝ)/(tiltScale17:ℝ)) ((A₁:ℝ)/(tiltScale17:ℝ))) :
    (∫ t in (0:ℝ)..1, outwardG p σ (t^2)*jacWeight p (t^2))
      ≤ (outwardIntegralInt P₀ P₁ Q A₀ A₁ N:ℝ)/((N:ℝ)*(capScale18:ℝ)^2) := by
  have hQ : (0:ℝ)<Q := by exact_mod_cast (Nat.zero_lt_of_lt hP₁)
  have hB := outward_integral_upper_from_caps hN (by positivity)
    ((div_lt_one hQ).2 (by exact_mod_cast hP₁)) hP hp (by positivity) hτ
    (fun j => (outwardCellKernel18 P₀ P₁ Q A₀ A₁ N j:ℝ)/(capScale18:ℝ))
    (fun j => (jacWeightRat18 P₁ Q ((j+1)^2) (N^2):ℝ)/(capScale18:ℝ))
    (fun _ hj _ hz => outwardCellKernel18_sound hP₀ hP₁ hN hj hSize hQSize hz)
    (fun j hj => by
      rw [cellR_nat]
      exact jacWeightRat18_sound hP₁ (Nat.pow_le_pow_left (Nat.succ_le_of_lt hj) _) (Nat.pow_pos hN))
  apply hB.trans_eq
  unfold outwardIntegralInt
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms rootRat18_sound
#print axioms outwardIntegralInt_sound
end SharpKL
