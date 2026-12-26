import SharpKLInwardAllowanceTicks

namespace SharpKL
open Real Set SharpKL.Cover

def inwardLeftInt (P₀ P₁ Q H : ℕ) : ℕ :=
  (if rootRatFloor18 (2*P₀) Q=0 then inwardDeltaRoot18 P₁ Q H else
    min (inwardDeltaRoot18 P₁ Q H) (inwardLateInt P₁ Q H (2*P₀) Q))*inwardVarInt

/-- The optional right cutoff is represented by 1/J. A zero downward
square root falls back to the uniform mesh error. -/
def inwardRightInt (P Q A B H J : ℕ) : ℕ :=
  let M := inwardDeltaRoot18 P Q H
  let C := inwardFixedTail18 P Q (2*J-1) (2*J) A B
  let W := jacWeightRat18 1 2 1 J
  if rootRatFloor18 1 J=0 then M*inwardVarInt else
    min (M*inwardVarInt) (M*varNumer W C + inwardLateInt P Q H 1 J*inwardVarInt)

def inwardAtomInt (P Q A₀ A₁ B H : ℕ) : ℕ :=
  inwardAtomRoot18 P Q A₁ B H * inwardFixedTail18 P Q 1 1 A₀ B

private theorem hS : (0:ℝ)<capScale18 := by norm_num [capScale18]

private theorem hV : 0 ≤ inwardVariation := by
  unfold inwardVariation
  have hh : (1:ℝ)≤sqrt 2 := by simpa using sqrt_le_sqrt (show (1:ℝ)≤2 by norm_num)
  exact mul_nonneg (by linarith only [hh]) (exp_pos _).le

private theorem mul_bound {x y : ℝ} {X Y : ℕ} {i j : ℕ}
    (hx : x≤(X:ℝ)/(capScale18:ℝ)^i) (hy : y≤(Y:ℝ)/(capScale18:ℝ)^j)
    (hy₀ : 0≤y) :
    x*y≤((X*Y:ℕ):ℝ)/(capScale18:ℝ)^(i+j) := by
  have hh := mul_le_mul hx hy hy₀ (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hS.le _))
  apply hh.trans_eq
  push_cast
  rw [pow_add]
  ring

theorem inwardLeftInt_sound {P₀ P₁ Q H : ℕ} (hQ : 0<Q) (hH : 0<H) :
    inwardLeftAllowance (2*((P₁:ℝ)/(Q:ℝ))/(H:ℝ)) ((P₀:ℝ)/(Q:ℝ)) ≤
      (inwardLeftInt P₀ P₁ Q H:ℝ)/(capScale18:ℝ)^3 := by
  unfold inwardLeftAllowance inwardLeftInt
  apply mul_bound (i:=1) (j:=2) _ inwardVarInt_sound hV
  simp only [pow_one]
  split
  · exact (min_le_left _ _).trans (inwardDeltaRoot18_sound hQ hH)
  · rename_i hF
    rw [Nat.cast_min, ←min_div_div_right hS.le]
    apply min_le_min (inwardDeltaRoot18_sound hQ hH)
    have hh := inwardLateInt_sound (P:=P₁) (U:=2*P₀) hQ hH hQ (Nat.pos_of_ne_zero hF)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hh

theorem inwardRightInt_sound {P Q A B H J : ℕ}
    (hP : 0<P) (hPQ : P<Q) (hHalf : 2*P≤Q) (hQb : Q≤2^129)
    (hB : 0<B) (hH : 0<H) (hJ : 0<J) (hJb : 2*J≤2^129) :
    inwardRightAllowance (2*((P:ℝ)/(Q:ℝ))/(H:ℝ)) ((P:ℝ)/(Q:ℝ))
      ((A:ℝ)/(B:ℝ)) (1/(J:ℝ)) ≤ (inwardRightInt P Q A B H J:ℝ)/(capScale18:ℝ)^3 := by
  have hQ := Nat.zero_lt_of_lt hPQ
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hJr : (0:ℝ)<J := by exact_mod_cast hJ
  have hP0 : 0<(P:ℝ)/Q := by positivity
  have hP1 : (P:ℝ)/Q≤1/2 := by
    have hh : (2:ℝ)*P≤Q := by exact_mod_cast hHalf
    apply (div_le_iff₀ hQr).2
    linarith only [hh]
  have hY : 1/(J:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hJr).2 (by exact_mod_cast (show 1≤J from hJ))⟩
  have hD : 0<2*J := by positivity
  have hC := inwardFixedTail18_sound (A:=A) (K:=2*J-1) (D:=2*J)
      hP hPQ (Nat.sub_le _ _) hD hJb hQb hB (z:=inwardRightZ ((P:ℝ)/Q) ((A:ℝ)/B) (1/(J:ℝ)))
  have hEq : ((2*J-1:ℕ):ℝ)/((2*J:ℕ):ℝ)=1-(1/(J:ℝ))/2 := by
    rw [Nat.cast_sub (show 1≤2*J by omega)]
    push_cast
    field_simp [hJr.ne']
  have hT := hC (by rw [hEq,inwardRightZ_eq_fixed hP0 hP1 hY.2])
  have hW := jacWeightRat18_sound (P:=1) (Q:=2) (K:=1) (D:=J)
    (by decide) (show 1≤J from hJ) hJ
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at hW
  have hv := varNumer_sound (jacWeight_ge_one (p:=1/2) (by norm_num) (by norm_num) hY)
    hW (tailKernel_nonneg _) hT
  have hm := inwardDeltaRoot18_sound (P:=P) hQ hH
  have hU := mul_bound (i:=1) (j:=2) (by simpa only [pow_one] using hm) inwardVarInt_sound hV
  unfold inwardRightAllowance inwardRightInt
  dsimp only
  split
  · exact (min_le_left _ _).trans hU
  · rename_i hF
    rw [Nat.cast_min, ←min_div_div_right (pow_nonneg hS.le _)]
    apply min_le_min hU
    have hv0 : 0≤(2*jacWeight (1/2) (1/(J:ℝ))-1)*
        tailKernel (inwardRightZ ((P:ℝ)/Q) ((A:ℝ)/B) (1/(J:ℝ))) := by
      have hW1 := jacWeight_ge_one (p:=1/2) (by norm_num) (by norm_num) hY
      exact mul_nonneg (by linarith only [hW1]) (tailKernel_nonneg _)
    have h₁ := mul_bound (i:=1) (j:=2) (by simpa only [pow_one] using hm) hv hv0
    have hl := inwardLateInt_sound (P:=P) hQ hH hJ (Nat.pos_of_ne_zero hF)
    norm_num only [Nat.cast_one] at hl
    have h₂ := mul_bound (i:=1) (j:=2) (by simpa only [pow_one] using hl) inwardVarInt_sound hV
    exact (add_le_add h₁ h₂).trans_eq (by simp only [Nat.cast_add,add_div])

theorem inwardAtomInt_sound {P Q A₀ A₁ B H : ℕ}
    (hP : 0<P) (hPQ : P<Q) (hHalf : 2*P≤Q) (hQb : Q≤2^129)
    (hB : 0<B) (hH : 0<H) :
    2*sqrt (((A₁:ℝ)/(B:ℝ))*((P:ℝ)/(Q:ℝ))/(H:ℝ))*
      tailKernel (inwardRightZ ((P:ℝ)/(Q:ℝ)) ((A₀:ℝ)/(B:ℝ)) 0) ≤
      (inwardAtomInt P Q A₀ A₁ B H:ℝ)/(capScale18:ℝ)^2 := by
  have hQ := Nat.zero_lt_of_lt hPQ
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hP0 : 0<(P:ℝ)/Q := by positivity
  have hP1 : (P:ℝ)/Q≤1/2 := by
    have hh : (2:ℝ)*P≤Q := by exact_mod_cast hHalf
    apply (div_le_iff₀ hQr).2
    linarith only [hh]
  have ht := inwardFixedTail18_sound (A:=A₀) (K:=1) (D:=1)
    hP hPQ (by decide) (by decide) (by decide) hQb hB
    (show ((A₀:ℝ)/(B:ℝ))*unitKL ((P:ℝ)/(Q:ℝ)) (((1:ℕ):ℝ)/((1:ℕ):ℝ)) ≤
      inwardRightZ ((P:ℝ)/(Q:ℝ)) ((A₀:ℝ)/(B:ℝ)) 0 by
      simp [inwardRightZ_eq_fixed hP0 hP1 (show (0:ℝ)≤1 by norm_num)])
  unfold inwardAtomInt
  exact mul_bound (i:=1) (j:=1) (by simpa only [pow_one] using inwardAtomRoot18_sound hQ hB hH)
    (by simpa only [pow_one] using ht) (tailKernel_nonneg _)

#print axioms inwardLeftInt_sound
#print axioms inwardRightInt_sound
#print axioms inwardAtomInt_sound
end SharpKL
