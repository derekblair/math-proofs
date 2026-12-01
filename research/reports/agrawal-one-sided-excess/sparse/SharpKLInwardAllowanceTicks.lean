import SharpKLInwardFixedTail

namespace SharpKL
open Real Set SharpKL.Cover

def rootRatFloor18 (U V : ℕ) : ℕ := Nat.sqrt (capScale18^2*U/V)

theorem rootRatFloor18_sound {U V : ℕ} (hV : 0<V) :
    (rootRatFloor18 U V:ℝ)/(capScale18:ℝ)≤sqrt ((U:ℝ)/(V:ℝ)) := by
  have hS : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hVr : (0:ℝ)<V := by exact_mod_cast hV
  have hh : (rootRatFloor18 U V)^2*V≤capScale18^2*U := by
    unfold rootRatFloor18
    exact (Nat.mul_le_mul_right V (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
  have hr : (rootRatFloor18 U V:ℝ)^2*(V:ℝ)≤(capScale18:ℝ)^2*(U:ℝ) := by exact_mod_cast hh
  apply nonneg_le_nonneg_of_sq_le_sq (sqrt_nonneg _)
  rw [←pow_two, ←pow_two]
  calc
    _ = (rootRatFloor18 U V:ℝ)^2/(capScale18:ℝ)^2 := by ring
    _ ≤ (U:ℝ)/(V:ℝ) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hS) hVr).2
      simpa only [mul_comm ((U:ℝ))] using hr
    _ = _ := (sq_sqrt (by positivity)).symm

def inwardMainRoot18 (A B : ℕ) : ℕ := rootRat18 (50*A) (157*B)
def inwardAtomRoot18 (P Q A B H : ℕ) : ℕ := 2*rootRat18 (A*P) (B*Q*H)
def inwardDeltaRoot18 (P Q H : ℕ) : ℕ := 2*rootRat18 (2*P) (Q*H)

theorem inwardMainRoot18_sound {σ : ℝ} {A B : ℕ} (hσ : 0≤σ) (hB : 0<B)
    (h : σ≤(A:ℝ)/(B:ℝ)) :
    sqrt (σ/π) ≤ (inwardMainRoot18 A B:ℝ)/(capScale18:ℝ) := by
  have hp : (157:ℝ)/50≤π := by linarith only [pi_gt_d2]
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  unfold inwardMainRoot18
  apply rootRat18_sound (by positivity) (by positivity)
  calc
    _ ≤ σ/(157/50) := div_le_div_of_nonneg_left hσ (by norm_num) hp
    _ ≤ ((A:ℝ)/(B:ℝ))/(157/50) := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by push_cast; field_simp [hBr.ne']; <;> ring

theorem inwardAtomRoot18_sound {P Q A B H : ℕ} (hQ : 0<Q) (hB : 0<B) (hH : 0<H) :
    2*sqrt (((A:ℝ)/(B:ℝ))*((P:ℝ)/(Q:ℝ))/(H:ℝ)) ≤
      (inwardAtomRoot18 P Q A B H:ℝ)/(capScale18:ℝ) := by
  have hV : 0<B*Q*H := Nat.mul_pos (Nat.mul_pos hB hQ) hH
  have e : ((A:ℝ)/(B:ℝ))*((P:ℝ)/(Q:ℝ))/(H:ℝ)=((A*P:ℕ):ℝ)/((B*Q*H:ℕ):ℝ) := by
    push_cast; ring
  rw [e]
  have hh := mul_le_mul_of_nonneg_left (rootRat18_sound (U:=A*P) hV (by positivity) le_rfl)
    (show (0:ℝ)≤2 by norm_num)
  apply hh.trans_eq
  unfold inwardAtomRoot18
  push_cast
  ring

theorem inwardDeltaRoot18_sound {P Q H : ℕ} (hQ : 0<Q) (hH : 0<H) :
    2*sqrt (2*((P:ℝ)/(Q:ℝ))/(H:ℝ)) ≤ (inwardDeltaRoot18 P Q H:ℝ)/(capScale18:ℝ) := by
  have e : 2*((P:ℝ)/(Q:ℝ))/(H:ℝ)=((2*P:ℕ):ℝ)/((Q*H:ℕ):ℝ) := by
    push_cast; ring
  rw [e]
  have hh := mul_le_mul_of_nonneg_left (rootRat18_sound (U:=2*P) (Nat.mul_pos hQ hH) (by positivity) le_rfl)
    (show (0:ℝ)≤2 by norm_num)
  apply hh.trans_eq
  unfold inwardDeltaRoot18
  push_cast
  ring

def inwardVarInt : ℕ := varNumer (rootRat18 2 1) kernelPeak18

theorem inwardVarInt_sound : inwardVariation≤(inwardVarInt:ℝ)/(capScale18:ℝ)^2 := by
  unfold inwardVariation inwardVarInt
  apply varNumer_sound ?_ ?_ (exp_pos _).le kernelExpPeak18
  · simpa using sqrt_le_sqrt (show (1:ℝ)≤2 by norm_num)
  · simpa using rootRat18_sound (U:=2) (V:=1) (z:=2) (by decide) (by norm_num) (by norm_num)

/-- The late mesh increment is rounded upward with a certified downward
root. If the downward root is zero, the caller must use the uniform cap. -/
def inwardLateInt (P Q H U V : ℕ) : ℕ :=
  ceilDiv (4*P*capScale18^2) (Q*H*rootRatFloor18 U V)

theorem inwardLateInt_sound {P Q H U V : ℕ} (hQ : 0<Q) (hH : 0<H) (hV : 0<V)
    (hf : 0<rootRatFloor18 U V) :
    2*(2*((P:ℝ)/(Q:ℝ))/(H:ℝ))/sqrt ((U:ℝ)/(V:ℝ)) ≤
      (inwardLateInt P Q H U V:ℝ)/(capScale18:ℝ) := by
  let F := rootRatFloor18 U V
  have hS : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  have hFr : (0:ℝ)<F := by exact_mod_cast hf
  have hDen : 0<Q*H*F := Nat.mul_pos (Nat.mul_pos hQ hH) hf
  have hr := rootRatFloor18_sound (U:=U) hV
  have hh := div_le_div_of_nonneg_left
    (show 0≤2*(2*((P:ℝ)/(Q:ℝ))/(H:ℝ)) by positivity) (div_pos hFr hS) hr
  apply hh.trans
  change 2*(2*((P:ℝ)/(Q:ℝ))/(H:ℝ))/((F:ℝ)/(capScale18:ℝ))≤_
  apply (le_div_iff₀ hS).2
  have he : 2*(2*((P:ℝ)/(Q:ℝ))/(H:ℝ))/((F:ℝ)/(capScale18:ℝ))*(capScale18:ℝ) =
      ((4*P*capScale18^2:ℕ):ℝ)/((Q*H*F:ℕ):ℝ) := by
    push_cast
    field_simp [hQr.ne',hHr.ne',hFr.ne',hS.ne']
    <;> ring
  rw [he]
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast le_ceilDiv_mul (4*P*capScale18^2) (Q*H*F) hDen

#print axioms rootRatFloor18_sound
#print axioms inwardMainRoot18_sound
#print axioms inwardAtomRoot18_sound
#print axioms inwardDeltaRoot18_sound
#print axioms inwardVarInt_sound
#print axioms inwardLateInt_sound
end SharpKL
