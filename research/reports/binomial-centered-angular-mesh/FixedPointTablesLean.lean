import Mathlib

namespace AgrawalIV1
open Real BigOperators

/-- A rational odd-power logarithm expansion at r=(q-1)/(q+1). -/
def logPoly (r : ℚ) (N : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range N, r^(2*i+1)/(2*(i:ℚ)+1)

def logErr (r : ℚ) (N : ℕ) : ℚ :=
  2 * r^(2*N+1)/(1-r^2)

def logMantissa (q : ℚ) (N : ℕ) : ℚ × ℚ :=
  let r := (q-1)/(q+1)
  let l := logPoly r N
  (l, l+logErr r N)

/-- The mantissa interval uses only rational data; Mathlib's atanh
remainder makes its endpoints directional. -/
theorem logMantissa_sound {q : ℚ} (hq : 1 ≤ q) (N : ℕ) :
    ((logMantissa q N).1:ℝ) ≤ log (q:ℝ) ∧
      log (q:ℝ) ≤ ((logMantissa q N).2:ℝ) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  let r : ℝ := ((q:ℝ)-1)/((q:ℝ)+1)
  have hs : 0 < (q:ℝ)+1 := by linarith
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hq') hs.le
  have hr₁ : r < 1 := (div_lt_one hs).2 (by linarith)
  have he : (1+r)/(1-r)=(q:ℝ) := by
    have hz : 1-r ≠ 0 := (sub_pos.mpr hr₁).ne'
    apply (div_eq_iff hz).2
    dsimp [r]
    field_simp [hs.ne']
    ring
  have hl := Real.sum_range_le_log_div hr₀ hr₁ N
  have hu := Real.log_div_le_sum_range_add hr₀ hr₁ N
  rw [he] at hl hu
  unfold logMantissa
  dsimp
  push_cast [logPoly,logErr]
  change (2 * ∑ i ∈ Finset.range N, r^(2*i+1)/(2*(i:ℝ)+1) ≤ log (q:ℝ)) ∧
    (log (q:ℝ) ≤ 2 * (∑ i ∈ Finset.range N, r^(2*i+1)/(2*(i:ℝ)+1)) +
      2*r^(2*N+1)/(1-r^2))
  constructor
  · linarith
  · rw [show 2*r^(2*N+1)/(1-r^2) = 2*(r^(2*N+1)/(1-r^2)) by rw [mul_div_assoc]]
    linarith

/-- Logarithm enclosure from a signed, externally chosen, dyadic range
reduction. The checker may validate the mantissa and shift with rationals. -/
def logReduced (q : ℚ) (e : ℤ) (N : ℕ) : ℚ × ℚ :=
  let m := logMantissa q N
  let c := logMantissa 2 N
  if e ≥ 0 then (m.1+e*c.1,m.2+e*c.2) else (m.1+e*c.2,m.2+e*c.1)

theorem logReduced_sound {q : ℚ} (hq : 1 ≤ q) (e : ℤ) (N : ℕ) :
    ((logReduced q e N).1:ℝ) ≤ log ((q:ℝ)*(2:ℝ)^e) ∧
      log ((q:ℝ)*(2:ℝ)^e) ≤ ((logReduced q e N).2:ℝ) := by
  have hr : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by linarith)
  have hpow : 0 < (2:ℝ)^e := zpow_pos (by norm_num) _
  rw [Real.log_mul hr.ne' hpow.ne',Real.log_zpow]
  have hm := logMantissa_sound hq N
  have hc := logMantissa_sound (q:=2) (by norm_num) N
  norm_num at hc
  unfold logReduced
  split_ifs with hh
  · have hh' : (0:ℝ)≤(e:ℝ) := by exact_mod_cast hh
    push_cast
    exact ⟨add_le_add hm.1 (mul_le_mul_of_nonneg_left hc.1 hh'),
      add_le_add hm.2 (mul_le_mul_of_nonneg_left hc.2 hh')⟩
  · have hh' : (e:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hh)
    push_cast
    exact ⟨add_le_add hm.1 (mul_le_mul_of_nonpos_left hc.2 hh'),
      add_le_add hm.2 (mul_le_mul_of_nonpos_left hc.1 hh')⟩

/-- Rat arithmetic version for a log table whose exact argument is given. -/
theorem logReduced_value_sound {v q : ℚ} (hq : 1 ≤ q) {e : ℤ}
    (hv : v=q*(2:ℚ)^e) (N : ℕ) :
    ((logReduced q e N).1:ℝ) ≤ log (v:ℝ) ∧
      log (v:ℝ) ≤ ((logReduced q e N).2:ℝ) := by
  rw [hv]
  push_cast
  exact logReduced_sound hq e N

def expPoly (q : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, q^i/(i.factorial:ℚ)

/-- Repeated squaring after reduction can use two rational tail values. -/
def expNegReduced (q : ℚ) (d N : ℕ) : ℚ × ℚ :=
  let t := q/d
  let s := expPoly t N
  let r := t^N * ((N:ℚ)+1) / ((N.factorial:ℚ)*N)
  ((s+r)⁻¹^d, s⁻¹^d)

private theorem expPoly_pos {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) :
    0 < ∑ i ∈ Finset.range N, t^i/(i.factorial:ℝ) := by
  have h := Finset.single_le_sum
    (s:=Finset.range N) (f:=fun i : ℕ ↦ t^i/(i.factorial:ℝ))
    (fun i _ ↦ by positivity) (Finset.mem_range.mpr hN)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  linarith

/-- Numerically exact rational exp enclosure for 0≤q≤d. For the
finite-middle exp table d=32 is sufficient. -/
theorem expNegReduced_sound {q : ℚ} (hq : 0 ≤ q) {d N : ℕ}
    (hd : 0 < d) (hqd : q ≤ d) (hN : 0 < N) :
    ((expNegReduced q d N).1:ℝ) ≤ exp (-(q:ℝ)) ∧
      exp (-(q:ℝ)) ≤ ((expNegReduced q d N).2:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht₀ : 0 ≤ (q:ℝ)/(d:ℝ) := div_nonneg (by exact_mod_cast hq) hd'.le
  have ht₁ : (q:ℝ)/(d:ℝ) ≤ 1 := (div_le_one hd').2 (by exact_mod_cast hqd)
  let t : ℝ := (q:ℝ)/(d:ℝ)
  let S : ℝ := ∑ i ∈ Finset.range N, t^i/(i.factorial:ℝ)
  let R : ℝ := t^N * ((N:ℝ)+1) / ((N.factorial:ℝ)*N)
  have hS : 0 < S := expPoly_pos ht₀ hN
  have hl : S ≤ exp t := Real.sum_le_exp_of_nonneg ht₀ N
  have hu : exp t ≤ S+R := Real.exp_bound' ht₀ ht₁ hN
  have hie : exp (-t) = (exp t)⁻¹ := exp_neg _
  have hl' : (S+R)⁻¹ ≤ exp (-t) := by
    rw [hie]
    exact inv_le_inv₀ (lt_of_lt_of_le (exp_pos _) hu) (exp_pos _) |>.2 hu
  have hu' : exp (-t) ≤ S⁻¹ := by
    rw [hie]
    exact (inv_le_inv₀ (exp_pos _) hS).2 hl
  have hpow : (exp (-t))^d = exp (-(q:ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [t]
    field_simp [hd'.ne']
  have hl'' := pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le (exp_pos _) hu).le) hl' d
  have hu'' := pow_le_pow_left₀ (exp_pos _).le hu' d
  rw [hpow] at hl'' hu''
  unfold expNegReduced expPoly
  dsimp
  push_cast
  exact ⟨hl'',hu''⟩

#print axioms logReduced_value_sound
#print axioms expNegReduced_sound

/-- Ceiling division by a positive integer. -/
def ceilDivNat (u d : ℕ) : ℕ := (u+d-1)/d

theorem le_ceilDivNat_mul (u d : ℕ) (hd : 0<d) :
    u ≤ ceilDivNat u d * d := by
  have h := Nat.mod_add_div (u+d-1) d
  have hm := Nat.mod_lt (u+d-1) hd
  unfold ceilDivNat
  rw [Nat.mul_comm]
  omega

theorem ceilDivNat_le_of_le_mul {u d v : ℕ} (hd : 0<d) (hu : u ≤ v*d) :
    ceilDivNat u d ≤ v := by
  unfold ceilDivNat
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hd).2
  rw [Nat.succ_mul]
  omega

/-- A recurrence with one upward rounding on each exponential lattice step. -/
def expFixedUpper (s b : ℕ) : ℕ → ℕ
  | 0 => s
  | j+1 => ceilDivNat (expFixedUpper s b j * b) s

theorem expFixedUpper_sound {s b : ℕ} (hs : 0 < s) {δ : ℝ}
    (hb : exp (-δ) ≤ (b:ℝ)/(s:ℝ)) (j : ℕ) :
    exp (-(j:ℝ)*δ) ≤ ((expFixedUpper s b j : ℕ):ℝ)/(s:ℝ) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  induction j with
  | zero => simp [expFixedUpper,hs'.ne']
  | succ j ih =>
    have hh := le_ceilDivNat_mul (expFixedUpper s b j*b) s hs
    have hh' : ((expFixedUpper s b j:ℕ):ℝ)*(b:ℝ) ≤
        ((expFixedUpper s b (j+1):ℕ):ℝ)*(s:ℝ) := by exact_mod_cast hh
    have hd : (((expFixedUpper s b j:ℕ):ℝ)/(s:ℝ))*((b:ℝ)/(s:ℝ)) ≤
        ((expFixedUpper s b (j+1):ℕ):ℝ)/(s:ℝ) := by
      rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hs' hs') hs']
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh' hs'.le
    rw [Nat.cast_succ, show -(↑j+1)*δ=-(j:ℝ)*δ + -δ by ring, exp_add]
    exact (mul_le_mul ih hb (exp_pos _).le (by positivity)).trans hd

theorem expFixedUpper_le_scale {s b : ℕ} (hs : 0 < s) (hb : b ≤ s) (j : ℕ) :
    expFixedUpper s b j ≤ s := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact ceilDivNat_le_of_le_mul hs (Nat.mul_le_mul ih hb)

def klExpScale : ℕ := 2^56
def klExpStep : ℕ := 71987259642306560

theorem kl_exp_step_sound : exp (-(1/1024:ℝ)) ≤ (klExpStep:ℝ)/(klExpScale:ℝ) := by
  have h := (expNegReduced_sound (q:=1/1024) (by norm_num) (d:=1) (N:=8)
    (by decide) (by norm_num) (by decide)).2
  have hnum : (expNegReduced (1/1024) 1 8).2 ≤ (klExpStep:ℚ)/(klExpScale:ℚ) := by
    norm_num [expNegReduced,expPoly,Finset.sum_range_succ,klExpScale,klExpStep,Nat.factorial]
  have hnum' : ((expNegReduced (1/1024) 1 8).2:ℝ) ≤
      (klExpStep:ℝ)/(klExpScale:ℝ) := by
    have haux : ((expNegReduced (1/1024) 1 8).2:ℝ) ≤
        (((klExpStep:ℚ)/(klExpScale:ℚ):ℚ):ℝ) := Rat.cast_le.mpr hnum
    simpa only [Rat.cast_div,Rat.cast_natCast] using haux
  simpa using h.trans hnum'

/-- The table used by the finite census at precision 2^-40; generated
from a single verified step at precision 2^-56. -/
def klExpCeil40 (j : ℕ) : ℕ :=
  ceilDivNat (expFixedUpper klExpScale klExpStep j) (2^16)

theorem klExpCeil40_sound (j : ℕ) {z : ℝ} (hz : (j:ℝ)/1024 ≤ z) :
    exp (-z) ≤ ((klExpCeil40 j : ℕ):ℝ)/(2:ℝ)^40 := by
  have h := expFixedUpper_sound (s:=klExpScale) (b:=klExpStep)
    (by decide) kl_exp_step_sound j
  have hn := le_ceilDivNat_mul (expFixedUpper klExpScale klExpStep j) (2^16) (by decide)
  have hr : ((expFixedUpper klExpScale klExpStep j : ℕ):ℝ) ≤
      ((klExpCeil40 j : ℕ):ℝ)*(2:ℝ)^16 := by exact_mod_cast hn
  have hq : ((expFixedUpper klExpScale klExpStep j : ℕ):ℝ)/(klExpScale:ℝ) ≤
      ((klExpCeil40 j : ℕ):ℝ)/(2:ℝ)^40 := by
    norm_num [klExpScale] at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he : exp (-z) ≤ exp (-(j:ℝ)*(1/1024)) := by
    apply Real.exp_le_exp.mpr
    linarith
  exact he.trans (h.trans hq)

theorem klExpCeil40_le_one (j : ℕ) : klExpCeil40 j ≤ 2^40 := by
  apply ceilDivNat_le_of_le_mul (by decide)
  have h := expFixedUpper_le_scale (s:=klExpScale) (b:=klExpStep)
    (by decide) (by decide) j
  exact h.trans (by decide)

#print axioms kl_exp_step_sound
#print axioms klExpCeil40_sound
#print axioms klExpCeil40_le_one

def logTermNum (s b i : ℕ) : ℕ := s*b^(2*i+1)
def logTermDen (d i : ℕ) : ℕ := (2*i+1)*d^(2*i+1)

def logFixedMantissa56 (b d : ℕ) : ℕ × ℕ :=
  (2 * ∑ i ∈ Finset.range 20, logTermNum klExpScale b i / logTermDen d i,
   2 * (∑ i ∈ Finset.range 20, ceilDivNat (logTermNum klExpScale b i) (logTermDen d i)) + 1)

private theorem logFixedTerm_sound (s b d i : ℕ) (hd : 0 < d) :
    (((logTermNum s b i / logTermDen d i : ℕ):ℝ)) ≤
      (s:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) ∧
    (s:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) ≤
      ((ceilDivNat (logTermNum s b i) (logTermDen d i) : ℕ):ℝ) := by
  have h := Nat.div_mul_le_self (logTermNum s b i) (logTermDen d i)
  have hd' : 0 < logTermDen d i := by unfold logTermDen; positivity
  have hc := le_ceilDivNat_mul (logTermNum s b i) (logTermDen d i) hd'
  have hden : 0 < (logTermDen d i:ℝ) := by exact_mod_cast hd'
  have ha : (s:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) =
      ((logTermNum s b i:ℕ):ℝ)/((logTermDen d i:ℕ):ℝ) := by
    have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
    unfold logTermNum logTermDen
    push_cast
    rw [div_pow]
    field_simp [hdp.ne']
  rw [ha]
  constructor
  · apply (le_div_iff₀ hden).2
    exact_mod_cast h
  · apply (div_le_iff₀ hden).2
    exact_mod_cast hc

/-- Fixed-point mantissa log bounds. The exact input ratio b/d must
be in [0,1/3], as for b/d=(m-1)/(m+1) with 1≤m≤2. -/
theorem logFixedMantissa56_sound (b d : ℕ) (hd : 0 < d) (hb : 3*b ≤ d) :
    (((logFixedMantissa56 b d).1:ℕ):ℝ) ≤
      (klExpScale:ℝ)*log ((1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))) ∧
    (klExpScale:ℝ)*log ((1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))) ≤
      (((logFixedMantissa56 b d).2:ℕ):ℝ) := by
  let r : ℝ := (b:ℝ)/(d:ℝ)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hbr : 3*(b:ℝ) ≤ (d:ℝ) := by exact_mod_cast hb
  have hr : r ≤ 1/3 := (div_le_iff₀ hdp).2 (by linarith)
  have hr₁ : r < 1 := by linarith
  have hs : 0 < (klExpScale:ℝ) := by norm_num [klExpScale]
  let P : ℝ := ∑ i ∈ Finset.range 20, r^(2*i+1)/(2*(i:ℝ)+1)
  have hL : (∑ i ∈ Finset.range 20, ((logTermNum klExpScale b i /
      logTermDen d i : ℕ):ℝ)) ≤ (klExpScale:ℝ)*P := by
    dsimp [P]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (logFixedTerm_sound klExpScale b d i hd).1
  have hU : (klExpScale:ℝ)*P ≤ ∑ i ∈ Finset.range 20,
      ((ceilDivNat (logTermNum klExpScale b i) (logTermDen d i) : ℕ):ℝ) := by
    dsimp [P]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (logFixedTerm_sound klExpScale b d i hd).2
  have hl : P ≤ 1/2*log ((1+r)/(1-r)) := Real.sum_range_le_log_div hr₀ hr₁ 20
  have hu : 1/2*log ((1+r)/(1-r)) ≤ P+r^(2*20+1)/(1-r^2) :=
    Real.log_div_le_sum_range_add hr₀ hr₁ 20
  have hsq : r^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hr₀ hr 2
  have hpw : r^(41:ℕ) ≤ (1/3:ℝ)^41 := pow_le_pow_left₀ hr₀ hr 41
  have hrem : (klExpScale:ℝ)*(r^(41:ℕ)/(1-r^2)) ≤ 1/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by nlinarith : 0<1-r^2)).2
    calc
      _ ≤ (klExpScale:ℝ)*(1/3:ℝ)^41 := mul_le_mul_of_nonneg_left hpw hs.le
      _ ≤ 1/2*(8/9:ℝ) := by norm_num [klExpScale]
      _ ≤ _ := by nlinarith
  have hle := mul_le_mul_of_nonneg_left hl hs.le
  have hge := mul_le_mul_of_nonneg_left hu hs.le
  unfold logFixedMantissa56
  dsimp
  push_cast
  change _ ≤ (klExpScale:ℝ)*log ((1+r)/(1-r)) ∧
    (klExpScale:ℝ)*log ((1+r)/(1-r)) ≤ _
  exact ⟨by linarith only [hL,hle],by linarith only [hU,hge,hrem]⟩

#print axioms logFixedMantissa56_sound

/-- Signed dyadic range reduction of the directed integer mantissa bounds. -/
def logFixed56 (b d : ℕ) (e : ℤ) : ℤ × ℤ :=
  let M := logFixedMantissa56 b d
  let C := logFixedMantissa56 1 3
  if 0 ≤ e then ((M.1:ℤ)+e*C.1,(M.2:ℤ)+e*C.2)
  else ((M.1:ℤ)+e*C.2,(M.2:ℤ)+e*C.1)

theorem logFixed56_sound (b d : ℕ) (e : ℤ) (hd : 0 < d) (hb : 3*b ≤ d) :
    let q : ℝ := (1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))*(2:ℝ)^e
    ((logFixed56 b d e).1:ℝ) ≤ (klExpScale:ℝ)*log q ∧
      (klExpScale:ℝ)*log q ≤ ((logFixed56 b d e).2:ℝ) := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hbr : 3*(b:ℝ) ≤ (d:ℝ) := by exact_mod_cast hb
  have hr : (b:ℝ)/(d:ℝ) ≤ 1/3 := (div_le_iff₀ hdp).2 (by linarith)
  have hr₀ : 0 ≤ (b:ℝ)/(d:ℝ) := by positivity
  have hm : 0 < (1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ)) :=
    div_pos (by linarith) (by linarith)
  have hz : 0 < (2:ℝ)^e := zpow_pos (by norm_num) _
  dsimp only
  rw [Real.log_mul hm.ne' hz.ne',Real.log_zpow,mul_add,mul_left_comm (klExpScale:ℝ)]
  have hM := logFixedMantissa56_sound b d hd hb
  have hC := logFixedMantissa56_sound 1 3 (by decide) (by decide)
  have ht : (1+(1:ℝ)/3)/(1-(1:ℝ)/3)=2 := by norm_num
  rw [show ((1:ℕ):ℝ)=1 by norm_num,show ((3:ℕ):ℝ)=3 by norm_num,ht] at hC
  unfold logFixed56
  split_ifs with he
  · have he' : (0:ℝ)≤(e:ℝ) := by exact_mod_cast he
    push_cast
    exact ⟨add_le_add hM.1 (mul_le_mul_of_nonneg_left hC.1 he'),
      add_le_add hM.2 (mul_le_mul_of_nonneg_left hC.2 he')⟩
  · have he' : (e:ℝ)≤0 := by exact_mod_cast (le_of_not_ge he)
    push_cast
    exact ⟨add_le_add hM.1 (mul_le_mul_of_nonpos_left hC.2 he'),
      add_le_add hM.2 (mul_le_mul_of_nonpos_left hC.1 he')⟩

def logFixed40 (b d : ℕ) (e : ℤ) : ℤ × ℤ :=
  let a := logFixed56 b d e
  (a.1/(2^16), -((-a.2)/(2^16)))

/-- Full directed log lattice enclosure, including negative log values. -/
theorem logFixed40_sound (b d : ℕ) (e : ℤ) (hd : 0 < d) (hb : 3*b ≤ d) :
    let q : ℝ := (1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))*(2:ℝ)^e
    ((logFixed40 b d e).1:ℝ) ≤ (2:ℝ)^40*log q ∧
      (2:ℝ)^40*log q ≤ ((logFixed40 b d e).2:ℝ) := by
  let a := logFixed56 b d e
  let q : ℝ := (1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))*(2:ℝ)^e
  have ht : (a.1:ℝ) ≤ (klExpScale:ℝ)*log q ∧
      (klExpScale:ℝ)*log q ≤ (a.2:ℝ) := logFixed56_sound b d e hd hb
  have hn : (2^16:ℤ) ≠ 0 := by norm_num
  have h₁ := Int.ediv_mul_le a.1 hn
  have h₂ := Int.ediv_mul_le (-a.2) hn
  have hL : ((a.1/(2^16):ℤ):ℝ)*(2:ℝ)^16 ≤ (a.1:ℝ) := by exact_mod_cast h₁
  have hU : -(a.2:ℝ) ≥ (((-a.2)/(2^16):ℤ):ℝ)*(2:ℝ)^16 := by exact_mod_cast h₂
  change ((a.1/(2^16):ℤ):ℝ) ≤ (2:ℝ)^40*log q ∧
      (2:ℝ)^40*log q ≤ ((-((-a.2)/(2^16)):ℤ):ℝ)
  push_cast
  norm_num [klExpScale] at hL hU ht ⊢
  constructor <;> linarith [ht.1,ht.2]

#print axioms logFixed40_sound
end AgrawalIV1
