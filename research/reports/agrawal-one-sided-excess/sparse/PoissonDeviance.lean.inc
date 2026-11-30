
namespace AgrawalIV1
open Real BigOperators

/-- The exact integer guard for a quantized Stirling mode envelope. -/
theorem poissonMode_of_square_guard {k m : ℕ} (hk : 0 < k)
    (h : 4*signedScale^2 ≤ 25*k*m^2) :
    poissonMode k ≤ (m:ℝ)/(signedScale:ℝ) := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hs : 0<(signedScale:ℝ) := by norm_num [signedScale]
  have hsk : 0< sqrt (k:ℝ) := sqrt_pos.2 hk'
  have hh : 4*(signedScale:ℝ)^2 ≤ 25*(k:ℝ)*(m:ℝ)^2 := by exact_mod_cast h
  have hc : 0≤(m:ℝ)*sqrt (k:ℝ) := by positivity
  have Hk := sq_sqrt hk'.le
  have ht : ((m:ℝ)*sqrt (k:ℝ))^2 = (m:ℝ)^2*k := by rw [mul_pow,Hk]
  have hR : ((2:ℝ)/5*(signedScale:ℝ))^2 ≤ ((m:ℝ)*sqrt (k:ℝ))^2 := by
    rw [ht]
    nlinarith only [hh]
  have hM := (sq_le_sq₀ (by positivity : 0≤(2:ℝ)/5*signedScale) hc).1 hR
  apply (poissonMode_integer_sqrt_cap hk).trans
  exact (div_le_div_iff₀ hsk hs).2 hM

theorem poissonMode_block_of_square_guard {u k m : ℕ} (hu : 0< u) (huk : u≤ k)
    (h : 4*signedScale^2 ≤ 25*u*m^2) :
    poissonMode k ≤ (m:ℝ)/(signedScale:ℝ) :=
  (poissonMode_antitone huk).trans (poissonMode_of_square_guard hu h)

/-- A count block gets one integer rounded cap and an exact integer multiplicity. -/
theorem signedGrid_sum_Icc {i j b : ℕ} {f : ℕ→ℝ}
    (hb : ∀ k ∈ Finset.Icc i j, f k ≤ (b:ℝ)/(signedScale:ℝ)) :
    ∑ k ∈ Finset.Icc i j, f k ≤ (((j+1-i)*b:ℕ):ℝ)/(signedScale:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ Finset.Icc i j, (b:ℝ)/(signedScale:ℝ) := Finset.sum_le_sum hb
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.cast_mul,mul_div_assoc]

theorem signedGrid_combine_caps {b : ℕ} {f : ℕ → ℝ} {s : Finset ℕ} {c : ℕ → ℕ}
    (hs : ∀ k ∈ s, f k ≤ (c k:ℝ)/(signedScale:ℝ))
    (hb : ∑ k ∈ s, c k ≤ b) :
    ∑ k ∈ s, f k ≤ (b:ℝ)/(signedScale:ℝ) := by
  have H := Finset.sum_le_sum hs
  rw [←Finset.sum_div,←Nat.cast_sum] at H
  exact H.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity))

#print axioms poissonMode_of_square_guard
#print axioms poissonMode_block_of_square_guard
#print axioms signedGrid_sum_Icc
#print axioms signedGrid_combine_caps
end AgrawalIV1

namespace AgrawalIV1
open Real

def signedFloor (n d : ℤ) : ℤ := n/d
def signedCeil (n d : ℤ) : ℤ := -signedFloor (-n) d

theorem signedFloor_le {n d : ℤ} (hd : 0< d) :
    (signedFloor n d:ℝ) ≤ (n:ℝ)/(d:ℝ) := by
  have hh := Int.ediv_mul_le n (show d≠0 by omega)
  have hr : (signedFloor n d:ℝ)*(d:ℝ) ≤ (n:ℝ) := by exact_mod_cast hh
  exact (le_div_iff₀ (by exact_mod_cast hd)).2 hr

theorem le_signedCeil {n d : ℤ} (hd : 0< d) :
    (n:ℝ)/(d:ℝ) ≤ (signedCeil n d:ℝ) := by
  have h := signedFloor_le (n:= -n) hd
  simp only [Int.cast_neg,neg_div] at h
  change (n:ℝ)/(d:ℝ) ≤ ((-signedFloor (-n) d:ℤ):ℝ)
  rw [Int.cast_neg]
  linarith only [h]

private theorem signed_toNat_cast {i : ℤ} (h : 0 ≤ i) : (i.toNat:ℝ) = (i:ℝ) := by
  have H := congrArg (fun z : ℤ => (z:ℝ)) (Int.toNat_of_nonneg h)
  rw [Int.cast_natCast] at H
  exact H

/-- Round the center and the nonnegative error separately, as in the
independent interval generator. -/
theorem signedDev_right_rounded {cn cd rn rd : ℤ} {D : ℝ}
    (hcd : 0< cd) (hrd : 0< rd) (hd : 0≤ D)
    (hl : (cn:ℝ)/(cd:ℝ) ≤ (signedGrid:ℝ)*D)
    (hu : (signedGrid:ℝ)*D ≤ (cn:ℝ)/(cd:ℝ)+(rn:ℝ)/(rd:ℝ)) :
    ((signedFloor cn cd).toNat:ℝ) ≤ (signedGrid:ℝ)*D ∧
    (signedGrid:ℝ)*D ≤ ((signedCeil cn cd +signedCeil rn rd).toNat:ℝ) := by
  have hL := (signedFloor_le (n:=cn) hcd).trans hl
  have hU := hu.trans (add_le_add (le_signedCeil (n:=cn) hcd) (le_signedCeil (n:=rn) hrd))
  have hn : 0≤(signedGrid:ℝ)*D := by positivity
  constructor
  · by_cases hx : 0≤ signedFloor cn cd
    · rw [signed_toNat_cast hx]; exact hL
    · have h0 : (signedFloor cn cd).toNat=0 := by omega
      simpa only [h0,Nat.cast_zero] using hn
  · have hk : 0≤ signedCeil cn cd+signedCeil rn rd := by
      exact_mod_cast (show 0≤((signedCeil cn cd+signedCeil rn rd:ℤ):ℝ) by push_cast; linarith only [hn,hU])
    rw [signed_toNat_cast hk,Int.cast_add]; exact hU

theorem signedDev_left_rounded {cn cd rn rd : ℤ} {D : ℝ}
    (hcd : 0< cd) (hrd : 0< rd) (hd : 0≤ D)
    (hl : (cn:ℝ)/(cd:ℝ)-(rn:ℝ)/(rd:ℝ) ≤ (signedGrid:ℝ)*D)
    (hu : (signedGrid:ℝ)*D ≤ (cn:ℝ)/(cd:ℝ)) :
    ((signedFloor cn cd-signedCeil rn rd).toNat:ℝ) ≤ (signedGrid:ℝ)*D ∧
    (signedGrid:ℝ)*D ≤ ((signedCeil cn cd).toNat:ℝ) := by
  have hL := (sub_le_sub (signedFloor_le (n:=cn) hcd) (le_signedCeil (n:=rn) hrd)).trans hl
  have hU := hu.trans (le_signedCeil (n:=cn) hcd)
  have hn : 0≤(signedGrid:ℝ)*D := by positivity
  constructor
  · by_cases hx : 0≤ signedFloor cn cd-signedCeil rn rd
    · rw [signed_toNat_cast hx,Int.cast_sub]; exact hL
    · have h0 : (signedFloor cn cd-signedCeil rn rd).toNat=0 := by omega
      simpa only [h0,Nat.cast_zero] using hn
  · have hk : 0≤ signedCeil cn cd := by exact_mod_cast hn.trans hU
    rw [signed_toNat_cast hk]; exact hU

#print axioms signedDev_right_rounded
#print axioms signedDev_left_rounded
end AgrawalIV1

namespace AgrawalIV1
open Real

def signedAtanhNumerator (d s : ℕ) := 15*d*s^4+5*d^3*s^2+3*d^5
def signedAtanhDenominator (s : ℕ) := 15*s^5
def signedRemNumerator (k d : ℕ) := 2*k*d^7*signedGrid
def signedRemDenominator (d s : ℕ) := 7*s^5*(s^2-d^2)

theorem signed_atanh_ratio {d s : ℕ} (hs : 0< s) :
    (signedAtanhNumerator d s:ℝ)/(signedAtanhDenominator s:ℝ) =
      atanh3 ((d:ℝ)/(s:ℝ)) := by
  have hS : 0<(s:ℝ) := by exact_mod_cast hs
  unfold signedAtanhNumerator signedAtanhDenominator
  push_cast
  unfold atanh3
  field_simp [hS.ne'] <;> ring

theorem signed_rem_ratio {k d s : ℕ} (hds : d< s) :
    (signedRemNumerator k d:ℝ)/(signedRemDenominator d s:ℝ) =
      (signedGrid:ℝ)*(2*(k:ℝ)*((d:ℝ)/(s:ℝ))^7/(7*(1-((d:ℝ)/(s:ℝ))^2))) := by
  have hs : 0<(s:ℝ) := by exact_mod_cast (show 0< s by omega)
  have hd : (d:ℝ)< s := by exact_mod_cast hds
  have H : (d:ℕ)^2 ≤ s^2 := Nat.pow_le_pow_left hds.le _
  have he : 0 < (s:ℝ)^2-(d:ℝ)^2 := sub_pos.mpr ((sq_lt_sq₀ (by positivity) hs.le).2 hd)
  have hq : 0 < 1-((d:ℝ)/(s:ℝ))^2 := by
    rw [div_pow,sub_pos]
    exact (div_lt_one (by positivity)).2 (by linarith only [he])
  unfold signedRemNumerator signedRemDenominator
  push_cast [Nat.cast_sub H]
  field_simp [hs.ne',he.ne',hq.ne'] <;> ring

#print axioms signed_atanh_ratio
#print axioms signed_rem_ratio
end AgrawalIV1

namespace AgrawalIV1
open Real

def signedCenterNumerator (k z x d s : ℕ) (σ : ℤ) : ℤ :=
  (σ*2*k*signedAtanhNumerator d s*1024 +
    ((z:ℤ)-(x:ℤ))*signedAtanhDenominator s)*signedGrid

def signedCenterDenominator (s : ℕ) : ℤ := 1024*signedAtanhDenominator s

theorem signed_center_ratio {k z x d s : ℕ} (σ : ℤ) (hs : 0< s) :
    (signedCenterNumerator k z x d s σ:ℝ)/(signedCenterDenominator s:ℝ) =
      (signedGrid:ℝ)*((σ:ℝ)*2*(k:ℝ)*atanh3 ((d:ℝ)/(s:ℝ))-((x:ℝ)-(z:ℝ))/1024) := by
  rw [←signed_atanh_ratio (d:=d) hs]
  have hS : 0<(s:ℝ) := by exact_mod_cast hs
  have hden : 0<(signedAtanhDenominator s:ℝ) := by
    unfold signedAtanhDenominator
    push_cast
    positivity
  unfold signedCenterNumerator signedCenterDenominator
  push_cast
  field_simp [hden.ne'] <;> ring

def signedPoissonRaw (k z : ℕ) : ℕ×ℕ :=
  if k=0 then (z*(signedGrid/1024),z*(signedGrid/1024)) else
  let x := k*1024
  if x=z then (0,0) else
  let d := max x z-min x z
  let s := x+z
  let σ : ℤ := if x< z then -1 else 1
  let cn := signedCenterNumerator k z x d s σ
  let cd := signedCenterDenominator s
  let rn : ℤ := signedRemNumerator k d
  let rd : ℤ := signedRemDenominator d s
  let cL := signedFloor cn cd
  let cU := signedCeil cn cd
  let rU := signedCeil rn rd
  if x< z then ((cL-rU).toNat,cU.toNat) else (cL.toNat,(cU+rU).toNat)

#print axioms signed_center_ratio
end AgrawalIV1

namespace AgrawalIV1
open Real

theorem signedPoissonRaw_sound {k z : ℕ} (hz : 0< z) :
    ((signedPoissonRaw k z).1:ℝ) ≤ (signedGrid:ℝ)*poissonDev (k:ℝ) ((z:ℝ)/1024) ∧
    (signedGrid:ℝ)*poissonDev (k:ℝ) ((z:ℝ)/1024) ≤ ((signedPoissonRaw k z).2:ℝ) := by
  let x := k*1024
  let s := x+z
  let q : ℝ := (z:ℝ)/1024
  have hzR : 0<(z:ℝ) := by exact_mod_cast hz
  have hq : 0< q := by dsimp [q]; positivity
  have hK : (x:ℝ)/1024 = (k:ℝ) := by simp [x,Nat.cast_mul]
  have hs : 0< s := by dsimp [s]; omega
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs
  have hp := poissonDev_nonneg (by positivity : 0≤(k:ℝ)) hq
  have hg : 0≤(signedGrid:ℝ) := by positivity
  have hC : 0< signedCenterDenominator s := by
    unfold signedCenterDenominator signedAtanhDenominator
    exact_mod_cast Nat.mul_pos (by decide : 0< 1024) (Nat.mul_pos (by decide : 0< 15) (Nat.pow_pos hs))
  by_cases hk : k=0
  · subst k
    norm_num [signedPoissonRaw,signedGrid,poissonDev,Nat.cast_mul]
    constructor <;> (apply le_of_eq; ring)
  by_cases hEq : x=z
  · have hEqR : q = (k:ℝ) := by simpa [q,←hEq] using hK
    have hkR : 0<(k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
    change ((signedPoissonRaw k z).1:ℝ) ≤ (signedGrid:ℝ)*poissonDev (k:ℝ) q ∧
      (signedGrid:ℝ)*poissonDev (k:ℝ) q ≤ ((signedPoissonRaw k z).2:ℝ)
    rw [hEqR]
    simp [signedPoissonRaw,hk,show k*1024=z from hEq,poissonDev,hkR.ne',div_self]
  by_cases hLt : x< z
  · let d := z-x
    have hds : d< s := by
      have hx : 0< x := Nat.mul_pos (Nat.pos_of_ne_zero hk) (by decide)
      dsimp [d,s]; omega
    have hD : (d:ℝ)=(z:ℝ)-(x:ℝ) := by dsimp [d]; exact Nat.cast_sub hLt.le
    have hS : (s:ℝ)=(x:ℝ)+(z:ℝ) := by simp [s]
    have hZ : (d:ℝ)/(s:ℝ)=(q-(k:ℝ))/(q+(k:ℝ)) := by
      rw [hD,hS,←hK]; dsimp [q]
      field_simp [show (x:ℝ)+(z:ℝ) ≠ 0 by positivity,
        show (z:ℝ)+(x:ℝ) ≠ 0 by positivity] <;> ring
    have hqk : (k:ℝ) ≤ q := by
      have H : (x:ℝ) ≤ (z:ℝ) := by exact_mod_cast hLt.le
      rw [←hK]; dsimp [q]; exact div_le_div_of_nonneg_right H (by norm_num)
    have hkR : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have H := poissonDev_rounded_left_bounds hkR hqk
    dsimp only at H
    have hr0 : 0< signedRemDenominator d s := by
      unfold signedRemDenominator
      exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hs)) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hds (by decide)))
    have hr : 0<(signedRemDenominator d s:ℤ) := by exact_mod_cast hr0
    have hL := mul_le_mul_of_nonneg_left H.1 hg
    have hU := mul_le_mul_of_nonneg_left H.2 hg
    have hcenter := signed_center_ratio (k:=k) (z:=z) (x:=x) (d:=d) (-1) hs
    have hrem := signed_rem_ratio (k:=k) hds
    have hdiff : ((x:ℝ)-(z:ℝ))/1024 = (k:ℝ)-q := by rw [sub_div,hK]
    have h₁ : (signedCenterNumerator k z x d s (-1):ℝ)/(signedCenterDenominator s:ℝ) -
        ((signedRemNumerator k d:ℕ):ℝ)/(signedRemDenominator d s:ℝ) ≤
        (signedGrid:ℝ)*poissonDev (k:ℝ) q := by
      rw [hcenter,hrem,hZ,hdiff]; push_cast; linarith only [hL]
    have h₂ : (signedGrid:ℝ)*poissonDev (k:ℝ) q ≤
        (signedCenterNumerator k z x d s (-1):ℝ)/(signedCenterDenominator s:ℝ) := by
      rw [hcenter,hZ,hdiff]; push_cast; linarith only [hU]
    have T := signedDev_left_rounded (rn:=(signedRemNumerator k d:ℤ)) hC hr hp (by simpa only [Int.cast_natCast] using h₁) h₂
    simpa [signedPoissonRaw,hk,x,hEq,hLt,d,s,max_eq_right hLt.le,min_eq_left hLt.le,q] using T
  · have hGt : z< x := by omega
    let d := x-z
    have hds : d< s := by dsimp [d,s]; omega
    have hD : (d:ℝ)=(x:ℝ)-(z:ℝ) := by dsimp [d]; exact Nat.cast_sub hGt.le
    have hS : (s:ℝ)=(x:ℝ)+(z:ℝ) := by simp [s]
    have hZ : (d:ℝ)/(s:ℝ)=((k:ℝ)-q)/((k:ℝ)+q) := by
      rw [hD,hS,←hK]; dsimp [q]
      field_simp [show (x:ℝ)+(z:ℝ) ≠ 0 by positivity] <;> ring
    have hqk : q ≤ (k:ℝ) := by
      have H : (z:ℝ) ≤ (x:ℝ) := by exact_mod_cast hGt.le
      rw [←hK]; dsimp [q]; exact div_le_div_of_nonneg_right H (by norm_num)
    have H := poissonDev_rounded_right_bounds hq hqk
    dsimp only at H
    have hr0 : 0< signedRemDenominator d s := by
      unfold signedRemDenominator
      exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hs)) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hds (by decide)))
    have hr : 0<(signedRemDenominator d s:ℤ) := by exact_mod_cast hr0
    have hL := mul_le_mul_of_nonneg_left H.1 hg
    have hU := mul_le_mul_of_nonneg_left H.2 hg
    have hcenter := signed_center_ratio (k:=k) (z:=z) (x:=x) (d:=d) 1 hs
    have hrem := signed_rem_ratio (k:=k) hds
    have hdiff : ((x:ℝ)-(z:ℝ))/1024 = (k:ℝ)-q := by rw [sub_div,hK]
    have h₁ : (signedCenterNumerator k z x d s 1:ℝ)/(signedCenterDenominator s:ℝ) ≤
        (signedGrid:ℝ)*poissonDev (k:ℝ) q := by
      rw [hcenter,hZ,hdiff]; push_cast; linarith only [hL]
    have h₂ : (signedGrid:ℝ)*poissonDev (k:ℝ) q ≤
        (signedCenterNumerator k z x d s 1:ℝ)/(signedCenterDenominator s:ℝ) +
        ((signedRemNumerator k d:ℕ):ℝ)/(signedRemDenominator d s:ℝ) := by
      rw [hcenter,hrem,hZ,hdiff]; push_cast; linarith only [hU]
    have T := signedDev_right_rounded (rn:=(signedRemNumerator k d:ℤ)) hC hr hp h₁ (by simpa only [Int.cast_natCast] using h₂)
    simpa [signedPoissonRaw,hk,x,hEq,hLt,d,s,max_eq_left hGt.le,min_eq_right hGt.le,q] using T

#print axioms signedPoissonRaw_sound
end AgrawalIV1

namespace AgrawalIV1
theorem signedPoissonRaw_regression :
  signedPoissonRaw 0 16 = (67108864,67108864) ∧
  signedPoissonRaw 1 1024 = (0,0) ∧
  signedPoissonRaw 1 32 = (7538984749,14278738123) ∧
  signedPoissonRaw 1 16 = (8174278798,24447327140) ∧
  signedPoissonRaw 1 2048 = (1317906043,1318537286) ∧
  signedPoissonRaw 65536 16 = (581714213671761,84328313358674778935) := by decide +kernel
#print axioms signedPoissonRaw_regression
end AgrawalIV1

namespace AgrawalIV1
open Real

/-- Upper deviance endpoint saturation at 2^63 is safe. In that case
we discard the baseline altogether, exactly as in the directed checker. -/
theorem signedGridBlock_clipped_sound {D M : ℝ} {m dlo dhi r s : ℕ}
    (hs : 0 < s) (hrs : r ≤ s) (h8 : s ≤ 8*(s-r)) (hD : 0 ≤ D)
    (hm₀ : 0 ≤ M) (hm : M ≤ (m:ℝ)/(signedScale:ℝ))
    (hlo : (dlo:ℝ) ≤ (signedGrid:ℝ)*D) (hhi : (signedGrid:ℝ)*D ≤ dhi) :
    M*(exp (-((r:ℝ)/(s:ℝ))*D)-exp (-D)) ≤
      (signedGridBlock m (signedUpperIndex (min (2^63) dlo) r s)
        (signedScaledLowerIndex (min (2^63) dhi) (s-r) s):ℝ)/(signedScale:ℝ) := by
  let u := signedUpperIndex (min (2^63) dlo) r s
  let l := signedScaledLowerIndex (min (2^63) dhi) (s-r) s
  let a : ℝ := (r:ℝ)/(s:ℝ)
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have ha : a ≤ 1 := (div_le_one hsR).2 (by exact_mod_cast hrs)
  have he : ((s-r:ℕ):ℝ)/(s:ℝ) = 1-a := by
    rw [Nat.cast_sub hrs,sub_div,div_self hsR.ne']
  have lo : ((min (2^63) dlo:ℕ):ℝ) ≤ (signedGrid:ℝ)*D := by
    exact (show ((min (2^63) dlo:ℕ):ℝ) ≤ (dlo:ℝ) by
      exact_mod_cast min_le_right (2^63) dlo).trans hlo
  have hU := signedExpUpper_sound (signedUpperIndex_sound (r:=r) hs lo)
  rw [show -(a*D) = -a*D by ring] at hU
  have hL := signedExpLower_clipped_sound (r:=s-r) hs hhi (signedLowerIndex_sentinel hs h8)
  change (signedExpLower l:ℝ)/(signedScale:ℝ) ≤ exp (-(((s-r:ℕ):ℝ)/(s:ℝ))*D) at hL
  rw [he] at hL
  have hF : 0 < (signedScale:ℝ) := by norm_num [signedScale]
  have h2 : 1-exp (-(1-a)*D) ≤
      ((signedScale-signedExpLower l:ℕ):ℝ)/(signedScale:ℝ) := by
    rw [Nat.cast_sub (signed_lower_grid_le_scale l),sub_div,div_self hF.ne']
    linarith only [hL]
  have hN : 0 ≤ 1-exp (-(1-a)*D) := by
    rw [sub_nonneg,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hD
  have hW := (mul_le_mul hU h2 hN (show 0≤(signedExpUpper u:ℝ)/(signedScale:ℝ) by positivity)).trans
    (signedRoundUpper_sound (signedExpUpper u) (signedScale-signedExpLower l))
  rw [signed_factorization]
  let b := signedRoundUpper (signedExpUpper u) (signedScale-signedExpLower l)
  have hh := (mul_le_mul_of_nonneg_left hW hm₀).trans
    (mul_le_mul_of_nonneg_right hm (show 0≤(b:ℝ)/(signedScale:ℝ) by positivity))
  exact hh.trans (signedRoundUpper_sound m b)

#print axioms signedGridBlock_clipped_sound
end AgrawalIV1
