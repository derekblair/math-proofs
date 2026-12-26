
namespace AgrawalIV1
open Real

def signedScale : ℕ := 2^56
def signedStepLower : ℕ := 71987259642303829
def signedStepUpper : ℕ := 71987259642306560

theorem signed_steps_sound :
    (signedStepLower:ℝ)/(signedScale:ℝ) ≤ exp (-(1/1024:ℝ)) ∧
    exp (-(1/1024:ℝ)) ≤ (signedStepUpper:ℝ)/(signedScale:ℝ) := by
  have h := expNegReduced_sound (q:=1/1024) (by norm_num) (d:=1) (N:=8)
    (by decide) (by norm_num) (by decide)
  have hL : (signedStepLower:ℚ)/(signedScale:ℚ) ≤ (expNegReduced (1/1024) 1 8).1 := by
    norm_num [expNegReduced,expPoly,Finset.sum_range_succ,signedScale,signedStepLower,Nat.factorial]
  have hU : (expNegReduced (1/1024) 1 8).2 ≤ (signedStepUpper:ℚ)/(signedScale:ℚ) := by
    norm_num [expNegReduced,expPoly,Finset.sum_range_succ,signedScale,signedStepUpper,Nat.factorial]
  have L : (((signedStepLower:ℚ)/(signedScale:ℚ):ℚ):ℝ) ≤
      ((expNegReduced (1/1024) 1 8).1:ℝ) := Rat.cast_le.mpr hL
  have U : ((expNegReduced (1/1024) 1 8).2:ℝ) ≤
      (((signedStepUpper:ℚ)/(signedScale:ℚ):ℚ):ℝ) := Rat.cast_le.mpr hU
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_one, Rat.cast_ofNat] at L U h
  exact ⟨L.trans h.1,h.2.trans U⟩

/-- Directed lower lattice recurrence, with one downward quotient rounding per step. -/
def signedFixedLower (s b : ℕ) : ℕ → ℕ
  | 0 => s
  | j+1 => signedFixedLower s b j * b / s

theorem signedFixedLower_sound {s b : ℕ} (hs : 0 < s) {δ : ℝ}
    (hb : (b:ℝ)/(s:ℝ) ≤ exp (-δ)) (j : ℕ) :
    ((signedFixedLower s b j:ℕ):ℝ)/(s:ℝ) ≤ exp (-(j:ℝ)*δ) := by
  have hr : 0 < (s:ℝ) := by exact_mod_cast hs
  induction j with
  | zero => simp [signedFixedLower,hr.ne']
  | succ j ih =>
    have hn : signedFixedLower s b (j+1)*s ≤ signedFixedLower s b j*b := by
      simp only [signedFixedLower]
      exact Nat.div_mul_le_self _ _
    have hc : ((signedFixedLower s b (j+1):ℕ):ℝ)*(s:ℝ) ≤
        ((signedFixedLower s b j:ℕ):ℝ)*(b:ℝ) := by exact_mod_cast hn
    have hd : ((signedFixedLower s b (j+1):ℕ):ℝ)/(s:ℝ) ≤
        (((signedFixedLower s b j:ℕ):ℝ)/(s:ℝ))*((b:ℝ)/(s:ℝ)) := by
      rw [div_mul_div_comm,div_le_div_iff₀ hr (mul_pos hr hr)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hr.le
    rw [Nat.cast_succ, show -(↑j+1)*δ=-(j:ℝ)*δ + -δ by ring, exp_add]
    exact hd.trans (mul_le_mul ih hb (by positivity) (exp_pos _).le)

theorem signed_lattice_sound (j : ℕ) :
    ((signedFixedLower signedScale signedStepLower j:ℕ):ℝ)/(signedScale:ℝ)
      ≤ exp (-(j:ℝ)/1024) ∧
    exp (-(j:ℝ)/1024) ≤
      ((expFixedUpper signedScale signedStepUpper j:ℕ):ℝ)/(signedScale:ℝ) := by
  constructor
  · simpa only [div_eq_mul_inv,one_mul] using
      signedFixedLower_sound (by decide) signed_steps_sound.1 j
  · simpa only [div_eq_mul_inv,one_mul] using
      expFixedUpper_sound (by decide) signed_steps_sound.2 j

#print axioms signed_steps_sound
#print axioms signedFixedLower_sound
#print axioms signed_lattice_sound
end AgrawalIV1

namespace AgrawalIV1
open Real

def signedExpUpper (j : ℕ) : ℕ := expFixedUpper signedScale signedStepUpper (min 32768 j)
def signedExpLower (j : ℕ) : ℕ :=
  if j ≤ 32768 then signedFixedLower signedScale signedStepLower j else 0

theorem signedExpUpper_sound {j : ℕ} {x : ℝ} (h : (j:ℝ)/1024 ≤ x) :
    exp (-x) ≤ (signedExpUpper j:ℝ)/(signedScale:ℝ) := by
  have hj : ((min 32768 j:ℕ):ℝ) ≤ (j:ℝ) := by exact_mod_cast min_le_right 32768 j
  have hx : exp (-x) ≤ exp (-((min 32768 j:ℕ):ℝ)/1024) := by
    apply exp_le_exp.mpr
    linarith
  exact hx.trans (signed_lattice_sound _).2

theorem signedExpLower_sound {j : ℕ} {x : ℝ} (h : x ≤ (j:ℝ)/1024) :
    (signedExpLower j:ℝ)/(signedScale:ℝ) ≤ exp (-x) := by
  unfold signedExpLower
  split
  · exact (signed_lattice_sound j).1.trans (exp_le_exp.mpr (by linarith))
  · simpa only [Nat.cast_zero,zero_div] using (exp_pos (-x)).le

/-- After multiplying by a nonnegative mode bound, subtracting the lower
baseline from the upper tilted weight is safe for nonnegative signed excess. -/
theorem signed_weight_from_indices {D a : ℝ} {u l : ℕ}
    (hu : (u:ℝ)/1024 ≤ a*D) (hl : D ≤ (l:ℝ)/1024) :
    exp (-a*D)-exp (-D) ≤
      ((signedExpUpper u:ℝ)-(signedExpLower l:ℝ))/(signedScale:ℝ) := by
  have hU := signedExpUpper_sound hu
  have hL := signedExpLower_sound hl
  rw [sub_div]
  have he : -(a*D) = -a*D := by ring
  rw [he] at hU
  linarith only [hU,hL]

#print axioms signedExpUpper_sound
#print axioms signedExpLower_sound
#print axioms signed_weight_from_indices
end AgrawalIV1

namespace AgrawalIV1
def signedGrid : ℕ := 2^32

def signedUpperIndex (d r s : ℕ) := (d*r*1024)/(signedGrid*s)
def signedLowerIndex (d : ℕ) := ceilDivNat (d*1024) signedGrid

theorem signedUpperIndex_sound {d r s : ℕ} {D : ℝ} (hs : 0<s)
    (hd : (d:ℝ) ≤ (signedGrid:ℝ)*D) :
    (signedUpperIndex d r s:ℝ)/1024 ≤ ((r:ℝ)/(s:ℝ))*D := by
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs
  have hF : 0<(signedGrid:ℝ) := by norm_num [signedGrid]
  have hn : signedUpperIndex d r s*(signedGrid*s) ≤ d*r*1024 := Nat.div_mul_le_self _ _
  have hr : (signedUpperIndex d r s:ℝ)*((signedGrid:ℝ)*(s:ℝ)) ≤
      (d:ℝ)*(r:ℝ)*1024 := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hsR]
  have hh := mul_le_mul_of_nonneg_right hd (show 0≤(r:ℝ)*1024 by positivity)
  apply (mul_le_mul_iff_of_pos_right hF).mp
  linarith only [show (signedUpperIndex d r s:ℝ)*(signedGrid*s) ≤ d*r*1024 from hr,
    show (d:ℝ)*(r*1024) ≤ signedGrid*D*(r*1024) from hh]

theorem signedLowerIndex_sound {d : ℕ} {D : ℝ}
    (hd : (signedGrid:ℝ)*D ≤ d) :
    D ≤ (signedLowerIndex d:ℝ)/1024 := by
  have hF : 0<(signedGrid:ℝ) := by norm_num [signedGrid]
  have h := le_ceilDivNat_mul (d*1024) signedGrid (by decide)
  have hr : (d:ℝ)*1024 ≤ (signedLowerIndex d:ℝ)*(signedGrid:ℝ) := by exact_mod_cast h
  rw [le_div_iff₀ (by norm_num)]
  apply (mul_le_mul_iff_of_pos_right hF).mp
  have he := mul_le_mul_of_nonneg_right hd (show 0≤(1024:ℝ) by norm_num)
  linarith only [hr,he]

#print axioms signedUpperIndex_sound
#print axioms signedLowerIndex_sound
end AgrawalIV1

namespace AgrawalIV1
open Real

def signedScaledLowerIndex (d r s : ℕ) := ceilDivNat (d*r*1024) (signedGrid*s)

theorem signedScaledLowerIndex_sound {d r s : ℕ} {D : ℝ} (hs : 0<s)
    (hd : (signedGrid:ℝ)*D ≤ d) :
    ((r:ℝ)/(s:ℝ))*D ≤ (signedScaledLowerIndex d r s:ℝ)/1024 := by
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs
  have hF : 0<(signedGrid:ℝ) := by norm_num [signedGrid]
  have hf : 0<signedGrid*s := Nat.mul_pos (by decide) hs
  have H := le_ceilDivNat_mul (d*r*1024) (signedGrid*s) hf
  have hr : (d:ℝ)*(r:ℝ)*1024 ≤
    (signedScaledLowerIndex d r s:ℝ)*((signedGrid:ℝ)*(s:ℝ)) := by exact_mod_cast H
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hsR (by norm_num)]
  apply (mul_le_mul_iff_of_pos_right hF).mp
  have h₂ := mul_le_mul_of_nonneg_right hd (show 0≤(r:ℝ)*1024 by positivity)
  linarith only [hr,h₂]

theorem signed_factorization {a z : ℝ} :
    exp (-a*z)-exp (-z) = exp (-a*z)*(1-exp (-(1-a)*z)) := by
  rw [mul_sub,mul_one,←exp_add]
  congr 2
  ring

theorem signed_lower_grid_le_scale (j : ℕ) : signedExpLower j ≤ signedScale := by
  unfold signedExpLower
  split
  · rename_i hj
    have hb := signedExpLower_sound (j:=j) (x:=(j:ℝ)/1024) le_rfl
    have he : exp (-((j:ℝ)/1024)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h := hb.trans he
    unfold signedExpLower at h
    rw [if_pos hj,div_le_one (by norm_num [signedScale] : 0 < (signedScale:ℝ))] at h
    exact_mod_cast h
  · exact Nat.zero_le _

theorem signed_factorized_grid_terms {a dloR dhiR : ℝ} {u l : ℕ}
    (ha₀ : 0≤a) (ha₁ : a≤1) (hD : 0≤dhiR)
    (hu : (u:ℝ)/1024 ≤ a*dloR) (hl : (1-a)*dhiR ≤ (l:ℝ)/1024) :
    exp (-a*dloR)*(1-exp (-(1-a)*dhiR)) ≤
      ((signedExpUpper u:ℝ)/(signedScale:ℝ))*
        (((signedScale-signedExpLower l:ℕ):ℝ)/(signedScale:ℝ)) := by
  have hu' := signedExpUpper_sound hu
  have hl' := signedExpLower_sound hl
  rw [Nat.cast_sub (signed_lower_grid_le_scale l),sub_div,
    div_self (by norm_num [signedScale] : (signedScale:ℝ) ≠ 0)]
  have hnon : 0 ≤ 1-exp (-(1-a)*dhiR) := by
    rw [sub_nonneg,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hD
  rw [show -(a*dloR) = -a*dloR by ring] at hu'
  rw [show -((1-a)*dhiR) = -(1-a)*dhiR by ring] at hl'
  exact mul_le_mul hu' (sub_le_sub_left hl' 1) hnon (by positivity)

#print axioms signedScaledLowerIndex_sound
#print axioms signed_factorized_grid_terms
end AgrawalIV1

namespace AgrawalIV1
open Real

def signedRoundUpper (m t : ℕ) := ceilDivNat (m*t) signedScale

theorem signedRoundUpper_sound (m t : ℕ) :
    (m:ℝ)/(signedScale:ℝ)*((t:ℝ)/(signedScale:ℝ)) ≤
      (signedRoundUpper m t:ℝ)/(signedScale:ℝ) := by
  apply roundedProduct_sound
  decide

def signedGridBlock (m u l : ℕ) : ℕ :=
    signedRoundUpper m (signedRoundUpper (signedExpUpper u) (signedScale-signedExpLower l))

theorem signedGridBlock_sound {a D d0 d1 M : ℝ} {m u l : ℕ}
    (ha₀ : 0≤a) (ha₁ : a≤1) (hd : 0≤D) (hlo : d0≤D) (hhi : D≤d1)
    (hm₀ : 0≤M) (hm : M ≤ (m:ℝ)/(signedScale:ℝ))
    (hu : (u:ℝ)/1024 ≤ a*d0) (hl : (1-a)*d1 ≤ (l:ℝ)/1024) :
    M*(exp (-a*D)-exp (-D)) ≤ (signedGridBlock m u l:ℝ)/(signedScale:ℝ) := by
  have h1 : exp (-a*D) ≤ exp (-a*d0) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hlo (neg_nonpos.mpr ha₀)
  have h2 : exp (-(1-a)*d1) ≤ exp (-(1-a)*D) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hhi (by linarith)
  have h3 : 0≤1-exp (-(1-a)*D) := by
    rw [sub_nonneg,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hd
  rw [signed_factorization]
  have h4 := mul_le_mul h1 (sub_le_sub_left h2 1) h3 (exp_pos _).le
  have h5 := signed_factorized_grid_terms ha₀ ha₁ (hd.trans hhi) hu hl
  let w := signedRoundUpper (signedExpUpper u) (signedScale-signedExpLower l)
  have hW : exp (-a*D)*(1-exp (-(1-a)*D)) ≤ (w:ℝ)/(signedScale:ℝ) :=
    h4.trans (h5.trans (signedRoundUpper_sound _ _))
  have h6 := mul_le_mul_of_nonneg_left hW hm₀
  have h7 := mul_le_mul_of_nonneg_right hm (show 0≤(w:ℝ)/(signedScale:ℝ) by positivity)
  exact h6.trans (h7.trans (signedRoundUpper_sound _ _))

#print axioms signedGridBlock_sound
end AgrawalIV1

namespace AgrawalIV1
open Real

/-- The cap on the raw upper deviance integer may lose a real upper
bound, but then the lower exponential grid is already zero. -/
theorem signedExpLower_clipped_sound {d r s J : ℕ} {D : ℝ}
    (hs : 0<s) (hD : (signedGrid:ℝ)*D ≤ d)
    (hJ : 32768 < signedScaledLowerIndex J r s) :
    (signedExpLower (signedScaledLowerIndex (min J d) r s):ℝ)/(signedScale:ℝ)
      ≤ exp (-((r:ℝ)/(s:ℝ))*D) := by
  by_cases h : d≤J
  · rw [min_eq_right h]
    have hx := signedScaledLowerIndex_sound (r:=r) hs hD
    simpa only [neg_mul] using signedExpLower_sound hx
  · have h' : J≤d := by omega
    rw [min_eq_left h',signedExpLower,if_neg (not_le.mpr hJ),Nat.cast_zero,zero_div]
    exact (exp_pos _).le

theorem signedLowerIndex_sentinel {r s : ℕ} (hs : 0<s) (hrs : s≤8*r) :
    32768 < signedScaledLowerIndex (2^63) r s := by
  have hf : 0<signedGrid*s := Nat.mul_pos (by decide) hs
  have h := le_ceilDivNat_mul (2^63*r*1024) (signedGrid*s) hf
  change 2^63*r*1024 ≤ signedScaledLowerIndex (2^63) r s*(signedGrid*s) at h
  by_contra! hh
  have hm := Nat.mul_le_mul_right (signedGrid*s) hh
  have H := h.trans hm
  have Hs := Nat.mul_le_mul_left (2^32*32768) hrs
  have hr : 0<r := by omega
  norm_num [signedGrid] at H Hs
  omega

#print axioms signedExpLower_clipped_sound
#print axioms signedLowerIndex_sentinel
end AgrawalIV1

namespace AgrawalIV1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
theorem signed_grid_block_regression :
  signedGridBlock 72057594037927936 0 0 = 0 ∧
  signedGridBlock 72057594037927936 128 896 = 37082096120239259 ∧
  signedGridBlock 36028797018963968 45 350 = 9982156182142633 := by
  decide +kernel
#print axioms signed_grid_block_regression
end AgrawalIV1

namespace AgrawalIV1
open Real

def signedBinaryLower (s b k : ℕ) : ℕ → ℕ
  | 0 => s
  | fuel+1 =>
    let q := signedBinaryLower s b (k/2) fuel
    let v := q*q/s
    if k%2=0 then v else v*b/s

private theorem signedRoundedProductLower (u v s : ℕ) (hs : 0 < s) :
    (((u*v/s:ℕ):ℝ)/(s:ℝ)) ≤ ((u:ℝ)/(s:ℝ))*((v:ℝ)/(s:ℝ)) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hn := Nat.div_mul_le_self (u*v) s
  have h : ((u*v/s:ℕ):ℝ)*(s:ℝ) ≤ (u:ℝ)*(v:ℝ) := by exact_mod_cast hn
  rw [div_mul_div_comm,div_le_div_iff₀ hs' (mul_pos hs' hs')]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h hs'.le

theorem signedBinaryLower_sound (s b k fuel : ℕ) (hs : 0 < s) (hk : k < 2^fuel)
    {δ : ℝ} (hb : (b:ℝ)/(s:ℝ) ≤ exp (-δ)) :
    (signedBinaryLower s b k fuel:ℝ)/(s:ℝ) ≤ exp (-(k:ℝ)*δ) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  induction fuel generalizing k with
  | zero =>
    have hz : k=0 := by simpa using hk
    subst k
    simp [signedBinaryLower,hs'.ne']
  | succ fuel ih =>
    have hq : k/2 < 2^fuel := by rw [pow_succ] at hk; omega
    let t := signedBinaryLower s b (k/2) fuel
    let v := t*t/s
    have h := ih (k/2) hq
    have h₂ : (v:ℝ)/(s:ℝ) ≤ exp (-((k/2:ℕ):ℝ)*δ)*exp (-((k/2:ℕ):ℝ)*δ) :=
      (signedRoundedProductLower t t s hs).trans (mul_le_mul h h (by positivity) (exp_pos _).le)
    rw [signedBinaryLower]
    change ((if k%2=0 then v else v*b/s : ℕ):ℝ)/(s:ℝ) ≤ exp (-(k:ℝ)*δ)
    split_ifs with hEven
    · have hc : (k:ℝ)=2*((k/2:ℕ):ℝ) := by exact_mod_cast (show k=2*(k/2) by omega)
      rw [hc,show -(2*((k/2:ℕ):ℝ))*δ=
          -((k/2:ℕ):ℝ)*δ + -((k/2:ℕ):ℝ)*δ by ring,exp_add]
      exact h₂
    · have hc : (k:ℝ)=2*((k/2:ℕ):ℝ)+1 := by
        exact_mod_cast (show k=2*(k/2)+1 by omega)
      rw [hc,show -(2*((k/2:ℕ):ℝ)+1)*δ=
          (-((k/2:ℕ):ℝ)*δ + -((k/2:ℕ):ℝ)*δ)+ -δ by ring,exp_add,exp_add]
      exact (signedRoundedProductLower v b s hs).trans
        (mul_le_mul h₂ hb (by positivity) (by positivity))

#print axioms signedBinaryLower_sound
end AgrawalIV1
