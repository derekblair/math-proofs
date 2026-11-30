namespace AgrawalIV1
open Real

def poissonRightNum (s d : ℕ) : ℕ :=
  15*d^2*s^4+5*(s+d)*d^3*s^2+3*(s+d)*d^5
def poissonLeftPos (s d : ℕ) : ℕ :=
  105*d^2*s^4*(s+d)
def poissonLeftNeg (s d : ℕ) : ℕ :=
  35*(s-d)*d^3*s^2*(s+d)+21*(s-d)*d^5*(s+d)+15*d^7

def poissonQuickIntDev (k z : ℕ) : ℕ :=
  if k=0 then z*2^30 else
    let x := 1024*k
    let s := x+z
    if z ≤ x then
      let d := x-z
      2^30*poissonRightNum s d/(15*s^5)
    else
      let d := z-x
      2^30*(poissonLeftPos s d-poissonLeftNeg s d)/(105*s^5*(s+d))

private theorem natDiv_scaled_le {m n : ℕ} (hn : 0 < n) :
    ((m/n:ℕ):ℝ) ≤ (m:ℝ)/(n:ℝ) := by
  have hR : (0:ℝ) < n := by exact_mod_cast hn
  exact (le_div_iff₀ hR).2 (by exact_mod_cast Nat.div_mul_le_self m n)

private theorem poisson_grid_scaling {k z : ℕ} (hz : 0 < z) :
    poissonDev (1024*(k:ℝ)) (z:ℝ) = 1024*poissonDev (k:ℝ) ((z:ℝ)/1024) := by
  have hzr : 0 < (z:ℝ) := by exact_mod_cast hz
  unfold poissonDev
  have e : 1024*(k:ℝ)/(z:ℝ)=(k:ℝ)/((z:ℝ)/1024) := by field_simp [hzr.ne']
  rw [e]
  ring

private theorem rightPoly_id {s d : ℝ} (hs : 0 < s) :
    (15*d^2*s^4+5*(s+d)*d^3*s^2+3*(s+d)*d^5)/(15*s^5) =
      s*((1+d/s)*atanh3 (d/s)-d/s) := by
  unfold atanh3
  field_simp [hs.ne']
  ring

private theorem leftPoly_id {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    (105*d^2*s^4*(s+d)-(35*(s-d)*d^3*s^2*(s+d)+21*(s-d)*d^5*(s+d)+15*d^7))/
        (105*s^5*(s+d)) =
      s*(d/s-(1-d/s)*atanh3 (d/s)-(d/s)^7/(7*(1+d/s))) := by
  have hp : 0 < s+d := add_pos_of_pos_of_nonneg hs hd
  have he : 1+d/s=(s+d)/s := by field_simp [hs.ne']
  unfold atanh3
  rw [he]
  field_simp [hs.ne',hp.ne']
  ring

theorem poissonQuickIntDev_sound (k z : ℕ) (hz : 0 < z) :
    (poissonQuickIntDev k z:ℝ) ≤ (2:ℝ)^40*poissonDev (k:ℝ) ((z:ℝ)/1024) := by
  have hzR : 0 < (z:ℝ) := by exact_mod_cast hz
  have hzQ : 0 < (z:ℝ)/1024 := by positivity
  unfold poissonQuickIntDev
  by_cases hk : k=0
  · subst k
    norm_num [poissonDev] <;> ring_nf <;> exact le_rfl
  · rw [if_neg hk]
    dsimp only
    split_ifs with hzg
    · let x := 1024*k
      let s := x+z
      let d := x-z
      have hxR : (x:ℝ)=1024*(k:ℝ) := by dsimp [x]; push_cast; rfl
      have hzr : (z:ℝ) ≤ x := by exact_mod_cast hzg
      have hsR : 0 < (s:ℝ) := by dsimp [s]; push_cast; positivity
      have hs : 0 < s := by exact_mod_cast hsR
      have hD := natDiv_scaled_le (m:=2^30*poissonRightNum s d) (n:=15*s^5) (by positivity)
      refine hD.trans ?_
      have h : ((poissonRightNum s d:ℝ)/(15*(s:ℝ)^5)) ≤ poissonDev (x:ℝ) (z:ℝ) := by
        unfold poissonRightNum
        push_cast
        rw [rightPoly_id hsR]
        have hd : (d:ℝ)=(x:ℝ)-(z:ℝ) := by dsimp [d]; rw [Nat.cast_sub hzg]
        rw [hd]
        simpa [s] using poissonDev_atanh_right hzR hzr
      have H := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^30 by positivity)
      rw [hxR,poisson_grid_scaling hz] at H
      push_cast
      convert H using 1 <;> ring
    · let x := 1024*k
      let s := x+z
      let d := z-x
      have hkR : 0 < (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
      have hxR : (x:ℝ)=1024*(k:ℝ) := by dsimp [x]; push_cast; rfl
      have hzx : x ≤ z := (lt_of_not_ge hzg).le
      have hzr : (x:ℝ) ≤ z := by exact_mod_cast hzx
      have hsR : 0 < (s:ℝ) := by dsimp [s]; push_cast; positivity
      have hs : 0 < s := by exact_mod_cast hsR
      have hd : d ≤ s := (Nat.sub_le _ _).trans (Nat.le_add_left _ _)
      by_cases hpn : poissonLeftNeg s d ≤ poissonLeftPos s d
      · have hD := natDiv_scaled_le (m:=2^30*(poissonLeftPos s d-poissonLeftNeg s d))
          (n:=105*s^5*(s+d)) (by positivity)
        refine hD.trans ?_
        have h : ((poissonLeftPos s d-poissonLeftNeg s d:ℕ):ℝ)/(105*(s:ℝ)^5*((s:ℝ)+(d:ℝ)))
            ≤ poissonDev (x:ℝ) (z:ℝ) := by
          rw [Nat.cast_sub hpn]
          unfold poissonLeftPos poissonLeftNeg
          push_cast [Nat.cast_sub hd]
          rw [leftPoly_id hsR (by positivity)]
          have he : (d:ℝ)=(z:ℝ)-(x:ℝ) := by dsimp [d]; rw [Nat.cast_sub hzx]
          rw [he]
          simpa [s] using poissonDev_atanh_left (by rw [hxR]; positivity) hzr
        have H := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^30 by positivity)
        rw [hxR,poisson_grid_scaling hz] at H
        push_cast
        convert H using 1 <;> ring
      · have he : poissonLeftPos s d-poissonLeftNeg s d=0 :=
          Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge hpn))
        change ((2^30*(poissonLeftPos s d-poissonLeftNeg s d)/(105*s^5*(s+d)):ℕ):ℝ) ≤ _
        simp only [he,mul_zero,Nat.zero_div,Nat.cast_zero]
        exact mul_nonneg (by positivity) (poissonDev_nonneg (by positivity) hzQ)

#print axioms poissonQuickIntDev_sound
end AgrawalIV1
