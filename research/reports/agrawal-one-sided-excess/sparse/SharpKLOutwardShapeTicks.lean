import SharpKLOutwardShape48

namespace SharpKL
open Real Set SharpKL.Cover

def shapeLower18 (P Q K D : ℕ) : ℕ :=
    roundScoreLo18 (((outwardShapeNum48 P Q K D).1.toNat/(outwardShapeDen P D)):Int)

def shapeUpper18 (P Q K D : ℕ) : ℕ :=
    roundScoreHi18 ((ceilDiv (outwardShapeNum48 P Q K D).2.toNat (outwardShapeDen P D)):Int)

theorem outwardShapeTicks18_sound {P Q K D : ℕ}
    (hp : P<Q) (hK : K≤D) (hD : 0<D) (hSize : Q*D≤2^129) (hQSize : Q≤2^129) :
    (shapeLower18 P Q K D:ℝ)/2^18 ≤ outwardShapeClosed ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ)) ∧
    outwardShapeClosed ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ)) ≤ (shapeUpper18 P Q K D:ℝ)/2^18 := by
  let z := outwardShapeClosed ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ))
  let B := outwardShapeDen P D
  let R := outwardShapeNum48 P Q K D
  have hB : 0<B := by
    by_cases h : P=0
    · simp [B,outwardShapeDen,h,hD]
    · simp [B,outwardShapeDen,h,Nat.pos_of_ne_zero h,hD]
  have hBR : (0:ℝ)<B := by exact_mod_cast hB
  have hQR : (0:ℝ)<Q := by exact_mod_cast (Nat.zero_lt_of_lt hp)
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hz : 0≤z := outwardShapeClosed_nonneg (by positivity)
    ((div_lt_one hQR).2 (by exact_mod_cast hp))
    ⟨by positivity,(div_le_one hDR).2 (by exact_mod_cast hK)⟩
  have hs := outwardShapeNum48_sound hp hK hD hSize hQSize
  change (R.1:ℝ) ≤ (logScale48:ℝ)*(B:ℝ)*z ∧
    (logScale48:ℝ)*(B:ℝ)*z ≤ (R.2:ℝ) at hs
  have hm : (logScale48:ℝ)*(B:ℝ)*z=((logScale48:ℝ)*z)*(B:ℝ) := by ring
  rw [hm] at hs
  have hL : (R.1.toNat:ℝ) ≤ ((logScale48:ℝ)*z)*(B:ℝ) := by
    by_cases h : 0≤R.1
    · have he : (R.1.toNat:ℝ)=(R.1:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
      exact he.le.trans hs.1
    · rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
      positivity
  have hU : ((logScale48:ℝ)*z)*(B:ℝ) ≤ (R.2.toNat:ℝ) := by
    have h : 0≤R.2 := by exact_mod_cast (show (0:ℝ)≤(R.2:ℝ) from le_trans (by positivity) hs.2)
    have he : (R.2.toNat:ℝ)=(R.2:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    exact hs.2.trans he.ge
  have hLl : ((R.1.toNat/B:ℕ):ℝ)≤(logScale48:ℝ)*z := by
    apply le_of_mul_le_mul_right _ hBR
    exact (by exact_mod_cast Nat.div_mul_le_self R.1.toNat B :
      ((R.1.toNat/B:ℕ):ℝ)*(B:ℝ)≤(R.1.toNat:ℝ)).trans hL
  have hUr : (logScale48:ℝ)*z≤(ceilDiv R.2.toNat B:ℝ) := by
    apply le_of_mul_le_mul_right _ hBR
    exact hU.trans (by exact_mod_cast le_ceilDiv_mul R.2.toNat B hB)
  exact ⟨roundScoreLo18_sound hz (by exact_mod_cast hLl),
    roundScoreHi18_sound hz (by exact_mod_cast hUr)⟩

#print axioms outwardShapeTicks18_sound
end SharpKL
