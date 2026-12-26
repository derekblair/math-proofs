import SharpKLInwardWeightTicks

namespace SharpKL
open Real Set SharpKL.Cover

def inwardScoreLo18 (P Q K D A B : ℕ) : ℕ :=
  roundScoreLo18 ((A*(inwardScore48 P Q K D).1.toNat/(B*(Q*D)):ℕ):Int)

def inwardScoreHi18 (P Q K D A B : ℕ) : ℕ :=
  roundScoreHi18 ((ceilDiv (A*(inwardScore48 P Q K D).2.toNat) (B*(Q*D)):ℕ):Int)

/-- Scale the directed score by a rational tilt before rounding to the
18-bit kernel grid. This avoids amplifying a pre-rounding error for large tilt. -/
theorem inwardScoreTicks18_sound {P Q K D A B : ℕ}
    (hP : 0<P) (hPQ : P<Q) (hK : K≤D) (hD : 0<D) (hQD : Q*D≤2^129) (hB : 0<B) :
    let z := ((A:ℝ)/(B:ℝ))*inwardShape ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ))
    (inwardScoreLo18 P Q K D A B:ℝ)/2^18≤z ∧ z≤(inwardScoreHi18 P Q K D A B:ℝ)/2^18 := by
  let x := inwardShape ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ))
  let z := ((A:ℝ)/(B:ℝ))*x
  let W := inwardScore48 P Q K D
  let M := B*(Q*D)
  have hQr : (0:ℝ)<Q := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  have hM : 0<M := Nat.mul_pos hB (Nat.mul_pos (Nat.zero_lt_of_lt hPQ) hD)
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have hx : 0≤x := inward_score_nonneg
    (div_pos (by exact_mod_cast hP) hQr) ((div_lt_one hQr).2 (by exact_mod_cast hPQ))
    ⟨by positivity,(div_le_one hDr).2 (by exact_mod_cast hK)⟩
  have hz : 0≤z := mul_nonneg (by positivity) hx
  have hs := inwardScore48_sound hP hPQ hK hD hQD
  change (W.1:ℝ) ≤ (logScale48:ℝ)*(Q:ℝ)*(D:ℝ)*x ∧
    (logScale48:ℝ)*(Q:ℝ)*(D:ℝ)*x ≤ (W.2:ℝ) at hs
  have he : (logScale48:ℝ)*z*(M:ℝ) =
      (A:ℝ)*((logScale48:ℝ)*(Q:ℝ)*(D:ℝ)*x) := by
    unfold z M
    push_cast
    field_simp [hBr.ne']
  have hL : (A:ℝ)*(W.1.toNat:ℝ)≤(logScale48:ℝ)*z*(M:ℝ) := by
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg A)
    by_cases h : 0≤W.1
    · have hh : (W.1.toNat:ℝ)=(W.1:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
      exact hh.le.trans hs.1
    · rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
      positivity
  have hU : (logScale48:ℝ)*z*(M:ℝ)≤(A:ℝ)*(W.2.toNat:ℝ) := by
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg A)
    have h : 0≤W.2 := by exact_mod_cast (show (0:ℝ)≤(W.2:ℝ) from le_trans (by positivity) hs.2)
    have hh : (W.2.toNat:ℝ)=(W.2:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    exact hs.2.trans hh.ge
  have hLl : ((A*W.1.toNat/M:ℕ):ℝ)≤(logScale48:ℝ)*z := by
    apply le_of_mul_le_mul_right _ hMr
    exact (by exact_mod_cast Nat.div_mul_le_self (A*W.1.toNat) M :
      ((A*W.1.toNat/M:ℕ):ℝ)*(M:ℝ)≤(A:ℝ)*(W.1.toNat:ℝ)).trans hL
  have hUr : (logScale48:ℝ)*z≤(ceilDiv (A*W.2.toNat) M:ℝ) := by
    apply le_of_mul_le_mul_right _ hMr
    exact hU.trans (by exact_mod_cast le_ceilDiv_mul (A*W.2.toNat) M hM)
  exact ⟨roundScoreLo18_sound hz (by exact_mod_cast hLl),roundScoreHi18_sound hz (by exact_mod_cast hUr)⟩

#print axioms inwardScoreTicks18_sound
end SharpKL
