import SharpKLInwardAllowance

namespace SharpKL
open Real Set SharpKL.Cover

def inwardFixedScoreLo18 (P Q K D A B : ℕ) : ℕ :=
  roundScoreLo18 ((A*(scoreBounds48 D K P Q).1.toNat/(B*D):ℕ):Int)

def inwardFixedTail18 (P Q K D A B : ℕ) : ℕ :=
  tailTick18 (tiltScale17*inwardFixedScoreLo18 P Q K D A B)

theorem inwardFixedScoreLo18_sound {P Q K D A B : ℕ}
    (hP : 0<P) (hPQ : P<Q) (hK : K≤D) (hD : 0<D) (hDb : D≤2^129)
    (hQb : Q≤2^129) (hB : 0<B) :
    (inwardFixedScoreLo18 P Q K D A B:ℝ)/2^18 ≤
      ((A:ℝ)/(B:ℝ))*unitKL ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ)) := by
  let x := unitKL ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ))
  let z := ((A:ℝ)/(B:ℝ))*x
  let W := scoreBounds48 D K P Q
  let M := B*D
  have hQr : (0:ℝ)<Q := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  have hM : 0<M := Nat.mul_pos hB hD
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have hx : 0≤x := unitKL_nonneg
    (div_pos (by exact_mod_cast hP) hQr) ((div_lt_one hQr).2 (by exact_mod_cast hPQ))
    ⟨by positivity,(div_le_one hDr).2 (by exact_mod_cast hK)⟩
  have hz : 0≤z := mul_nonneg (by positivity) hx
  have hs := (scoreBounds48_sound hK hDb hP hPQ hQb).1
  rw [←unitKL_obs hD hK _] at hs
  change (W.1:ℝ)≤(logScale48:ℝ)*((D:ℝ)*x) at hs
  have he : (logScale48:ℝ)*z*(M:ℝ) = (A:ℝ)*((logScale48:ℝ)*((D:ℝ)*x)) := by
    unfold z M
    push_cast
    field_simp [hBr.ne']
    <;> ring
  have hL : (A:ℝ)*(W.1.toNat:ℝ)≤(logScale48:ℝ)*z*(M:ℝ) := by
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg A)
    by_cases h : 0≤W.1
    · have hh : (W.1.toNat:ℝ)=(W.1:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
      exact hh.le.trans hs
    · rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
      positivity
  have hLl : ((A*W.1.toNat/M:ℕ):ℝ)≤(logScale48:ℝ)*z := by
    apply le_of_mul_le_mul_right _ hMr
    exact (by exact_mod_cast Nat.div_mul_le_self (A*W.1.toNat) M :
      ((A*W.1.toNat/M:ℕ):ℝ)*(M:ℝ)≤(A:ℝ)*(W.1.toNat:ℝ)).trans hL
  exact roundScoreLo18_sound hz (by exact_mod_cast hLl)

theorem inwardFixedTail18_sound {P Q K D A B : ℕ}
    (hP : 0<P) (hPQ : P<Q) (hK : K≤D) (hD : 0<D) (hDb : D≤2^129)
    (hQb : Q≤2^129) (hB : 0<B) {z : ℝ}
    (hz : ((A:ℝ)/(B:ℝ))*unitKL ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ))≤z) :
    tailKernel z≤(inwardFixedTail18 P Q K D A B:ℝ)/(capScale18:ℝ) := by
  unfold inwardFixedTail18
  apply tailTick18_sound
  have he (j : ℕ) : ((tiltScale17*j:ℕ):ℝ)/(bandScale35:ℝ)=(j:ℝ)/2^18 := by
    push_cast
    norm_num [tiltScale17,bandScale35]
    ring
  rw [he]
  exact (inwardFixedScoreLo18_sound hP hPQ hK hD hDb hQb hB).trans hz

theorem inwardRightZ_eq_fixed {p σ : ℝ} (_hp : 0<p) (hp' : p≤1/2)
    {Y : ℝ} (hY : Y≤1) :
    inwardRightZ p σ Y=σ*unitKL p (1-Y/2) := by
  unfold inwardRightZ unitUpperKL
  rw [max_eq_right (by linarith only [hp',hY] : p≤1-Y/2)]

#print axioms inwardFixedScoreLo18_sound
#print axioms inwardFixedTail18_sound
end SharpKL
