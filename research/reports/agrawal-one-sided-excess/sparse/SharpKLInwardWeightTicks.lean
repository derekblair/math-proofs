import SharpKLInwardBox

namespace SharpKL
open Real Set

def inwardLowerWeightRat18 (P Q J N : ℕ) : ℕ :=
  rootRat18 (2*N^2*(Q-P)*J^2) ((2*P*N^2+(Q-P)*J^2)*(2*N^2-J^2))

def inwardUpperWeightRat18 (P Q J N : ℕ) : ℕ :=
  rootRat18 (2*N^2*(Q-P)) (2*Q*N^2-(Q-P)*J^2)

theorem inwardLowerWeightRat18_sound {P Q J N : ℕ} (hP : 0<P) (hPQ : P<Q)
    (hJ : J≤N) (hN : 0<N) :
    inwardLowerWeight ((P:ℝ)/(Q:ℝ)) ((J:ℝ)/(N:ℝ)) ≤
      (inwardLowerWeightRat18 P Q J N:ℝ)/(capScale18:ℝ) := by
  have hQ := Nat.zero_lt_of_lt hPQ
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hPr : (0:ℝ)<P := by exact_mod_cast hP
  have hPQr : (P:ℝ)<Q := by exact_mod_cast hPQ
  have hJN : J^2≤N^2 := Nat.pow_le_pow_left hJ 2
  have hN2 : 0<N^2 := pow_pos hN _
  have hJ2 : J^2<2*N^2 := by omega
  have hA : 0<2*P*N^2+(Q-P)*J^2 :=
    Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) hP) hN2) _
  have hB : 0<2*N^2-J^2 := Nat.sub_pos_of_lt hJ2
  have hAr : (0:ℝ)<2*P*(N:ℝ)^2+((Q:ℝ)-P)*(J:ℝ)^2 := by
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hPQr.le) (sq_nonneg _))
  have hBr : (0:ℝ)<2*(N:ℝ)^2-(J:ℝ)^2 := by
    apply sub_pos.mpr
    exact_mod_cast hJ2
  let U := 2*N^2*(Q-P)*J^2
  let V := (2*P*N^2+(Q-P)*J^2)*(2*N^2-J^2)
  have hV : 0<V := Nat.mul_pos hA hB
  have he : inwardLowerWeightSq ((P:ℝ)/(Q:ℝ)) ((J:ℝ)/(N:ℝ))=(U:ℝ)/(V:ℝ) := by
    unfold inwardLowerWeightSq U V
    push_cast [Nat.cast_sub hPQ.le,Nat.cast_sub hJ2.le]
    have hc : 0<2*((P:ℝ)/Q)+(1-(P:ℝ)/Q)*((J:ℝ)/N)^2 :=
      add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (sub_nonneg.mpr ((div_le_one hQr).2 hPQr.le)) (sq_nonneg _))
    have hd : 0<1-((J:ℝ)/N)^2/2 := by
      have hh : ((J:ℝ)/N)^2≤1 := by
        simpa using pow_le_pow_left₀ (show 0≤(J:ℝ)/N by positivity)
          ((div_le_one hNr).2 (by exact_mod_cast hJ)) 2
      linarith only [hh]
    field_simp [hQr.ne',hNr.ne',hAr.ne',hBr.ne',hc.ne',hd.ne']
    <;> ring
  unfold inwardLowerWeight inwardLowerWeightRat18
  rw [he]
  exact rootRat18_sound hV (by positivity) le_rfl

theorem inwardUpperWeightRat18_sound {P Q J N : ℕ} (hPQ : P<Q)
    (hJ : J≤N) (hN : 0<N) :
    inwardUpperWeight ((P:ℝ)/(Q:ℝ)) ((J:ℝ)/(N:ℝ)) ≤
      (inwardUpperWeightRat18 P Q J N:ℝ)/(capScale18:ℝ) := by
  have hQ := Nat.zero_lt_of_lt hPQ
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hJ2 : J^2≤N^2 := Nat.pow_le_pow_left hJ 2
  have hQN : 0<Q*N^2 := Nat.mul_pos hQ (pow_pos hN _)
  have hB : (Q-P)*J^2<2*Q*N^2 := by
    have h := Nat.mul_le_mul (Nat.sub_le Q P) hJ2
    linarith only [h,hQN]
  let U := 2*N^2*(Q-P)
  let V := 2*Q*N^2-(Q-P)*J^2
  have hV : 0<V := Nat.sub_pos_of_lt hB
  have hR : (0:ℝ)<2*(Q:ℝ)*(N:ℝ)^2-((Q:ℝ)-P)*(J:ℝ)^2 := by
    have h := (show (0:ℝ)<(V:ℝ) by exact_mod_cast hV)
    dsimp [V] at h
    push_cast [Nat.cast_sub hPQ.le,Nat.cast_sub hB.le] at h
    exact h
  have he : inwardUpperWeightSq ((P:ℝ)/(Q:ℝ)) ((J:ℝ)/(N:ℝ)) = (U:ℝ)/(V:ℝ) := by
    unfold inwardUpperWeightSq U V
    push_cast [Nat.cast_sub hPQ.le,Nat.cast_sub hB.le]
    have heq : 1-(1-(P:ℝ)/Q)*((J:ℝ)/N)^2/2 =
        (2*(Q:ℝ)*(N:ℝ)^2-((Q:ℝ)-P)*(J:ℝ)^2)/(2*(Q:ℝ)*(N:ℝ)^2) := by
      field_simp [hQr.ne',hNr.ne']
      <;> ring
    rw [heq]
    field_simp [hQr.ne',hNr.ne',hR.ne']
    <;> ring
  unfold inwardUpperWeight inwardUpperWeightRat18
  rw [he]
  exact rootRat18_sound hV (by positivity) le_rfl

#print axioms inwardLowerWeightRat18_sound
#print axioms inwardUpperWeightRat18_sound
end SharpKL
