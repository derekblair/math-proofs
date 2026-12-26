import SharpKLInwardOrderCorrection
import SharpKLInwardTerminal

namespace SharpKL
open Real Set MeasureTheory SharpKL.Cover

def inwardOrderTerminalNumer (P₀ P₁ Q A₀ A₁ B H N J : ℕ) : ℕ :=
  let C := capScale18
  let G := inwardIntegralInt false P₀ P₁ Q A₀ A₁ B N+
    inwardIntegralInt true P₀ P₁ Q A₀ A₁ B N
  let E := inwardLeftInt P₀ Q Q H+inwardRightOrderInt P₁ Q A₀ B H J
  let M := inwardMainRoot18 A₁ B
  let F := inwardAtomOrderInt P₁ Q A₀ A₁ B H
  M*(2*C*G+N*E)+N*C^2*F

/-- An executable, fully directed upper bound for the real normalized
moment derivative throughout a parameter rectangle. -/
theorem inwardOrderTerminalNumer_sound {P₀ P₁ Q A₀ A₁ B H N J n : ℕ} {p a : ℝ}
    (hn : 0<n) (hp₀ : 0<P₀) (hp₁ : P₁<Q) (hHalf : 2*P₁≤Q) (hB : 0<B)
    (hH : 0<H) (hN : 0<N) (hJ : 0<J) (hJb : 2*J≤2^129)
    (hSize : Q*(2*N^2)≤2^129) (hQb : Q≤2^129)
    (hp : p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (ha : 0≤a) (hσ : a*(n:ℝ)∈Icc ((A₀:ℝ)/(B:ℝ)) ((A₁:ℝ)/(B:ℝ)))
    (hOrder : (H:ℝ)≤(n:ℝ)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤
      (inwardOrderTerminalNumer P₀ P₁ Q A₀ A₁ B H N J:ℝ)/(inwardTerminalDen N:ℝ) := by
  have hQ := Nat.zero_lt_of_lt hp₁
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  have hJr : (0:ℝ)<J := by exact_mod_cast hJ
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hCr : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hPP : P₀≤P₁ := by
    exact_mod_cast ((div_le_div_iff_of_pos_right hQr).1 (hp.1.trans hp.2) : (P₀:ℝ)≤P₁)
  have hP₁ : (P₁:ℝ)/Q≤1/2 := by
    have hh : (2:ℝ)*P₁≤Q := by exact_mod_cast hHalf
    apply (div_le_iff₀ hQr).2
    linarith only [hh]
  have hY0 : (0:ℝ)<1/(J:ℝ) := by positivity
  have hY : 1/(J:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨hY0.le,(div_le_one hJr).2 (by exact_mod_cast (show 1≤J from hJ))⟩
  have hh := inward_moving_allowance_order hn (by positivity) hP₁ hp ha (by positivity) hσ
    hHr hOrder hY hY0
  dsimp only at hh
  have hIl := inwardIntegralInt_sound false hp₀ hp₁ hB hN hSize hp hσ
  have hIu := inwardIntegralInt_sound true hp₀ hp₁ hB hN hSize hp hσ
  have hI := add_le_add hIl hIu
  have hE₁ := inwardLeftInt_sound (P₀:=P₀) (P₁:=Q) hQ hH
  rw [div_self hQr.ne',mul_one] at hE₁
  have hE₂ := inwardRightOrderInt_sound (A:=A₀) (B:=B) (H:=H) (hp₀.trans_le hPP) hp₁ hHalf hQb hB hH hJ hJb
  have hF := inwardAtomOrderInt_sound (A₀:=A₀) (A₁:=A₁) (hp₀.trans_le hPP) hp₁ hHalf hQb hB hH
  have hM := inwardMainRoot18_sound (mul_nonneg ha (Nat.cast_nonneg _)) hB hσ.2
  have hU := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ)≤2)) hE₁) hE₂
  have hBnd :=
    mul_le_mul_of_nonneg_left hU (sqrt_nonneg (a*(n:ℝ)/π))
  have hCg : 0≤(N:ℝ)*(capScale18:ℝ)^2 := mul_nonneg hNr.le (sq_nonneg _)
  have hCe : 0≤(capScale18:ℝ)^3 := pow_nonneg hCr.le _
  have hX : 0 ≤ 2*((inwardIntegralInt false P₀ P₁ Q A₀ A₁ B N:ℝ)/((N:ℝ)*(capScale18:ℝ)^2)+
        (inwardIntegralInt true P₀ P₁ Q A₀ A₁ B N:ℝ)/((N:ℝ)*(capScale18:ℝ)^2))+
        (inwardLeftInt P₀ Q Q H:ℝ)/(capScale18:ℝ)^3+
        (inwardRightOrderInt P₁ Q A₀ B H J:ℝ)/(capScale18:ℝ)^3 :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (div_nonneg (Nat.cast_nonneg _) hCg) (div_nonneg (Nat.cast_nonneg _) hCg)))
      (div_nonneg (Nat.cast_nonneg _) hCe)) (div_nonneg (Nat.cast_nonneg _) hCe)
  have hZ := add_le_add
    (hBnd.trans (mul_le_mul_of_nonneg_right hM hX)) hF
  apply hh.trans
  apply hZ.trans_eq
  unfold inwardOrderTerminalNumer inwardTerminalDen
  push_cast
  field_simp [hNr.ne',hCr.ne']
  <;> ring

#print axioms inwardOrderTerminalNumer_sound
end SharpKL
