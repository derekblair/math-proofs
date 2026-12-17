import Mathlib

/-!
# Four-label endpoint competition

Finite algebraic obstruction for the neutral-antichain theorem.
The six linear rows are the signed pair-bias inequalities after canonical relabeling.
The nine product hypotheses arise from disjoint merged endpoint competition.
The surrounding order-polytope lemma is a separate paper proof.
-/

namespace FourEndpointCompetition
set_option maxHeartbeats 4000000

private theorem split {a b d p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (h : a * b ≤ d * d) :
    q * a ≤ p * d ∨ p * b ≤ q * d := by
  by_contra! H
  have ha : 0 < q * a := (mul_pos hp hd).trans H.1
  have Hlt : (p*d)*(q*d) < (q*a)*(p*b) := calc
    _ < (q*a)*(q*d) := mul_lt_mul_of_pos_right H.1 (mul_pos hq hd)
    _ < _ := mul_lt_mul_of_pos_left H.2 ha
  have Hle : (q*a)*(p*b) ≤ (p*d)*(q*d) := calc
    _ = (p*q)*(a*b) := by ring
    _ ≤ (p*q)*(d*d) := mul_le_mul_of_nonneg_left h (mul_pos hp hq).le
    _ = _ := by ring
  exact (not_lt_of_ge Hle) Hlt

theorem noFourNearCanonicalMajorities
    (C L0 L1 L2 L3 R0 R1 R2 R3 K01 K02 K03 K10 K12 K13 K20 K21 K23 K30 K31 K32 : ℝ)
    (hC : 0 < C)
    (hL0 : 0 ≤ L0)
    (hL1 : 0 ≤ L1)
    (hL2 : 0 ≤ L2)
    (hL3 : 0 ≤ L3)
    (hR0 : 0 ≤ R0)
    (hR1 : 0 ≤ R1)
    (hR2 : 0 ≤ R2)
    (hR3 : 0 ≤ R3)
    (hK01 : 0 ≤ K01)
    (hK02 : 0 ≤ K02)
    (hK03 : 0 ≤ K03)
    (hK10 : 0 ≤ K10)
    (hK12 : 0 ≤ K12)
    (hK13 : 0 ≤ K13)
    (hK20 : 0 ≤ K20)
    (hK21 : 0 ≤ K21)
    (hK23 : 0 ≤ K23)
    (hK30 : 0 ≤ K30)
    (hK31 : 0 ≤ K31)
    (hK32 : 0 ≤ K32)
    (bias0 : (12) * C + (-6) * L0 + (12) * L1 + (3) * L2 + (3) * L3 + (12) * R0 + (-6) * R1 + (3) * R2 + (3) * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 + (4) * K10 + (4) * K12 + (4) * K13 + (4) * K20 + (-2) * K21 + K23 + (4) * K30 + (-2) * K31 + K32 < 5 * C)
    (bias1 : (12) * C + (-6) * L0 + (3) * L1 + (12) * L2 + (3) * L3 + (12) * R0 + (3) * R1 + (-6) * R2 + (3) * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 + (4) * K10 + (-2) * K12 + K13 + (4) * K20 + (4) * K21 + (4) * K23 + (4) * K30 + K31 + (-2) * K32 < 5 * C)
    (bias2 : (12) * C + (-6) * L0 + (3) * L1 + (3) * L2 + (12) * L3 + (12) * R0 + (3) * R1 + (3) * R2 + (-6) * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 + (4) * K10 + K12 + (-2) * K13 + (4) * K20 + K21 + (-2) * K23 + (4) * K30 + (4) * K31 + (4) * K32 < 5 * C)
    (bias3 : (12) * C + (3) * L0 + (-6) * L1 + (12) * L2 + (3) * L3 + (3) * R0 + (12) * R1 + (-6) * R2 + (3) * R3 + (4) * K01 + (-2) * K02 + K03 + (-2) * K10 + (-2) * K12 + (-2) * K13 + (4) * K20 + (4) * K21 + (4) * K23 + K30 + (4) * K31 + (-2) * K32 < 5 * C)
    (bias4 : (12) * C + (3) * L0 + (-6) * L1 + (3) * L2 + (12) * L3 + (3) * R0 + (12) * R1 + (3) * R2 + (-6) * R3 + (4) * K01 + K02 + (-2) * K03 + (-2) * K10 + (-2) * K12 + (-2) * K13 + K20 + (4) * K21 + (-2) * K23 + (4) * K30 + (4) * K31 + (4) * K32 < 5 * C)
    (bias5 : (12) * C + (3) * L0 + (3) * L1 + (-6) * L2 + (12) * L3 + (3) * R0 + (3) * R1 + (12) * R2 + (-6) * R3 + K01 + (4) * K02 + (-2) * K03 + K10 + (4) * K12 + (-2) * K13 + (-2) * K20 + (-2) * K21 + (-2) * K23 + (4) * K30 + (4) * K31 + (4) * K32 < 5 * C)
    (prod17 : (L1 + K10 + L2 + K20) * (L0 + L3 + K30) ≤ (C + R0) * (C + R0))
    (prod60 : (L0 + K02 + L1 + K12 + L2) * (L3 + K32) ≤ (C + R2) * (C + R2))
    (prod78 : (L1 + K13 + L2 + K23) * (L0 + K03 + L3) ≤ (C + R3) * (C + R3))
    (prod79 : (L1 + K13 + L2 + K23) * (L0 + K03 + L3) ≤ (C + R3) * (C + R3))
    (prod123 : (R0 + R1 + K01 + R2 + K02) * (R3 + K03) ≤ (C + L0) * (C + L0))
    (prod124 : (R0 + R1 + K01 + R2 + K02) * (R3 + K03) ≤ (C + L0) * (C + L0))
    (prod142 : (R1 + R2 + K12) * (R0 + K10 + R3 + K13) ≤ (C + L1) * (C + L1))
    (prod146 : (R0 + K10 + R1 + R2 + K12) * (R3 + K13) ≤ (C + L1) * (C + L1))
    (prod188 : (R0 + K30 + R1 + K31 + R2 + K32) * (R3) ≤ (C + L3) * (C + L3))
    : False := by
  have cut17 := split (p := (2 : ℝ)) (q := (1 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hR0]) prod17
  have cut60 := split (p := (1 : ℝ)) (q := (1 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hR2]) prod60
  have cut78 := split (p := (1 : ℝ)) (q := (1 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hR3]) prod78
  have cut79 := split (p := (1 : ℝ)) (q := (2 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hR3]) prod79
  have cut123 := split (p := (1 : ℝ)) (q := (1 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hL0]) prod123
  have cut124 := split (p := (1 : ℝ)) (q := (2 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hL0]) prod124
  have cut142 := split (p := (1 : ℝ)) (q := (2 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hL1]) prod142
  have cut146 := split (p := (2 : ℝ)) (q := (1 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hL1]) prod146
  have cut188 := split (p := (2 : ℝ)) (q := (1 : ℝ)) (by norm_num) (by norm_num) (by linarith only [hC, hL3]) prod188
  rcases cut124 with case124 | case124
  ·
    rcases cut79 with case79 | case79
    ·
      rcases cut60 with case60 | case60
      ·
        rcases cut146 with case146 | case146
        ·
          rcases cut188 with case188 | case188
          ·
            linarith only [bias0, bias3, bias5, case124, case79, case60, case146, case188, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
          ·
            linarith only [bias2, bias3, bias5, case124, case79, case60, case146, case188, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
        ·
          linarith only [bias2, bias3, case124, case79, case60, case146, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
      ·
        rcases cut142 with case142 | case142
        ·
          rcases cut17 with case17 | case17
          ·
            linarith only [bias0, bias3, bias5, case124, case79, case60, case142, case17, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
          ·
            linarith only [bias0, bias3, case124, case79, case60, case142, case17, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
        ·
          linarith only [bias0, bias3, bias5, case124, case79, case60, case142, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
    ·
      linarith only [bias0, bias3, bias4, case124, case79, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
  ·
    rcases cut79 with case79 | case79
    ·
      linarith only [bias1, bias3, bias5, case124, case79, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
    ·
      rcases cut123 with case123 | case123
      ·
        rcases cut78 with case78 | case78
        ·
          linarith only [bias0, bias1, bias3, bias5, case124, case123, case78, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
        ·
          linarith only [bias0, bias3, bias4, case123, case78, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
      ·
        rcases cut78 with case78 | case78
        ·
          linarith only [bias1, bias3, bias5, case123, case78, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]
        ·
          linarith only [bias0, bias3, bias5, case123, case78, hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3, hK01, hK02, hK03, hK10, hK12, hK13, hK20, hK21, hK23, hK30, hK31, hK32]

#print axioms noFourNearCanonicalMajorities

end FourEndpointCompetition
