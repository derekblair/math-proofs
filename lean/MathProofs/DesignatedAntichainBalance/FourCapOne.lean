import MathProofs.DesignatedAntichainBalance.MarkedGap
import MathProofs.DesignatedAntichainBalance.Perimeter

/-!
# Unconditional Four-Label Cap-1 Designated Antichain Balance

Proves the full-poset sharp four-label theorem (`balance-four-full-neutral.md`,
`balance-four-full-margin-algebra.lean`) for an arbitrary finite poset `α` and designated
antichain `T` with `4 ≤ T.card` and `HasSideCaps T 1 1` (each distinguishing outsider omits at
most one label of `T`, with arbitrary neutral relations):
- `noFourNearCanonicalMajorities`: the 12-leaf endpoint competition algebraic contradiction,
- `Slot4`: exact 4-slot ordered template poset (including artificial diagonal templates),
- `slot4_left_product_raw` & `slot4_right_product_raw`: grouped excess product inequalities via
  `MarkedGap.marked_gap_rank1_product` and `card_linExt_addSlot1`,
- `slot4_left_rotation_bound` & `slot4_right_rotation_bound`: excursion-rotation bounds giving
  `Z_12 / C ≤ (n + 4)^2 / 4`,
- `four_cap_one_balance`: unconditional full-poset margin
  `HasBalanceMargin T (1 / 3 + 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2))`,
- `four_cap_one_strict_balance`: strict `1/3` balance corollary.
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle

section FourEndpointAlgebra

private lemma prod_split {a b d p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (h : a * b ≤ d * d) :
    q * a ≤ p * d ∨ p * b ≤ q * d := by
  by_contra hnot
  push Not at hnot
  have ha : 0 < q * a := (mul_pos hp hd).trans hnot.1
  have hlt : (p * d) * (q * d) < (q * a) * (p * b) := calc
    (p * d) * (q * d) < (q * a) * (q * d) := mul_lt_mul_of_pos_right hnot.1 (mul_pos hq hd)
    _ < (q * a) * (p * b) := mul_lt_mul_of_pos_left hnot.2 ha
  have hle : (q * a) * (p * b) ≤ (p * d) * (q * d) := calc
    (q * a) * (p * b) = (p * q) * (a * b) := by ring
    _ ≤ (p * q) * (d * d) := mul_le_mul_of_nonneg_left h (mul_pos hp hq).le
    _ = (p * d) * (q * d) := by ring
  exact (not_lt_of_ge hle) hlt

private theorem noFourNear_leftBranch
    (C L0 L1 L2 L3 R0 R1 R2 R3 K01 K02 K03 K10 K12 K13 K20 K21 K23 K30 K31 K32 : ℝ)
    (hC : 0 < C)
    (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL3 : 0 ≤ L3)
    (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3)
    (hK01 : 0 ≤ K01) (hK02 : 0 ≤ K02) (hK03 : 0 ≤ K03)
    (hK12 : 0 ≤ K12) (hK13 : 0 ≤ K13)
    (hK20 : 0 ≤ K20) (hK21 : 0 ≤ K21) (hK23 : 0 ≤ K23)
    (hK30 : 0 ≤ K30) (hK31 : 0 ≤ K31)
    (bias0 : 12 * C + (-6) * L0 + 12 * L1 + 3 * L2 + 3 * L3 +
      12 * R0 + (-6) * R1 + 3 * R2 + 3 * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 +
      4 * K10 + 4 * K12 + 4 * K13 + 4 * K20 + (-2) * K21 + K23 +
      4 * K30 + (-2) * K31 + K32 < 5 * C)
    (bias2 : 12 * C + (-6) * L0 + 3 * L1 + 3 * L2 + 12 * L3 +
      12 * R0 + 3 * R1 + 3 * R2 + (-6) * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 +
      4 * K10 + K12 + (-2) * K13 + 4 * K20 + K21 + (-2) * K23 +
      4 * K30 + 4 * K31 + 4 * K32 < 5 * C)
    (bias3 : 12 * C + 3 * L0 + (-6) * L1 + 12 * L2 + 3 * L3 +
      3 * R0 + 12 * R1 + (-6) * R2 + 3 * R3 + 4 * K01 + (-2) * K02 + K03 +
      (-2) * K10 + (-2) * K12 + (-2) * K13 + 4 * K20 + 4 * K21 + 4 * K23 +
      K30 + 4 * K31 + (-2) * K32 < 5 * C)
    (bias4 : 12 * C + 3 * L0 + (-6) * L1 + 3 * L2 + 12 * L3 +
      3 * R0 + 12 * R1 + 3 * R2 + (-6) * R3 + 4 * K01 + K02 + (-2) * K03 +
      (-2) * K10 + (-2) * K12 + (-2) * K13 + K20 + 4 * K21 + (-2) * K23 +
      4 * K30 + 4 * K31 + 4 * K32 < 5 * C)
    (bias5 : 12 * C + 3 * L0 + 3 * L1 + (-6) * L2 + 12 * L3 +
      3 * R0 + 3 * R1 + 12 * R2 + (-6) * R3 + K01 + 4 * K02 + (-2) * K03 +
      K10 + 4 * K12 + (-2) * K13 + (-2) * K20 + (-2) * K21 + (-2) * K23 +
      4 * K30 + 4 * K31 + 4 * K32 < 5 * C)
    (case124 : 2 * (R0 + R1 + K01 + R2 + K02) ≤ 1 * (C + L0))
    (prod17 : (L1 + K10 + L2 + K20) * (L0 + L3 + K30) ≤ (C + R0) * (C + R0))
    (prod60 : (L0 + K02 + L1 + K12 + L2) * (L3 + K32) ≤ (C + R2) * (C + R2))
    (prod79 : (L1 + K13 + L2 + K23) * (L0 + K03 + L3) ≤ (C + R3) * (C + R3))
    (prod142 : (R1 + R2 + K12) * (R0 + K10 + R3 + K13) ≤ (C + L1) * (C + L1))
    (prod146 : (R0 + K10 + R1 + R2 + K12) * (R3 + K13) ≤ (C + L1) * (C + L1))
    (prod188 : (R0 + K30 + R1 + K31 + R2 + K32) * R3 ≤ (C + L3) * (C + L3)) :
    False := by
  have cut79 := prod_split (p := 1) (q := 2) (by norm_num) (by norm_num)
    (by linarith only [hC, hR3]) prod79
  rcases cut79 with case79 | case79
  · have cut60 := prod_split (p := 1) (q := 1) (by norm_num) (by norm_num)
      (by linarith only [hC, hR2]) prod60
    rcases cut60 with case60 | case60
    · have cut146 := prod_split (p := 2) (q := 1) (by norm_num) (by norm_num)
        (by linarith only [hC, hL1]) prod146
      rcases cut146 with case146 | case146
      · have cut188 := prod_split (p := 2) (q := 1) (by norm_num) (by norm_num)
          (by linarith only [hC, hL3]) prod188
        rcases cut188 with case188 | case188
        · linarith only [bias0, bias3, bias5, case124, case79, case60, case146, case188,
            hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
            hK01, hK02, hK03, hK12, hK13, hK20, hK21, hK23, hK30, hK31]
        · linarith only [bias2, bias3, bias5, case124, case79, case60, case146, case188,
            hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
            hK01, hK02, hK03, hK12, hK13, hK20, hK21, hK23, hK30, hK31]
      · linarith only [bias2, bias3, case124, case79, case60, case146,
          hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
          hK01, hK02, hK03, hK12, hK13, hK20, hK21, hK23, hK30, hK31]
    · have cut142 := prod_split (p := 1) (q := 2) (by norm_num) (by norm_num)
        (by linarith only [hC, hL1]) prod142
      rcases cut142 with case142 | case142
      · have cut17 := prod_split (p := 2) (q := 1) (by norm_num) (by norm_num)
          (by linarith only [hC, hR0]) prod17
        rcases cut17 with case17 | case17
        · linarith only [bias0, bias3, bias5, case124, case79, case60, case142, case17,
            hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
            hK01, hK02, hK03, hK12, hK13, hK20, hK21, hK23, hK30, hK31]
        · linarith only [bias0, bias3, case124, case79, case60, case142, case17,
            hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
            hK01, hK02, hK03, hK12, hK13, hK20, hK21, hK23, hK30, hK31]
      · linarith only [bias0, bias3, bias5, case124, case79, case60, case142,
          hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
          hK01, hK02, hK03, hK12, hK13, hK20, hK21, hK23, hK30, hK31]
  · linarith only [bias0, bias3, bias4, case124, case79,
      hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
      hK01, hK02, hK03, hK12, hK13, hK20, hK21, hK23, hK30, hK31]

private theorem noFourNear_rightBranch
    (C L0 L1 L2 L3 R0 R1 R2 R3 K01 K02 K03 K10 K12 K13 K20 K21 K23 K30 K31 K32 : ℝ)
    (hC : 0 < C)
    (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL3 : 0 ≤ L3)
    (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3)
    (hK01 : 0 ≤ K01) (hK03 : 0 ≤ K03)
    (hK10 : 0 ≤ K10) (hK12 : 0 ≤ K12)
    (hK20 : 0 ≤ K20) (hK21 : 0 ≤ K21) (hK23 : 0 ≤ K23)
    (hK30 : 0 ≤ K30) (hK31 : 0 ≤ K31) (hK32 : 0 ≤ K32)
    (bias0 : 12 * C + (-6) * L0 + 12 * L1 + 3 * L2 + 3 * L3 +
      12 * R0 + (-6) * R1 + 3 * R2 + 3 * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 +
      4 * K10 + 4 * K12 + 4 * K13 + 4 * K20 + (-2) * K21 + K23 +
      4 * K30 + (-2) * K31 + K32 < 5 * C)
    (bias1 : 12 * C + (-6) * L0 + 3 * L1 + 12 * L2 + 3 * L3 +
      12 * R0 + 3 * R1 + (-6) * R2 + 3 * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 +
      4 * K10 + (-2) * K12 + K13 + 4 * K20 + 4 * K21 + 4 * K23 +
      4 * K30 + K31 + (-2) * K32 < 5 * C)
    (bias3 : 12 * C + 3 * L0 + (-6) * L1 + 12 * L2 + 3 * L3 +
      3 * R0 + 12 * R1 + (-6) * R2 + 3 * R3 + 4 * K01 + (-2) * K02 + K03 +
      (-2) * K10 + (-2) * K12 + (-2) * K13 + 4 * K20 + 4 * K21 + 4 * K23 +
      K30 + 4 * K31 + (-2) * K32 < 5 * C)
    (bias4 : 12 * C + 3 * L0 + (-6) * L1 + 3 * L2 + 12 * L3 +
      3 * R0 + 12 * R1 + 3 * R2 + (-6) * R3 + 4 * K01 + K02 + (-2) * K03 +
      (-2) * K10 + (-2) * K12 + (-2) * K13 + K20 + 4 * K21 + (-2) * K23 +
      4 * K30 + 4 * K31 + 4 * K32 < 5 * C)
    (bias5 : 12 * C + 3 * L0 + 3 * L1 + (-6) * L2 + 12 * L3 +
      3 * R0 + 3 * R1 + 12 * R2 + (-6) * R3 + K01 + 4 * K02 + (-2) * K03 +
      K10 + 4 * K12 + (-2) * K13 + (-2) * K20 + (-2) * K21 + (-2) * K23 +
      4 * K30 + 4 * K31 + 4 * K32 < 5 * C)
    (case124 : 1 * (R3 + K03) ≤ 2 * (C + L0))
    (prod78 : (L1 + K13 + L2 + K23) * (L0 + K03 + L3) ≤ (C + R3) * (C + R3))
    (prod123 : (R0 + R1 + K01 + R2 + K02) * (R3 + K03) ≤ (C + L0) * (C + L0)) :
    False := by
  have cut79 := prod_split (p := 1) (q := 2) (by norm_num) (by norm_num)
    (by linarith only [hC, hR3]) prod78
  rcases cut79 with case79 | _
  · linarith only [bias1, bias3, bias5, case124, case79,
      hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
      hK01, hK03, hK10, hK12, hK20, hK21, hK23, hK30, hK31, hK32]
  · have cut123 := prod_split (p := 1) (q := 1) (by norm_num) (by norm_num)
      (by linarith only [hC, hL0]) prod123
    have cut78 := prod_split (p := 1) (q := 1) (by norm_num) (by norm_num)
      (by linarith only [hC, hR3]) prod78
    rcases cut123 with case123 | case123
    · rcases cut78 with case78 | case78
      · linarith only [bias0, bias1, bias3, bias5, case124, case123, case78,
          hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
          hK01, hK03, hK10, hK12, hK20, hK21, hK23, hK30, hK31, hK32]
      · linarith only [bias0, bias3, bias4, case123, case78,
          hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
          hK01, hK03, hK10, hK12, hK20, hK21, hK23, hK30, hK31, hK32]
    · rcases cut78 with case78 | case78
      · linarith only [bias1, bias3, bias5, case123, case78,
          hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
          hK01, hK03, hK10, hK12, hK20, hK21, hK23, hK30, hK31, hK32]
      · linarith only [bias0, bias3, bias5, case123, case78,
          hC, hL0, hL1, hL2, hL3, hR0, hR1, hR2, hR3,
          hK01, hK03, hK10, hK12, hK20, hK21, hK23, hK30, hK31, hK32]

/-- **12-leaf endpoint-competition algebraic obstruction** (`balance-four-full-margin-algebra.lean`)
with margin `5 * C`. -/
theorem noFourNearCanonicalMajorities
    (C L0 L1 L2 L3 R0 R1 R2 R3 K01 K02 K03 K10 K12 K13 K20 K21 K23 K30 K31 K32 : ℝ)
    (hC : 0 < C)
    (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL3 : 0 ≤ L3)
    (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3)
    (hK01 : 0 ≤ K01) (hK02 : 0 ≤ K02) (hK03 : 0 ≤ K03)
    (hK10 : 0 ≤ K10) (hK12 : 0 ≤ K12) (hK13 : 0 ≤ K13)
    (hK20 : 0 ≤ K20) (hK21 : 0 ≤ K21) (hK23 : 0 ≤ K23)
    (hK30 : 0 ≤ K30) (hK31 : 0 ≤ K31) (hK32 : 0 ≤ K32)
    (bias0 : 12 * C + (-6) * L0 + 12 * L1 + 3 * L2 + 3 * L3 +
      12 * R0 + (-6) * R1 + 3 * R2 + 3 * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 +
      4 * K10 + 4 * K12 + 4 * K13 + 4 * K20 + (-2) * K21 + K23 +
      4 * K30 + (-2) * K31 + K32 < 5 * C)
    (bias1 : 12 * C + (-6) * L0 + 3 * L1 + 12 * L2 + 3 * L3 +
      12 * R0 + 3 * R1 + (-6) * R2 + 3 * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 +
      4 * K10 + (-2) * K12 + K13 + 4 * K20 + 4 * K21 + 4 * K23 +
      4 * K30 + K31 + (-2) * K32 < 5 * C)
    (bias2 : 12 * C + (-6) * L0 + 3 * L1 + 3 * L2 + 12 * L3 +
      12 * R0 + 3 * R1 + 3 * R2 + (-6) * R3 + (-2) * K01 + (-2) * K02 + (-2) * K03 +
      4 * K10 + K12 + (-2) * K13 + 4 * K20 + K21 + (-2) * K23 +
      4 * K30 + 4 * K31 + 4 * K32 < 5 * C)
    (bias3 : 12 * C + 3 * L0 + (-6) * L1 + 12 * L2 + 3 * L3 +
      3 * R0 + 12 * R1 + (-6) * R2 + 3 * R3 + 4 * K01 + (-2) * K02 + K03 +
      (-2) * K10 + (-2) * K12 + (-2) * K13 + 4 * K20 + 4 * K21 + 4 * K23 +
      K30 + 4 * K31 + (-2) * K32 < 5 * C)
    (bias4 : 12 * C + 3 * L0 + (-6) * L1 + 3 * L2 + 12 * L3 +
      3 * R0 + 12 * R1 + 3 * R2 + (-6) * R3 + 4 * K01 + K02 + (-2) * K03 +
      (-2) * K10 + (-2) * K12 + (-2) * K13 + K20 + 4 * K21 + (-2) * K23 +
      4 * K30 + 4 * K31 + 4 * K32 < 5 * C)
    (bias5 : 12 * C + 3 * L0 + 3 * L1 + (-6) * L2 + 12 * L3 +
      3 * R0 + 3 * R1 + 12 * R2 + (-6) * R3 + K01 + 4 * K02 + (-2) * K03 +
      K10 + 4 * K12 + (-2) * K13 + (-2) * K20 + (-2) * K21 + (-2) * K23 +
      4 * K30 + 4 * K31 + 4 * K32 < 5 * C)
    (prod17 : (L1 + K10 + L2 + K20) * (L0 + L3 + K30) ≤ (C + R0) * (C + R0))
    (prod60 : (L0 + K02 + L1 + K12 + L2) * (L3 + K32) ≤ (C + R2) * (C + R2))
    (prod78 : (L1 + K13 + L2 + K23) * (L0 + K03 + L3) ≤ (C + R3) * (C + R3))
    (prod123 : (R0 + R1 + K01 + R2 + K02) * (R3 + K03) ≤ (C + L0) * (C + L0))
    (prod142 : (R1 + R2 + K12) * (R0 + K10 + R3 + K13) ≤ (C + L1) * (C + L1))
    (prod146 : (R0 + K10 + R1 + R2 + K12) * (R3 + K13) ≤ (C + L1) * (C + L1))
    (prod188 : (R0 + K30 + R1 + K31 + R2 + K32) * R3 ≤ (C + L3) * (C + L3)) :
    False := by
  have cut124 := prod_split (p := 1) (q := 2) (by norm_num) (by norm_num)
    (by linarith only [hC, hL0]) prod123
  rcases cut124 with c124 | c124
  · exact noFourNear_leftBranch C L0 L1 L2 L3 R0 R1 R2 R3
      K01 K02 K03 K10 K12 K13 K20 K21 K23 K30 K31 K32 hC
      hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3
      hK01 hK02 hK03 hK12 hK13 hK20 hK21 hK23 hK30 hK31
      bias0 bias2 bias3 bias4 bias5 c124 prod17 prod60 prod78 prod142 prod146 prod188
  · exact noFourNear_rightBranch C L0 L1 L2 L3 R0 R1 R2 R3
      K01 K02 K03 K10 K12 K13 K20 K21 K23 K30 K31 K32 hC
      hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3
      hK01 hK03 hK10 hK12 hK20 hK21 hK23 hK30 hK31 hK32
      bias0 bias1 bias3 bias4 bias5 c124 prod78 prod123

end FourEndpointAlgebra

section Slot4Template

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Bundle of hypotheses for a 4-slot cap-1 template poset on `Fin 4 ⊕ {x : α // x ∉ S}`. -/
structure Slot4Spec (S EL ER : Finset α) : Prop where
  hS : IsDesignatedAntichain S
  hEL_sub : EL ⊆ lowerDist S
  hER_sub : ER ⊆ upperDist S
  hEL_down : ∀ x y : α, x ∉ S → y ∈ EL → x < y → x ∈ EL
  hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER
  hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u

/-- 4-slot template poset `Fin 4 ⊕ {x : α // x ∉ S}` with ordered slots `0 < 1 < 2 < 3`,
`D < 1`, `EL < 0`, `2 < U`, `3 < ER`. -/
@[ext]
structure Slot4 (S EL ER : Finset α) (h : Slot4Spec S EL ER) where
  val : Fin 4 ⊕ {x : α // x ∉ S}

instance (S EL ER : Finset α) (h : Slot4Spec S EL ER) : DecidableEq (Slot4 S EL ER h) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨Slot4.ext, congrArg Slot4.val⟩

instance (S EL ER : Finset α) (h : Slot4Spec S EL ER) : Fintype (Slot4 S EL ER h) :=
  Fintype.ofEquiv (Fin 4 ⊕ {x : α // x ∉ S})
    { toFun := Slot4.mk, invFun := Slot4.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Strict order on `Slot4 S EL ER h`. -/
def slot4Lt {S EL ER : Finset α} {h : Slot4Spec S EL ER} (a b : Slot4 S EL ER h) : Prop :=
  match a.val, b.val with
  | .inl k, .inl m => k < m
  | .inr x, .inr y => x.1 < y.1
  | .inr x, .inl k => x.1 ∈ lowerDist S ∧ (k = 0 → x.1 ∈ EL)
  | .inl k, .inr y => y.1 ∈ upperDist S ∧ (k = 3 → y.1 ∈ ER)

omit [DecidableEq α] in
private lemma lowerDist_downward {S : Finset α} {x y : α}
    (hx : x ∉ S) (hy : y ∈ lowerDist S) (hxy : x < y) : x ∈ lowerDist S := by
  obtain ⟨_, t, ht, hyt⟩ := mem_lowerDist.1 hy
  exact mem_lowerDist.2 ⟨hx, t, ht, hxy.trans hyt⟩

omit [DecidableEq α] in
private lemma upperDist_upward {S : Finset α} {x y : α}
    (hx : x ∈ upperDist S) (hy : y ∉ S) (hxy : x < y) : y ∈ upperDist S := by
  obtain ⟨_, t, ht, htx⟩ := mem_upperDist.1 hx
  exact mem_upperDist.2 ⟨hy, t, ht, htx.trans hxy⟩

instance (S EL ER : Finset α) (h : Slot4Spec S EL ER) : PartialOrder (Slot4 S EL ER h) where
  le a b := a = b ∨ slot4Lt a b
  lt a b := slot4Lt a b
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · right
        rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
        rcases va with ka | xa <;> rcases vb with kb | xb <;> rcases vc with kc | xc
        · exact h1.trans h2
        · refine ⟨h2.1, fun hka => ?_⟩
          subst hka
          have h1' : (3 : ℕ) < kb.val := h1
          have h2' : kb.val < 4 := kb.isLt
          omega
        · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist h.hS) h2.1 h1.1)
        · exact ⟨upperDist_upward h1.1 xc.2 h2, fun hk => h.hER_up xb.1 xc.1 (h1.2 hk) xc.2 h2⟩
        · refine ⟨h1.1, fun hkc => ?_⟩
          have : (0 : Fin 4) < kc := lt_of_le_of_lt (Fin.zero_le kb) h2
          exact False.elim (this.ne' hkc)
        · exact h.hDU xa.1 h1.1 xc.1 h2.1
        · exact ⟨lowerDist_downward xa.2 h2.1 h1, fun hk => h.hEL_down xa.1 xb.1 xa.2 (h2.2 hk) h1⟩
        · exact h1.trans h2
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        rcases a with ⟨va⟩; rcases b with ⟨vb⟩
        rcases va with ka | xa <;> rcases vb with kb | xb
        · exact lt_asymm h1 h2
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist h.hS) h2.1 h1.1
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist h.hS) h1.1 h2.1
        · exact lt_asymm h1 h2
  lt_iff_le_not_ge a b := by
    constructor
    · intro hlt
      refine ⟨Or.inr hlt, ?_⟩
      rintro (rfl | h2)
      · rcases b with ⟨vb⟩
        rcases vb with kb | xb
        · exact lt_irrefl kb hlt
        · exact lt_irrefl xb.1 hlt
      · rcases a with ⟨va⟩; rcases b with ⟨vb⟩
        rcases va with ka | xa <;> rcases vb with kb | xb
        · exact lt_asymm hlt h2
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist h.hS) h2.1 hlt.1
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist h.hS) hlt.1 h2.1
        · exact lt_asymm hlt h2
    · rintro ⟨rfl | hlt, hn⟩
      · exact False.elim (hn (Or.inl rfl))
      · exact hlt

/-- Congruence of `Nat.card (LinExt (Slot4 ...))` when `EL` and `ER` are equal sets. -/
private theorem card_linExt_slot4_congr {S EL₁ EL₂ ER₁ ER₂ : Finset α}
    (h1 : Slot4Spec S EL₁ ER₁) (h2 : Slot4Spec S EL₂ ER₂)
    (hEL : EL₁ = EL₂) (hER : ER₁ = ER₂) :
    Nat.card (LinExt (Slot4 S EL₁ ER₁ h1)) = Nat.card (LinExt (Slot4 S EL₂ ER₂ h2)) := by
  subst hEL; subst hER; rfl

/-- 3-slot base poset `Q` obtained by deleting slot `0` from `Slot4 S D ER h`, on
`Fin 3 ⊕ {x : α // x ∉ S}` (slots `0, 1, 2` correspond to `s₁, s₂, s₃`). -/
@[ext]
structure Slot3Base (S ER : Finset α) (hS : IsDesignatedAntichain S)
    (hER_sub : ER ⊆ upperDist S) (hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER)
    (hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u) where
  val : Fin 3 ⊕ {x : α // x ∉ S}

instance (S ER : Finset α) (hS : IsDesignatedAntichain S) (hER_sub : ER ⊆ upperDist S)
    (hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER)
    (hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u) :
    DecidableEq (Slot3Base S ER hS hER_sub hER_up hDU) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨Slot3Base.ext, congrArg Slot3Base.val⟩

instance (S ER : Finset α) (hS : IsDesignatedAntichain S) (hER_sub : ER ⊆ upperDist S)
    (hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER)
    (hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u) :
    Fintype (Slot3Base S ER hS hER_sub hER_up hDU) :=
  Fintype.ofEquiv (Fin 3 ⊕ {x : α // x ∉ S})
    { toFun := Slot3Base.mk, invFun := Slot3Base.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

def slot3BaseLt {S ER : Finset α} {hS : IsDesignatedAntichain S}
    {hER_sub : ER ⊆ upperDist S} {hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER}
    {hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u}
    (a b : Slot3Base S ER hS hER_sub hER_up hDU) : Prop :=
  match a.val, b.val with
  | .inl k, .inl m => k < m
  | .inr x, .inr y => x.1 < y.1
  | .inr x, .inl _ => x.1 ∈ lowerDist S
  | .inl k, .inr y => y.1 ∈ upperDist S ∧ (k = 2 → y.1 ∈ ER)

instance (S ER : Finset α) (hS : IsDesignatedAntichain S) (hER_sub : ER ⊆ upperDist S)
    (hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER)
    (hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u) :
    PartialOrder (Slot3Base S ER hS hER_sub hER_up hDU) where
  le a b := a = b ∨ slot3BaseLt a b
  lt a b := slot3BaseLt a b
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · right
        rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
        rcases va with ka | xa <;> rcases vb with kb | xb <;> rcases vc with kc | xc
        · exact h1.trans h2
        · refine ⟨h2.1, fun hka => ?_⟩
          subst hka
          have h1' : (2 : ℕ) < kb.val := h1
          have h2' : kb.val < 3 := kb.isLt
          omega
        · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) h2 h1.1)
        · exact ⟨upperDist_upward h1.1 xc.2 h2, fun hk => hER_up xb.1 xc.1 (h1.2 hk) xc.2 h2⟩
        · exact h1
        · exact hDU xa.1 h1 xc.1 h2.1
        · exact lowerDist_downward xa.2 h2 h1
        · exact h1.trans h2
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        rcases a with ⟨va⟩; rcases b with ⟨vb⟩
        rcases va with ka | xa <;> rcases vb with kb | xb
        · exact lt_asymm h1 h2
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) h2 h1.1
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) h1 h2.1
        · exact lt_asymm h1 h2
  lt_iff_le_not_ge a b := by
    constructor
    · intro hlt
      refine ⟨Or.inr hlt, ?_⟩
      rintro (rfl | h2)
      · rcases b with ⟨vb⟩
        rcases vb with kb | xb
        · exact lt_irrefl kb hlt
        · exact lt_irrefl xb.1 hlt
      · rcases a with ⟨va⟩; rcases b with ⟨vb⟩
        rcases va with ka | xa <;> rcases vb with kb | xb
        · exact lt_asymm hlt h2
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) h2 hlt.1
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hlt h2.1
        · exact lt_asymm hlt h2
    · rintro ⟨rfl | hlt, hn⟩
      · exact False.elim (hn (Or.inl rfl))
      · exact hlt

/-- Lift a subset `F ⊆ lowerDist S` into `Slot3Base S ER ...`. -/
noncomputable def slot3Lift {S ER : Finset α} {hS : IsDesignatedAntichain S}
    {hER_sub : ER ⊆ upperDist S} {hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER}
    {hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u}
    (F : Finset α) : Finset (Slot3Base S ER hS hER_sub hER_up hDU) := by
  classical
  exact Finset.univ.filter fun q =>
    match q.val with
    | .inl _ => False
    | .inr x => x.1 ∈ F

private lemma mem_slot3Lift {S ER : Finset α} {hS : IsDesignatedAntichain S}
    {hER_sub : ER ⊆ upperDist S} {hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER}
    {hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u}
    {F : Finset α} {q : Slot3Base S ER hS hER_sub hER_up hDU} :
    q ∈ slot3Lift (hS := hS) (hER_sub := hER_sub) (hER_up := hER_up) (hDU := hDU) F ↔
      match q.val with | .inl _ => False | .inr x => x.1 ∈ F := by
  classical simp [slot3Lift]

private lemma slot3Lift_lt {S ER : Finset α} {hS : IsDesignatedAntichain S}
    {hER_sub : ER ⊆ upperDist S} {hER_up : ∀ x y : α, x ∈ ER → y ∉ S → x < y → y ∈ ER}
    {hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u}
    {F : Finset α} (hF : F ⊆ lowerDist S) :
    ∀ q ∈ slot3Lift (hS := hS) (hER_sub := hER_sub) (hER_up := hER_up) (hDU := hDU) F,
      q < (⟨.inl 0⟩ : Slot3Base S ER hS hER_sub hER_up hDU) := by
  intro ⟨v⟩ hv
  rw [mem_slot3Lift] at hv
  rcases v with k | x
  · exact False.elim hv
  · exact hF hv

/-- Exact order isomorphism between `Slot4 S EL ER h` and
`AddSlot1 (Slot3Base S ER ...) s₁ E hE`. -/
theorem card_linExt_slot4_eq_addSlot1 {S EL ER : Finset α} (h : Slot4Spec S EL ER) :
    Nat.card (LinExt (Slot4 S EL ER h)) =
      Nat.card (LinExt (AddSlot1 (Slot3Base S ER h.hS h.hER_sub h.hER_up h.hDU)
        ⟨.inl 0⟩ (slot3Lift EL) (slot3Lift_lt h.hEL_sub))) := by
  let Q := Slot3Base S ER h.hS h.hER_sub h.hER_up h.hDU
  let E : Finset Q := slot3Lift EL
  let hE := slot3Lift_lt (hS := h.hS) (hER_sub := h.hER_sub) (hER_up := h.hER_up)
    (hDU := h.hDU) h.hEL_sub
  let toA : Slot4 S EL ER h → AddSlot1 Q ⟨.inl 0⟩ E hE := fun a =>
    match a.val with
    | .inl 0 => ⟨none⟩
    | .inl 1 => ⟨some ⟨.inl 0⟩⟩
    | .inl 2 => ⟨some ⟨.inl 1⟩⟩
    | .inl 3 => ⟨some ⟨.inl 2⟩⟩
    | .inr x => ⟨some ⟨.inr x⟩⟩
  let fromA : AddSlot1 Q ⟨.inl 0⟩ E hE → Slot4 S EL ER h := fun a =>
    match a.val with
    | none => ⟨.inl 0⟩
    | some ⟨.inl 0⟩ => ⟨.inl 1⟩
    | some ⟨.inl 1⟩ => ⟨.inl 2⟩
    | some ⟨.inl 2⟩ => ⟨.inl 3⟩
    | some ⟨.inr x⟩ => ⟨.inr x⟩
  let e : Slot4 S EL ER h ≃ AddSlot1 Q ⟨.inl 0⟩ E hE :=
    { toFun := toA, invFun := fromA
      left_inv := fun ⟨v⟩ => by
        rcases v with k | x
        · fin_cases k <;> rfl
        · rfl
      right_inv := fun ⟨v⟩ => by
        rcases v with _ | ⟨w⟩
        · rfl
        · rcases w with k | x
          · fin_cases k <;> rfl
          · rfl }
  have hno_slot_le_E : ∀ (k : Fin 3), ¬ ∃ d ∈ E, (⟨.inl k⟩ : Q) ≤ d := by
    intro k; rintro ⟨⟨vd⟩, hd, hle⟩
    rw [mem_slot3Lift] at hd
    rcases vd with kd | xd
    · exact hd
    · rcases hle with hEq | hlt
      · cases hEq
      · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist h.hS) (h.hEL_sub hd) hlt.1
  have he_lt : ∀ a b : Slot4 S EL ER h, a < b ↔ e a < e b := by
    intro ⟨va⟩ ⟨vb⟩
    rcases va with ka | xa <;> rcases vb with kb | xb
    · fin_cases ka <;> fin_cases kb
      · change (0 : Fin 4) < 0 ↔ False; simp
      · change (0 : Fin 4) < 1 ↔ ((⟨.inl 0⟩ : Q) ≤ ⟨.inl 0⟩); simp
      · change (0 : Fin 4) < 2 ↔ ((⟨.inl 0⟩ : Q) ≤ ⟨.inl 1⟩)
        exact ⟨fun _ => Or.inr (show (0 : Fin 3) < 1 by decide), fun _ => by decide⟩
      · change (0 : Fin 4) < 3 ↔ ((⟨.inl 0⟩ : Q) ≤ ⟨.inl 2⟩)
        exact ⟨fun _ => Or.inr (show (0 : Fin 3) < 2 by decide), fun _ => by decide⟩
      · change (1 : Fin 4) < 0 ↔ ∃ d ∈ E, (⟨.inl 0⟩ : Q) ≤ d
        exact ⟨fun h0 => False.elim ((by decide : ¬ (1 : Fin 4) < 0) h0),
               fun hex => False.elim (hno_slot_le_E 0 hex)⟩
      · change (1 : Fin 4) < 1 ↔ (0 : Fin 3) < 0; simp
      · change (1 : Fin 4) < 2 ↔ (0 : Fin 3) < 1; simp
      · change (1 : Fin 4) < 3 ↔ (0 : Fin 3) < 2; simp
      · change (2 : Fin 4) < 0 ↔ ∃ d ∈ E, (⟨.inl 1⟩ : Q) ≤ d
        exact ⟨fun h0 => False.elim ((by decide : ¬ (2 : Fin 4) < 0) h0),
               fun hex => False.elim (hno_slot_le_E 1 hex)⟩
      · change (2 : Fin 4) < 1 ↔ (1 : Fin 3) < 0; simp
      · change (2 : Fin 4) < 2 ↔ (1 : Fin 3) < 1; simp
      · change (2 : Fin 4) < 3 ↔ (1 : Fin 3) < 2; simp
      · change (3 : Fin 4) < 0 ↔ ∃ d ∈ E, (⟨.inl 2⟩ : Q) ≤ d
        exact ⟨fun h0 => False.elim ((by decide : ¬ (3 : Fin 4) < 0) h0),
               fun hex => False.elim (hno_slot_le_E 2 hex)⟩
      · change (3 : Fin 4) < 1 ↔ (2 : Fin 3) < 0; simp
      · change (3 : Fin 4) < 2 ↔ (2 : Fin 3) < 1; simp
      · change (3 : Fin 4) < 3 ↔ (2 : Fin 3) < 2; simp
    · fin_cases ka
      · change (xb.1 ∈ upperDist S ∧ ((0 : Fin 4) = 3 → xb.1 ∈ ER)) ↔
            ((⟨.inl 0⟩ : Q) ≤ ⟨.inr xb⟩)
        constructor
        · rintro ⟨hu, _⟩; exact Or.inr ⟨hu, fun h0 => False.elim ((by decide : (0 : Fin 3) ≠ 2) h0)⟩
        · rintro (hEq | hlt)
          · cases hEq
          · exact ⟨hlt.1, fun h0 => False.elim ((by decide : (0 : Fin 4) ≠ 3) h0)⟩
      · change (xb.1 ∈ upperDist S ∧ ((1 : Fin 4) = 3 → xb.1 ∈ ER)) ↔
            (xb.1 ∈ upperDist S ∧ ((0 : Fin 3) = 2 → xb.1 ∈ ER))
        simp
      · change (xb.1 ∈ upperDist S ∧ ((2 : Fin 4) = 3 → xb.1 ∈ ER)) ↔
            (xb.1 ∈ upperDist S ∧ ((1 : Fin 3) = 2 → xb.1 ∈ ER))
        simp
      · change (xb.1 ∈ upperDist S ∧ ((3 : Fin 4) = 3 → xb.1 ∈ ER)) ↔
            (xb.1 ∈ upperDist S ∧ ((2 : Fin 3) = 2 → xb.1 ∈ ER))
        simp
    · fin_cases kb
      · change (xa.1 ∈ lowerDist S ∧ ((0 : Fin 4) = 0 → xa.1 ∈ EL)) ↔
            ∃ d ∈ E, (⟨.inr xa⟩ : Q) ≤ d
        constructor
        · rintro ⟨_, hxE⟩
          exact ⟨⟨.inr xa⟩, mem_slot3Lift.2 (hxE rfl), Or.inl rfl⟩
        · rintro ⟨⟨vd⟩, hd, hle⟩
          rw [mem_slot3Lift] at hd
          rcases vd with kd | xd
          · exact False.elim hd
          · rcases hle with hEq | hlt
            · cases hEq; exact ⟨h.hEL_sub hd, fun _ => hd⟩
            · have hxE : xa.1 ∈ EL := h.hEL_down xa.1 xd.1 xa.2 hd hlt
              exact ⟨h.hEL_sub hxE, fun _ => hxE⟩
      · change (xa.1 ∈ lowerDist S ∧ ((1 : Fin 4) = 0 → xa.1 ∈ EL)) ↔ xa.1 ∈ lowerDist S
        simp
      · change (xa.1 ∈ lowerDist S ∧ ((2 : Fin 4) = 0 → xa.1 ∈ EL)) ↔ xa.1 ∈ lowerDist S
        simp
      · change (xa.1 ∈ lowerDist S ∧ ((3 : Fin 4) = 0 → xa.1 ∈ EL)) ↔ xa.1 ∈ lowerDist S
        simp
    · change xa.1 < xb.1 ↔ xa.1 < xb.1; rfl
  have hcard_eq : Fintype.card (Slot4 S EL ER h) = Fintype.card (AddSlot1 Q ⟨.inl 0⟩ E hE) :=
    Fintype.card_congr e
  refine Nat.card_congr
    { toFun := fun L =>
        ⟨(e.symm.trans L.1).trans (finCongr hcard_eq), fun x y hxy => by
          change (L.1 (e.symm x)).val < (L.1 (e.symm y)).val
          exact L.2 ((he_lt (e.symm x) (e.symm y)).2 (by simpa using hxy))⟩
      invFun := fun L =>
        ⟨(e.trans L.1).trans (finCongr hcard_eq.symm), fun x y hxy => by
          change (L.1 (e x)).val < (L.1 (e y)).val
          exact L.2 ((he_lt x y).1 hxy)⟩
      left_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp }

/-- **Left Product Competition on `Slot4`**: if `EL₁ ∪ EL₂ = lowerDist S`, then
`(W(EL₁, ER) - W(D, ER)) * (W(EL₂, ER) - W(D, ER)) ≤ W(D, ER)^2`. -/
theorem slot4_left_product_raw {S EL₁ EL₂ ER : Finset α}
    (h1 : Slot4Spec S EL₁ ER) (h2 : Slot4Spec S EL₂ ER) (hD : Slot4Spec S (lowerDist S) ER)
    (hunion : EL₁ ∪ EL₂ = lowerDist S) :
    ((Nat.card (LinExt (Slot4 S EL₁ ER h1)) : ℝ) -
        (Nat.card (LinExt (Slot4 S (lowerDist S) ER hD)) : ℝ)) *
      ((Nat.card (LinExt (Slot4 S EL₂ ER h2)) : ℝ) -
        (Nat.card (LinExt (Slot4 S (lowerDist S) ER hD)) : ℝ)) ≤
      (Nat.card (LinExt (Slot4 S (lowerDist S) ER hD)) : ℝ) ^ 2 := by
  let Q := Slot3Base S ER hD.hS hD.hER_sub hD.hER_up hD.hDU
  let E1 : Finset Q := slot3Lift EL₁
  let E2 : Finset Q := slot3Lift EL₂
  let ED : Finset Q := slot3Lift (lowerDist S)
  have hE1 := slot3Lift_lt (hS := hD.hS) (hER_sub := hD.hER_sub) (hER_up := hD.hER_up)
    (hDU := hD.hDU) h1.hEL_sub
  have hE2 := slot3Lift_lt (hS := hD.hS) (hER_sub := hD.hER_sub) (hER_up := hD.hER_up)
    (hDU := hD.hDU) h2.hEL_sub
  have hED := slot3Lift_lt (hS := hD.hS) (hER_sub := hD.hER_sub) (hER_up := hD.hER_up)
    (hDU := hD.hDU) (Finset.Subset.rfl : lowerDist S ⊆ lowerDist S)
  have hU : E1 ∪ E2 = ED := by
    ext ⟨v⟩; dsimp only [E1, E2, ED]
    rw [Finset.mem_union, mem_slot3Lift, mem_slot3Lift, mem_slot3Lift]
    rcases v with k | x
    · simp
    · rw [← Finset.mem_union, hunion]
  have hc1 : (Nat.card (LinExt (Slot4 S EL₁ ER h1)) : ℝ) =
      ((Fintype.card Q + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q) : ℝ) *
        polyExpect (gap (⟨.inl 0⟩ : Q) E1) := by
    rw [card_linExt_slot4_eq_addSlot1 h1]; exact card_linExt_addSlot1 (⟨.inl 0⟩ : Q) E1 hE1
  have hc2 : (Nat.card (LinExt (Slot4 S EL₂ ER h2)) : ℝ) =
      ((Fintype.card Q + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q) : ℝ) *
        polyExpect (gap (⟨.inl 0⟩ : Q) E2) := by
    rw [card_linExt_slot4_eq_addSlot1 h2]; exact card_linExt_addSlot1 (⟨.inl 0⟩ : Q) E2 hE2
  have hcD : (Nat.card (LinExt (Slot4 S (lowerDist S) ER hD)) : ℝ) =
      ((Fintype.card Q + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q) : ℝ) *
        polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2)) := by
    rw [card_linExt_slot4_eq_addSlot1 hD, card_linExt_addSlot1 (⟨.inl 0⟩ : Q) ED hED, hU]
  have hprod := marked_gap_rank1_product (⟨.inl 0⟩ : Q) E1 E2 hE1 hE2
  let M : ℝ := ((Fintype.card Q + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q) : ℝ)
  have hM_nn : 0 ≤ M ^ 2 := sq_nonneg M
  rw [hc1, hc2, hcD]
  have hfac : (M * polyExpect (gap (⟨.inl 0⟩ : Q) E1) -
        M * polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2))) *
      (M * polyExpect (gap (⟨.inl 0⟩ : Q) E2) -
        M * polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2))) =
      M ^ 2 * ((polyExpect (gap (⟨.inl 0⟩ : Q) E1) -
          polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2))) *
        (polyExpect (gap (⟨.inl 0⟩ : Q) E2) -
          polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2)))) := by ring
  have hrhs : (M * polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2))) ^ 2 =
      M ^ 2 * polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2)) ^ 2 := by ring
  change (M * polyExpect (gap (⟨.inl 0⟩ : Q) E1) -
        M * polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2))) *
      (M * polyExpect (gap (⟨.inl 0⟩ : Q) E2) -
        M * polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2))) ≤
      (M * polyExpect (gap (⟨.inl 0⟩ : Q) (E1 ∪ E2))) ^ 2
  rw [hfac, hrhs]
  exact mul_le_mul_of_nonneg_left hprod hM_nn

omit [DecidableEq α] in
private lemma slot4Spec_dual {S EL ER : Finset α} (h : Slot4Spec S EL ER) :
    Slot4Spec (S.map OrderDual.toDual.toEmbedding)
      (ER.map OrderDual.toDual.toEmbedding) (EL.map OrderDual.toDual.toEmbedding) := by
  have hld : ∀ x : αᵒᵈ, x ∈ lowerDist (S.map OrderDual.toDual.toEmbedding) ↔
      OrderDual.ofDual x ∈ upperDist S := by
    intro x; simp only [mem_lowerDist, mem_upperDist, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩
      exact ⟨fun hm => hnot ⟨OrderDual.ofDual x, hm, rfl⟩, t, ht, hlt⟩
    · rintro ⟨hnot, t, ht, hlt⟩
      exact ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
        OrderDual.toDual t, ⟨t, ht, rfl⟩, hlt⟩
  have hud : ∀ x : αᵒᵈ, x ∈ upperDist (S.map OrderDual.toDual.toEmbedding) ↔
      OrderDual.ofDual x ∈ lowerDist S := by
    intro x; simp only [mem_upperDist, mem_lowerDist, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩
      exact ⟨fun hm => hnot ⟨OrderDual.ofDual x, hm, rfl⟩, t, ht, hlt⟩
    · rintro ⟨hnot, t, ht, hlt⟩
      exact ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
        OrderDual.toDual t, ⟨t, ht, rfl⟩, hlt⟩
  refine ⟨isDesignatedAntichain_dual h.hS, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (hld _).2 (h.hER_sub hy)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (hud _).2 (h.hEL_sub hy)
  · intro x y hx hy hxy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    have hx' : OrderDual.ofDual x ∉ S := fun hm => hx (Finset.mem_map.2 ⟨_, hm, rfl⟩)
    have hlt : y' < OrderDual.ofDual x := hxy
    exact Finset.mem_map.2 ⟨OrderDual.ofDual x, h.hER_up y' (OrderDual.ofDual x) hy' hx' hlt, rfl⟩
  · intro x y hx hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    have hy' : OrderDual.ofDual y ∉ S := fun hm => hy (Finset.mem_map.2 ⟨_, hm, rfl⟩)
    have hlt : OrderDual.ofDual y < x' := hxy
    exact Finset.mem_map.2 ⟨OrderDual.ofDual y, h.hEL_down (OrderDual.ofDual y) x' hy' hx' hlt, rfl⟩
  · intro d hd u hu
    exact h.hDU (OrderDual.ofDual u) ((hud u).1 hu) (OrderDual.ofDual d) ((hld d).1 hd)

private theorem card_linExt_slot4_dual {S EL ER : Finset α} (h : Slot4Spec S EL ER) :
    Nat.card (LinExt (Slot4 (S.map OrderDual.toDual.toEmbedding)
      (ER.map OrderDual.toDual.toEmbedding) (EL.map OrderDual.toDual.toEmbedding)
      (slot4Spec_dual h))) =
      Nat.card (LinExt (Slot4 S EL ER h)) := by
  let S' := S.map OrderDual.toDual.toEmbedding
  let EL' := ER.map OrderDual.toDual.toEmbedding
  let ER' := EL.map OrderDual.toDual.toEmbedding
  let h' := slot4Spec_dual h
  have hld : ∀ x : αᵒᵈ, x ∈ lowerDist S' ↔ OrderDual.ofDual x ∈ upperDist S := by
    intro x; simp only [S', mem_lowerDist, mem_upperDist, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩
      exact ⟨fun hm => hnot ⟨OrderDual.ofDual x, hm, rfl⟩, t, ht, hlt⟩
    · rintro ⟨hnot, t, ht, hlt⟩
      exact ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
        OrderDual.toDual t, ⟨t, ht, rfl⟩, hlt⟩
  have hud : ∀ x : αᵒᵈ, x ∈ upperDist S' ↔ OrderDual.ofDual x ∈ lowerDist S := by
    intro x; simp only [S', mem_upperDist, mem_lowerDist, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩
      exact ⟨fun hm => hnot ⟨OrderDual.ofDual x, hm, rfl⟩, t, ht, hlt⟩
    · rintro ⟨hnot, t, ht, hlt⟩
      exact ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
        OrderDual.toDual t, ⟨t, ht, rfl⟩, hlt⟩
  let e : Slot4 S' EL' ER' h' ≃ (Slot4 S EL ER h)ᵒᵈ :=
    { toFun := fun a => OrderDual.toDual <| match a.val with
        | .inl k => ⟨.inl k.rev⟩
        | .inr x => ⟨.inr ⟨OrderDual.ofDual x.1, fun hm =>
            x.2 (Finset.mem_map.2 ⟨_, hm, rfl⟩)⟩⟩
      invFun := fun a => match (OrderDual.ofDual a).val with
        | .inl k => ⟨.inl k.rev⟩
        | .inr x => ⟨.inr ⟨OrderDual.toDual x.1, by
            rintro hm; obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 hm
            exact x.2 (by cases hyx; exact hy)⟩⟩
      left_inv := fun ⟨v⟩ => by
        rcases v with k | ⟨x, hx⟩
        · simp [Fin.rev_rev]
        · rfl
      right_inv := fun a => by
        apply OrderDual.ofDual.injective
        change (match (match (OrderDual.ofDual a).val with
          | .inl k => (⟨.inl k.rev⟩ : Slot4 S' EL' ER' h')
          | .inr x => ⟨.inr ⟨OrderDual.toDual x.1, _⟩⟩).val with
          | .inl k => (⟨.inl k.rev⟩ : Slot4 S EL ER h)
          | .inr x => ⟨.inr ⟨OrderDual.ofDual x.1, _⟩⟩) = OrderDual.ofDual a
        cases ha : OrderDual.ofDual a with
        | mk v =>
          rcases v with k | ⟨x, hx⟩
          · simp [Fin.rev_rev]
          · rfl }
  have he_lt : ∀ a b : Slot4 S' EL' ER' h', a < b ↔ e a < e b := by
    intro ⟨va⟩ ⟨vb⟩
    rcases va with ka | ⟨xa, hxa⟩ <;> rcases vb with kb | ⟨xb, hxb⟩
    · change ka < kb ↔ kb.rev < ka.rev
      exact Fin.rev_lt_rev.symm
    · change (xb ∈ upperDist S' ∧ (ka = 3 → xb ∈ ER')) ↔
          (OrderDual.ofDual xb ∈ lowerDist S ∧ (ka.rev = 0 → OrderDual.ofDual xb ∈ EL))
      have hk : ka = 3 ↔ ka.rev = 0 := by fin_cases ka <;> decide
      have hm : xb ∈ ER' ↔ OrderDual.ofDual xb ∈ EL := by
        simp only [ER', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, hy, hyx⟩ => by cases hyx; exact hy, fun hx => ⟨_, hx, rfl⟩⟩
      rw [hud xb, hk, hm]
    · change (xa ∈ lowerDist S' ∧ (kb = 0 → xa ∈ EL')) ↔
          (OrderDual.ofDual xa ∈ upperDist S ∧ (kb.rev = 3 → OrderDual.ofDual xa ∈ ER))
      have hk : kb = 0 ↔ kb.rev = 3 := by fin_cases kb <;> decide
      have hm : xa ∈ EL' ↔ OrderDual.ofDual xa ∈ ER := by
        simp only [EL', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, hy, hyx⟩ => by cases hyx; exact hy, fun hx => ⟨_, hx, rfl⟩⟩
      rw [hld xa, hk, hm]
    · change xa < xb ↔ OrderDual.ofDual xb < OrderDual.ofDual xa; rfl
  have hcard_eq : Fintype.card (Slot4 S' EL' ER' h') = Fintype.card (Slot4 S EL ER h)ᵒᵈ :=
    Fintype.card_congr e
  have h1 : Nat.card (LinExt (Slot4 S' EL' ER' h')) =
      Nat.card (LinExt (Slot4 S EL ER h)ᵒᵈ) :=
    Nat.card_congr
      { toFun := fun L =>
          ⟨(e.symm.trans L.1).trans (finCongr hcard_eq), fun x y hxy => by
            change (L.1 (e.symm x)).val < (L.1 (e.symm y)).val
            exact L.2 ((he_lt (e.symm x) (e.symm y)).2 (by simpa using hxy))⟩
        invFun := fun L =>
          ⟨(e.trans L.1).trans (finCongr hcard_eq.symm), fun x y hxy => by
            change (L.1 (e x)).val < (L.1 (e y)).val
            exact L.2 ((he_lt x y).1 hxy)⟩
        left_inv := fun L => by
          apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
          change (L.1 (e.symm (e x))).val = (L.1 x).val
          rw [e.symm_apply_apply]
        right_inv := fun L => by
          apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
          change (L.1 (e (e.symm x))).val = (L.1 x).val
          rw [e.apply_symm_apply] }
  rw [h1]
  exact (Nat.card_congr (linExtDualEquiv (α := Slot4 S EL ER h))).symm

omit [DecidableEq α] in
private lemma map_upperDist_toDual (S : Finset α) :
    (upperDist S).map OrderDual.toDual.toEmbedding =
      lowerDist (S.map OrderDual.toDual.toEmbedding) := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_upperDist, mem_lowerDist]
  constructor
  · rintro ⟨y, ⟨hnot, t, ht, hty⟩, rfl⟩
    exact ⟨by rintro ⟨z, hz, hzy⟩; exact hnot (by cases hzy; exact hz),
      OrderDual.toDual t, ⟨t, ht, rfl⟩, hty⟩
  · rintro ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩
    exact ⟨OrderDual.ofDual x, ⟨fun hm => hnot ⟨OrderDual.ofDual x, hm, rfl⟩, t, ht, hlt⟩, rfl⟩

/-- **Right Product Competition on `Slot4`** (dual of `slot4_left_product_raw`). -/
theorem slot4_right_product_raw {S EL ER₁ ER₂ : Finset α}
    (h1 : Slot4Spec S EL ER₁) (h2 : Slot4Spec S EL ER₂) (hU : Slot4Spec S EL (upperDist S))
    (hunion : ER₁ ∪ ER₂ = upperDist S) :
    ((Nat.card (LinExt (Slot4 S EL ER₁ h1)) : ℝ) -
        (Nat.card (LinExt (Slot4 S EL (upperDist S) hU)) : ℝ)) *
      ((Nat.card (LinExt (Slot4 S EL ER₂ h2)) : ℝ) -
        (Nat.card (LinExt (Slot4 S EL (upperDist S) hU)) : ℝ)) ≤
      (Nat.card (LinExt (Slot4 S EL (upperDist S) hU)) : ℝ) ^ 2 := by
  have hmapU := map_upperDist_toDual S
  have hunion' : ER₁.map OrderDual.toDual.toEmbedding ∪ ER₂.map OrderDual.toDual.toEmbedding =
      lowerDist (S.map OrderDual.toDual.toEmbedding) := by
    rw [← Finset.map_union, hunion, hmapU]
  have hD' : Slot4Spec (S.map OrderDual.toDual.toEmbedding)
      (lowerDist (S.map OrderDual.toDual.toEmbedding)) (EL.map OrderDual.toDual.toEmbedding) := by
    have htmp := slot4Spec_dual hU; rwa [hmapU] at htmp
  have hraw := slot4_left_product_raw (slot4Spec_dual h1) (slot4Spec_dual h2) hD' hunion'
  have heqU : Nat.card (LinExt (Slot4 (S.map OrderDual.toDual.toEmbedding)
        (lowerDist (S.map OrderDual.toDual.toEmbedding))
        (EL.map OrderDual.toDual.toEmbedding) hD')) =
      Nat.card (LinExt (Slot4 S EL (upperDist S) hU)) :=
    (card_linExt_slot4_congr hD' (slot4Spec_dual hU) hmapU.symm rfl).trans
      (card_linExt_slot4_dual hU)
  rw [card_linExt_slot4_dual h1, card_linExt_slot4_dual h2, heqU] at hraw
  exact hraw

/-- **Left Excursion-Rotation Bound** (`balance-four-neutral-small-side.md`):
`Nat.card (LinExt (Slot4 S EL ER h)) ≤`
`(1 + (lowerDist S \ EL).card) * Nat.card (LinExt (Slot4 S D ER hD))`. -/
theorem slot4_left_rotation_bound {S EL ER : Finset α}
    (h : Slot4Spec S EL ER) (hD : Slot4Spec S (lowerDist S) ER) :
    Nat.card (LinExt (Slot4 S EL ER h)) ≤
      (1 + (lowerDist S \ EL).card) * Nat.card (LinExt (Slot4 S (lowerDist S) ER hD)) := by
  classical
  let A := Slot4 S EL ER h
  let B := Slot4 S (lowerDist S) ER hD
  let d := (lowerDist S \ EL).card
  let n := Fintype.card A
  have hn : Fintype.card B = n := Fintype.card_congr
    { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let castAB : A ≃ B :=
    { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let excSet (L : LinExt A) : Finset (Fin n) :=
    Finset.univ.filter fun p =>
      let a := L.1.symm p
      a = ⟨.inl 0⟩ ∨ (∃ x : {x : α // x ∉ S}, a = ⟨.inr x⟩ ∧ x.1 ∈ lowerDist S ∧
        L.1 ⟨.inl 0⟩ < p)
  have hexc_mem0 : ∀ L : LinExt A, L.1 ⟨.inl 0⟩ ∈ excSet L := fun L => by simp [excSet]
  have hexc_card_le : ∀ L : LinExt A, (excSet L).card ≤ d + 1 := by
    intro L
    have hsub : excSet L ⊆ insert (L.1 ⟨.inl 0⟩)
        ((lowerDist S \ EL).attach.image fun x =>
          L.1 ⟨.inr ⟨x.1, (mem_lowerDist.1 (Finset.mem_sdiff.1 x.2).1).1⟩⟩) := by
      intro p hp
      simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with h0 | ⟨x, hx, hxD, hlt⟩
      · exact Finset.mem_insert.2 (Or.inl (by rw [← h0, Equiv.apply_symm_apply]))
      · apply Finset.mem_insert_of_mem
        have hxnotEL : x.1 ∉ EL := fun hEL => by
          have h1 : (⟨.inr x⟩ : A) < ⟨.inl 0⟩ := ⟨hxD, fun _ => hEL⟩
          have h2 : L.1 ⟨.inr x⟩ < L.1 ⟨.inl 0⟩ := L.2 h1
          have hp_eq : L.1 ⟨.inr x⟩ = p := by rw [← hx, Equiv.apply_symm_apply]
          exact lt_asymm (hp_eq ▸ hlt) h2
        refine Finset.mem_image.2
          ⟨⟨x.1, Finset.mem_sdiff.2 ⟨hxD, hxnotEL⟩⟩, Finset.mem_attach _ _, ?_⟩
        rw [← hx, Equiv.apply_symm_apply]
    calc (excSet L).card
        ≤ (insert (L.1 ⟨.inl 0⟩) ((lowerDist S \ EL).attach.image _)).card :=
            Finset.card_le_card hsub
      _ ≤ ((lowerDist S \ EL).attach.image _).card + 1 := Finset.card_insert_le _ _
      _ ≤ (lowerDist S \ EL).attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = d + 1 := by rw [Finset.card_attach]
  have hexc_pos : ∀ L : LinExt A, 0 < (excSet L).card := fun L =>
    Finset.card_pos.2 ⟨L.1 ⟨.inl 0⟩, hexc_mem0 L⟩
  -- Cyclic left shift on a nonempty sorted finite set `E : Finset (Fin n)`:
  let rotPos (E : Finset (Fin n)) (hE : 0 < E.card) : Equiv.Perm (Fin n) :=
    let k := E.card
    let iso := E.orderIsoOfFin rfl
    let cyc : Equiv.Perm (Fin k) :=
      { toFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hE⟩
        invFun := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hE⟩
        left_inv := fun ⟨i, hi⟩ => Fin.ext (by
          dsimp only
          rcases i with _ | i
          · have h1 : (0 + k - 1) % k = k - 1 := by
              rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self]
          · have h1 : (i + 1 + k - 1) % k = i := by
              rw [show i + 1 + k - 1 = i + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, Nat.mod_eq_of_lt hi])
        right_inv := fun ⟨i, hi⟩ => Fin.ext (by
          dsimp only
          by_cases hlast : i + 1 = k
          · rw [hlast, Nat.mod_self, show 0 + k - 1 = k - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : i + 1 < k),
              show i + 1 + k - 1 = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]) }
    { toFun := fun p => if hp : p ∈ E then (iso (cyc (iso.symm ⟨p, hp⟩))).1 else p
      invFun := fun p => if hp : p ∈ E then (iso (cyc.symm (iso.symm ⟨p, hp⟩))).1 else p
      left_inv := fun p => by
        by_cases hp : p ∈ E
        · have hmem : (iso (cyc (iso.symm ⟨p, hp⟩))).1 ∈ E := (iso _).2
          simp only [hp, hmem, ↓reduceDIte]
          have heq : (⟨(iso (cyc (iso.symm ⟨p, hp⟩))).1, hmem⟩ : E) =
              iso (cyc (iso.symm ⟨p, hp⟩)) := Subtype.ext rfl
          rw [heq, iso.symm_apply_apply, cyc.symm_apply_apply, iso.apply_symm_apply]
        · simp [hp]
      right_inv := fun p => by
        by_cases hp : p ∈ E
        · have hmem : (iso (cyc.symm (iso.symm ⟨p, hp⟩))).1 ∈ E := (iso _).2
          simp only [hp, hmem, ↓reduceDIte]
          have heq : (⟨(iso (cyc.symm (iso.symm ⟨p, hp⟩))).1, hmem⟩ : E) =
              iso (cyc.symm (iso.symm ⟨p, hp⟩)) := Subtype.ext rfl
          rw [heq, iso.symm_apply_apply, cyc.apply_symm_apply, iso.apply_symm_apply]
        · simp [hp] }
  have hrot_min_idx : ∀ (E : Finset (Fin n)) (hE : 0 < E.card) (p₀ : Fin n) (hp₀ : p₀ ∈ E),
      (∀ p ∈ E, p₀ ≤ p) → (E.orderIsoOfFin rfl).symm ⟨p₀, hp₀⟩ = ⟨0, hE⟩ := by
    intro E hE p₀ hp₀ hmin
    let iso := E.orderIsoOfFin rfl
    have h1 : (iso ⟨0, hE⟩).1 ∈ E := (iso ⟨0, hE⟩).2
    have h2 : p₀ ≤ (iso ⟨0, hE⟩).1 := hmin _ h1
    have h3 : (iso ⟨0, hE⟩).1 ≤ p₀ := by
      have hle0 : (⟨0, hE⟩ : Fin E.card) ≤ iso.symm ⟨p₀, hp₀⟩ := Fin.le_def.2 (Nat.zero_le _)
      have hm := iso.monotone hle0
      rw [iso.apply_symm_apply] at hm
      exact hm
    have hEq : iso ⟨0, hE⟩ = ⟨p₀, hp₀⟩ := Subtype.ext (le_antisymm h3 h2)
    have hEq' : (⟨0, hE⟩ : Fin E.card) = iso.symm ⟨p₀, hp₀⟩ := by
      rw [← hEq, iso.symm_apply_apply]
    exact hEq'.symm
  have hrot_min : ∀ (E : Finset (Fin n)) (hE : 0 < E.card) (p₀ : Fin n) (hp₀ : p₀ ∈ E),
      (∀ p ∈ E, p₀ ≤ p) → ∀ p ∈ E, p ≤ rotPos E hE p₀ := by
    intro E hE p₀ hp₀ hmin p hp
    let iso := E.orderIsoOfFin rfl
    have hidx0 := hrot_min_idx E hE p₀ hp₀ hmin
    have hval0 : rotPos E hE p₀ = (iso ⟨E.card - 1, by omega⟩).1 := by
      dsimp only [rotPos]; simp only [Equiv.coe_fn_mk, hp₀, ↓reduceDIte, hidx0]
      congr 2; apply Fin.ext; dsimp only; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hval0]
    have hlt := (iso.symm ⟨p, hp⟩).isLt
    have hle : iso.symm ⟨p, hp⟩ ≤ ⟨E.card - 1, by omega⟩ :=
      Fin.le_def.2 (show (iso.symm ⟨p, hp⟩).val ≤ E.card - 1 by omega)
    have hm := iso.monotone hle
    rw [iso.apply_symm_apply] at hm
    exact hm
  have hrot_mem : ∀ (E : Finset (Fin n)) (hE : 0 < E.card) (p : Fin n),
      p ∈ E → rotPos E hE p ∈ E := fun E hE p hp => by
    dsimp only [rotPos]; simp only [Equiv.coe_fn_mk, hp, ↓reduceDIte]
    exact (E.orderIsoOfFin rfl _).2
  have hrot_nonmin_lt : ∀ (E : Finset (Fin n)) (hE : 0 < E.card) (p₀ : Fin n) (hp₀ : p₀ ∈ E),
      (∀ p ∈ E, p₀ ≤ p) → ∀ p ∈ E, p ≠ p₀ → rotPos E hE p < p := by
    intro E hE p₀ hp₀ hmin p hp hne
    let iso := E.orderIsoOfFin rfl
    have hidx0 := hrot_min_idx E hE p₀ hp₀ hmin
    have hpos_i : 0 < (iso.symm ⟨p, hp⟩).val := by
      by_contra h0; push Not at h0
      have hi0 : iso.symm ⟨p, hp⟩ = ⟨0, hE⟩ :=
        Fin.ext (show (iso.symm ⟨p, hp⟩).val = 0 by omega)
      have heq : (⟨p, hp⟩ : E) = ⟨p₀, hp₀⟩ := iso.symm.injective (hi0.trans hidx0.symm)
      exact hne (congrArg Subtype.val heq)
    have hval : rotPos E hE p = (iso ⟨(iso.symm ⟨p, hp⟩).val - 1, by
        have := (iso.symm ⟨p, hp⟩).isLt; omega⟩).1 := by
      dsimp only [rotPos]; simp only [Equiv.coe_fn_mk, hp, ↓reduceDIte]
      congr 2; apply Fin.ext; dsimp only
      have hi := (iso.symm ⟨p, hp⟩).isLt
      rw [show (iso.symm ⟨p, hp⟩).val + E.card - 1 = ((iso.symm ⟨p, hp⟩).val - 1) + E.card by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    have hlt_i : (⟨(iso.symm ⟨p, hp⟩).val - 1, by
        have := (iso.symm ⟨p, hp⟩).isLt; omega⟩ : Fin E.card) < iso.symm ⟨p, hp⟩ :=
      Fin.lt_def.2 (show (iso.symm ⟨p, hp⟩).val - 1 < (iso.symm ⟨p, hp⟩).val by omega)
    have hm := iso.strictMono hlt_i
    rw [iso.apply_symm_apply] at hm
    exact hm
  have hrot_mono_gt : ∀ (E : Finset (Fin n)) (hE : 0 < E.card) (p₀ : Fin n) (hp₀ : p₀ ∈ E),
      (∀ p ∈ E, p₀ ≤ p) → ∀ p q, p ∈ E → q ∈ E → p₀ < p → p < q →
        rotPos E hE p < rotPos E hE q := by
    intro E hE p₀ hp₀ hmin p q hp hq hp0 hpq
    let iso := E.orderIsoOfFin rfl
    have hidx0 := hrot_min_idx E hE p₀ hp₀ hmin
    have hpi : 0 < (iso.symm ⟨p, hp⟩).val := by
      have : iso.symm ⟨p₀, hp₀⟩ < iso.symm ⟨p, hp⟩ :=
        iso.symm.strictMono (show (⟨p₀, hp₀⟩ : E) < ⟨p, hp⟩ from hp0)
      rw [hidx0] at this; exact this
    have hpqi : (iso.symm ⟨p, hp⟩).val < (iso.symm ⟨q, hq⟩).val :=
      iso.symm.strictMono (show (⟨p, hp⟩ : E) < ⟨q, hq⟩ from hpq)
    have hvp : rotPos E hE p = (iso ⟨(iso.symm ⟨p, hp⟩).val - 1, by
        have := (iso.symm ⟨p, hp⟩).isLt; omega⟩).1 := by
      dsimp only [rotPos]; simp only [Equiv.coe_fn_mk, hp, ↓reduceDIte]
      congr 2; apply Fin.ext; dsimp only
      have hi := (iso.symm ⟨p, hp⟩).isLt
      rw [show (iso.symm ⟨p, hp⟩).val + E.card - 1 = ((iso.symm ⟨p, hp⟩).val - 1) + E.card by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hvq : rotPos E hE q = (iso ⟨(iso.symm ⟨q, hq⟩).val - 1, by
        have := (iso.symm ⟨q, hq⟩).isLt; omega⟩).1 := by
      dsimp only [rotPos]; simp only [Equiv.coe_fn_mk, hq, ↓reduceDIte]
      congr 2; apply Fin.ext; dsimp only
      have hi := (iso.symm ⟨q, hq⟩).isLt
      rw [show (iso.symm ⟨q, hq⟩).val + E.card - 1 = ((iso.symm ⟨q, hq⟩).val - 1) + E.card by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hvp, hvq]
    exact iso.strictMono (Fin.lt_def.2
      (show (iso.symm ⟨p, hp⟩).val - 1 < (iso.symm ⟨q, hq⟩).val - 1 by omega))
  let rotExt (L : LinExt A) : LinExt B :=
    let E := excSet L
    let hE := hexc_pos L
    let π := rotPos E hE
    let eB : B ≃ Fin (Fintype.card B) := ((castAB.symm.trans L.1).trans π).trans (finCongr hn.symm)
    ⟨eB, by
      intro x y hxy
      change π (L.1 (castAB.symm x)) < π (L.1 (castAB.symm y))
      have hmin : ∀ p ∈ E, L.1 ⟨.inl 0⟩ ≤ p := by
        intro p hp
        simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with h0 | ⟨_, _, _, hlt⟩
        · rw [← h0, Equiv.apply_symm_apply]
        · exact hlt.le
      have hlt_D_s1 : ∀ p ∈ E, p < L.1 ⟨.inl 1⟩ := by
        intro p hp
        simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with h0 | ⟨z, hz, hzD, _⟩
        · have : p = L.1 ⟨.inl 0⟩ := by rw [← h0, Equiv.apply_symm_apply]
          rw [this]; exact L.2 (show (0 : Fin 4) < 1 by decide)
        · have : p = L.1 ⟨.inr z⟩ := by rw [← hz, Equiv.apply_symm_apply]
          rw [this]
          exact L.2 (show (⟨.inr z⟩ : A) < ⟨.inl 1⟩ from
            ⟨hzD, fun h0 => False.elim ((by decide : (1 : Fin 4) ≠ 0) h0)⟩)
      have hnot_E_fix : ∀ p, p ∉ E → π p = p := fun p hp => by dsimp only [π, rotPos]; simp [hp]
      rcases x with ⟨vx⟩; rcases y with ⟨vy⟩
      change π (L.1 ⟨vx⟩) < π (L.1 ⟨vy⟩)
      rcases vx with kx | xx <;> rcases vy with ky | xy
      · have hltA : (⟨.inl kx⟩ : A) < ⟨.inl ky⟩ := hxy
        have hky0 : ky ≠ 0 := (lt_of_le_of_lt (Fin.zero_le kx) hxy).ne'
        have hynotE : L.1 ⟨.inl ky⟩ ∉ E := by
          simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply, not_or, not_exists, not_and]
          refine ⟨fun hEq => hky0 (by cases hEq; rfl), fun z hz _ _ => by cases hz⟩
        rw [hnot_E_fix _ hynotE]
        by_cases hkx0 : kx = 0
        · subst hkx0
          have hmem : π (L.1 ⟨.inl 0⟩) ∈ E := hrot_mem E hE _ (hexc_mem0 L)
          have hlt1 : π (L.1 ⟨.inl 0⟩) < L.1 ⟨.inl 1⟩ := hlt_D_s1 _ hmem
          have hle1y : L.1 ⟨.inl 1⟩ ≤ L.1 ⟨.inl ky⟩ := by
            have : (1 : Fin 4) ≤ ky := by
              have hlt : (0 : ℕ) < ky.val := hxy; exact Fin.le_def.2 (by omega)
            rcases eq_or_lt_of_le this with rfl | hlt
            · exact le_rfl
            · exact (L.2 (show (⟨.inl 1⟩ : A) < ⟨.inl ky⟩ from hlt)).le
          exact lt_of_lt_of_le hlt1 hle1y
        · have hxnotE : L.1 ⟨.inl kx⟩ ∉ E := by
            simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply, not_or, not_exists, not_and]
            refine ⟨fun hEq => hkx0 (by cases hEq; rfl), fun z hz _ _ => by cases hz⟩
          rw [hnot_E_fix _ hxnotE]; exact L.2 hltA
      · have hltA : (⟨.inl kx⟩ : A) < ⟨.inr xy⟩ := hxy
        have hynotE : L.1 ⟨.inr xy⟩ ∉ E := by
          simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply, not_or, not_exists, not_and]
          refine ⟨fun hEq => (by cases hEq), fun z hz hzD _ => ?_⟩
          have hzx : z = xy := by cases hz; rfl
          exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist h.hS) (hzx ▸ hzD) hxy.1
        rw [hnot_E_fix _ hynotE]
        by_cases hkx0 : kx = 0
        · subst hkx0
          have hmem : π (L.1 ⟨.inl 0⟩) ∈ E := hrot_mem E hE _ (hexc_mem0 L)
          have hlt1 : π (L.1 ⟨.inl 0⟩) < L.1 ⟨.inl 1⟩ := hlt_D_s1 _ hmem
          have h1y : L.1 ⟨.inl 1⟩ < L.1 ⟨.inr xy⟩ :=
            L.2 (show (⟨.inl 1⟩ : A) < ⟨.inr xy⟩ from
              ⟨hxy.1, fun h0 => False.elim ((by decide : (1 : Fin 4) ≠ 3) h0)⟩)
          exact hlt1.trans h1y
        · have hxnotE : L.1 ⟨.inl kx⟩ ∉ E := by
            simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply, not_or, not_exists, not_and]
            refine ⟨fun hEq => hkx0 (by cases hEq; rfl), fun z hz _ _ => by cases hz⟩
          rw [hnot_E_fix _ hxnotE]; exact L.2 hltA
      · have hxxD : xx.1 ∈ lowerDist S := hxy.1
        by_cases hky0 : ky = 0
        · subst hky0
          by_cases hxE : L.1 ⟨.inr xx⟩ ∈ E
          · have hle : L.1 ⟨.inr xx⟩ ≤ π (L.1 ⟨.inl 0⟩) := hrot_min E hE _ (hexc_mem0 L) hmin _ hxE
            have hne : L.1 ⟨.inr xx⟩ ≠ L.1 ⟨.inl 0⟩ := fun hEq => by
              have := L.1.injective hEq; cases this
            exact (hrot_nonmin_lt E hE _ (hexc_mem0 L) hmin _ hxE hne).trans_le hle
          · rw [hnot_E_fix _ hxE]
            have hlt0 : L.1 ⟨.inr xx⟩ < L.1 ⟨.inl 0⟩ := by
              by_contra hge; push Not at hge
              have hne : L.1 ⟨.inr xx⟩ ≠ L.1 ⟨.inl 0⟩ := fun hEq => by
                have := L.1.injective hEq; cases this
              exact hxE (by
                simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.symm_apply_apply]
                exact Or.inr ⟨xx, rfl, hxxD, lt_of_le_of_ne hge hne.symm⟩)
            exact hlt0.trans_le (hrot_min E hE _ (hexc_mem0 L) hmin _ (hexc_mem0 L))
        · have hynotE : L.1 ⟨.inl ky⟩ ∉ E := by
            simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply, not_or, not_exists, not_and]
            refine ⟨fun hEq => hky0 (by cases hEq; rfl), fun z hz _ _ => by cases hz⟩
          rw [hnot_E_fix _ hynotE]
          have hltA : L.1 ⟨.inr xx⟩ < L.1 ⟨.inl ky⟩ :=
            L.2 (show (⟨.inr xx⟩ : A) < ⟨.inl ky⟩ from ⟨hxxD, fun hk => False.elim (hky0 hk)⟩)
          by_cases hxE : L.1 ⟨.inr xx⟩ ∈ E
          · have hne : L.1 ⟨.inr xx⟩ ≠ L.1 ⟨.inl 0⟩ := fun hEq => by
              have := L.1.injective hEq; cases this
            exact (hrot_nonmin_lt E hE _ (hexc_mem0 L) hmin _ hxE hne).trans hltA
          · rw [hnot_E_fix _ hxE]; exact hltA
      · have hltA : L.1 ⟨.inr xx⟩ < L.1 ⟨.inr xy⟩ := L.2 (show (⟨.inr xx⟩ : A) < ⟨.inr xy⟩ from hxy)
        by_cases hyE : L.1 ⟨.inr xy⟩ ∈ E
        · have hyD : xy.1 ∈ lowerDist S := by
            simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply] at hyE
            rcases hyE with hEq | ⟨z, hz, hzD, _⟩
            · cases hEq
            · cases hz; exact hzD
          have hxD : xx.1 ∈ lowerDist S := lowerDist_downward xx.2 hyD hxy
          by_cases hxE : L.1 ⟨.inr xx⟩ ∈ E
          · have hxgt : L.1 ⟨.inl 0⟩ < L.1 ⟨.inr xx⟩ := by
              simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply] at hxE
              rcases hxE with hEq | ⟨_, _, _, hlt⟩
              · cases hEq
              · exact hlt
            exact hrot_mono_gt E hE _ (hexc_mem0 L) hmin _ _ hxE hyE hxgt hltA
          · rw [hnot_E_fix _ hxE]
            have hlt0 : L.1 ⟨.inr xx⟩ < L.1 ⟨.inl 0⟩ := by
              by_contra hge; push Not at hge
              have hne : L.1 ⟨.inr xx⟩ ≠ L.1 ⟨.inl 0⟩ := fun hEq => by
                have := L.1.injective hEq; cases this
              exact hxE (by
                simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.symm_apply_apply]
                exact Or.inr ⟨xx, rfl, hxD, lt_of_le_of_ne hge hne.symm⟩)
            exact hlt0.trans_le (hmin _ (hrot_mem E hE _ hyE))
        · rw [hnot_E_fix _ hyE]
          by_cases hxE : L.1 ⟨.inr xx⟩ ∈ E
          · have hne : L.1 ⟨.inr xx⟩ ≠ L.1 ⟨.inl 0⟩ := fun hEq => by
              have := L.1.injective hEq; cases this
            exact (hrot_nonmin_lt E hE _ (hexc_mem0 L) hmin _ hxE hne).trans hltA
          · rw [hnot_E_fix _ hxE]; exact hltA⟩
  let Φ : LinExt A → Fin (d + 1) × LinExt B := fun L =>
    (⟨(excSet L).card - 1, by have := hexc_card_le L; have := hexc_pos L; omega⟩, rotExt L)
  have hΦ_inj : Function.Injective Φ := by
    intro L₁ L₂ hEq
    have hcard_eq : (excSet L₁).card = (excSet L₂).card := by
      have h1 : (Φ L₁).1.val = (Φ L₂).1.val := congrArg (fun p => p.1.val) hEq
      have hp1 := hexc_pos L₁; have hp2 := hexc_pos L₂
      dsimp only [Φ] at h1; omega
    have hrot_eq : rotExt L₁ = rotExt L₂ := congrArg Prod.snd hEq
    have hexc_char : ∀ (L : LinExt A),
        let E := excSet L
        let π := rotPos E (hexc_pos L)
        let p0 := π (L.1 ⟨.inl 0⟩)
        let Dpos : Finset (Fin n) := Finset.univ.filter fun p =>
          ∃ x : {x : α // x ∉ S}, (rotExt L).1.symm (finCongr hn.symm p) = ⟨.inr x⟩ ∧
            x.1 ∈ lowerDist S
        (E.erase p0) ⊆ Dpos ∧
          (∀ p ∈ Dpos \ (E.erase p0), ∀ q ∈ E.erase p0, p < q) ∧
          p0 = finCongr hn ((rotExt L).1 ⟨.inl 0⟩) := by
      intro L E π p0 Dpos
      have hmin : ∀ p ∈ E, L.1 ⟨.inl 0⟩ ≤ p := by
        intro p hp
        simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with h0 | ⟨_, _, _, hlt⟩
        · rw [← h0, Equiv.apply_symm_apply]
        · exact hlt.le
      have hp0_eq : p0 = finCongr hn ((rotExt L).1 ⟨.inl 0⟩) := by
        dsimp only [p0, rotExt]; simp only [Equiv.trans_apply]; rfl
      have hsub : E.erase p0 ⊆ Dpos := by
        intro p hp
        obtain ⟨hne, hpE⟩ := Finset.mem_erase.1 hp
        have hpreE : π.symm p ∈ E := by
          dsimp only [π, rotPos]; simp only [Equiv.coe_fn_symm_mk, hpE, ↓reduceDIte]
          exact (E.orderIsoOfFin rfl _).2
        have hpre_ne0 : π.symm p ≠ L.1 ⟨.inl 0⟩ := fun h0 => hne (by
          rw [← Equiv.apply_symm_apply π p, h0])
        simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpreE
        rcases hpreE with h0 | ⟨x, hx, hxD, _⟩
        · exact False.elim (hpre_ne0 (by rw [← h0, Equiv.apply_symm_apply]))
        · simp only [Dpos, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨x, ?_, hxD⟩
          dsimp only [rotExt]
          rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_trans_apply,
            Equiv.symm_trans_apply]
          change castAB (L.1.symm (π.symm p)) = ⟨.inr x⟩
          rw [hx]; rfl
      have hsep : ∀ p ∈ Dpos \ (E.erase p0), ∀ q ∈ E.erase p0, p < q := by
        intro p hp q hq
        obtain ⟨hpD, hpnot⟩ := Finset.mem_sdiff.1 hp
        have hqE : q ∈ E := (Finset.mem_erase.1 hq).2
        have hpnotE : p ∉ E := by
          intro hpE
          by_cases hpp0 : p = p0
          · subst hpp0
            simp only [Dpos, Finset.mem_filter, Finset.mem_univ, true_and] at hpD
            obtain ⟨x, hx, _⟩ := hpD
            have h1 : (rotExt L).1.symm (finCongr hn.symm p0) = ⟨.inl 0⟩ := by
              rw [hp0_eq]; simp
            rw [h1] at hx; cases hx
          · exact hpnot (Finset.mem_erase.2 ⟨hpp0, hpE⟩)
        have hfix : π.symm p = p := by dsimp only [π, rotPos]; simp [hpnotE]
        simp only [Dpos, Finset.mem_filter, Finset.mem_univ, true_and] at hpD
        obtain ⟨x, hx, hxD⟩ := hpD
        have hLx : L.1.symm p = ⟨.inr x⟩ := by
          dsimp only [rotExt] at hx
          rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_trans_apply,
            Equiv.symm_trans_apply] at hx
          change castAB (L.1.symm (π.symm p)) = castAB ⟨.inr x⟩ at hx
          rw [hfix] at hx
          exact castAB.injective hx
        have hplt0 : p < L.1 ⟨.inl 0⟩ := by
          by_contra hge; push Not at hge
          have hne : p ≠ L.1 ⟨.inl 0⟩ := fun h0 => by
            have := congrArg L.1.symm h0; rw [hLx, Equiv.symm_apply_apply] at this; cases this
          exact hpnotE (by
            simp only [E, excSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr ⟨x, hLx, hxD, lt_of_le_of_ne hge hne.symm⟩)
        exact lt_of_lt_of_le hplt0 (hmin q hqE)
      exact ⟨hsub, hsep, hp0_eq⟩
    have hc1 := hexc_char L₁
    have hc2 := hexc_char L₂
    have hp0_same : rotPos (excSet L₁) (hexc_pos L₁) (L₁.1 ⟨.inl 0⟩) =
        rotPos (excSet L₂) (hexc_pos L₂) (L₂.1 ⟨.inl 0⟩) := by
      rw [hc1.2.2, hc2.2.2, hrot_eq]
    have hE_eq : excSet L₁ = excSet L₂ := by
      let p0 := rotPos (excSet L₁) (hexc_pos L₁) (L₁.1 ⟨.inl 0⟩)
      have hp01 : p0 ∈ excSet L₁ := hrot_mem _ (hexc_pos L₁) _ (hexc_mem0 L₁)
      have hp02 : p0 ∈ excSet L₂ := by
        dsimp only [p0]; rw [hp0_same]; exact hrot_mem _ (hexc_pos L₂) _ (hexc_mem0 L₂)
      have hsub2 : (excSet L₂).erase p0 ⊆ Finset.univ.filter fun p =>
          ∃ x : {x : α // x ∉ S}, (rotExt L₂).1.symm (finCongr hn.symm p) = ⟨.inr x⟩ ∧
            x.1 ∈ lowerDist S := by
        dsimp only [p0]; rw [hp0_same]; exact hc2.1
      have hsep2 : ∀ p ∈ (Finset.univ.filter fun p =>
            ∃ x : {x : α // x ∉ S}, (rotExt L₂).1.symm (finCongr hn.symm p) = ⟨.inr x⟩ ∧
              x.1 ∈ lowerDist S) \ (excSet L₂).erase p0,
          ∀ q ∈ (excSet L₂).erase p0, p < q := by
        dsimp only [p0]; rw [hp0_same]; exact hc2.2.1
      have herase_eq : (excSet L₁).erase p0 = (excSet L₂).erase p0 := by
        have hcard_er : ((excSet L₁).erase p0).card = ((excSet L₂).erase p0).card := by
          rw [Finset.card_erase_of_mem hp01, Finset.card_erase_of_mem hp02, hcard_eq]
        by_contra hne
        have hdiff1 : ∃ a ∈ (excSet L₁).erase p0, a ∉ (excSet L₂).erase p0 := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall hcard_er.ge)
        have hdiff2 : ∃ b ∈ (excSet L₂).erase p0, b ∉ (excSet L₁).erase p0 := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall hcard_er.le).symm
        obtain ⟨a, ha1, ha2⟩ := hdiff1
        obtain ⟨b, hb2, hb1⟩ := hdiff2
        have haD : a ∈ Finset.univ.filter fun p =>
            ∃ x : {x : α // x ∉ S}, (rotExt L₂).1.symm (finCongr hn.symm p) = ⟨.inr x⟩ ∧
              x.1 ∈ lowerDist S := hrot_eq ▸ hc1.1 ha1
        have hbD : b ∈ Finset.univ.filter fun p =>
            ∃ x : {x : α // x ∉ S}, (rotExt L₁).1.symm (finCongr hn.symm p) = ⟨.inr x⟩ ∧
              x.1 ∈ lowerDist S := hrot_eq.symm ▸ hsub2 hb2
        have hab : a < b := hsep2 a (Finset.mem_sdiff.2 ⟨haD, ha2⟩) b hb2
        have hba : b < a := hc1.2.1 b (Finset.mem_sdiff.2 ⟨hbD, hb1⟩) a ha1
        exact lt_asymm hab hba
      rw [← Finset.insert_erase hp01, ← Finset.insert_erase hp02, herase_eq]
    apply Subtype.ext; apply Equiv.ext; intro a
    have h1 : (rotExt L₁).1 (castAB a) = (rotExt L₂).1 (castAB a) := by rw [hrot_eq]
    dsimp only [rotExt] at h1
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h1
    have h2 : rotPos (excSet L₁) (hexc_pos L₁) (L₁.1 a) =
        rotPos (excSet L₂) (hexc_pos L₂) (L₂.1 a) := (finCongr hn.symm).injective h1
    have h3 : rotPos (excSet L₁) (hexc_pos L₁) (L₁.1 a) =
        rotPos (excSet L₁) (hexc_pos L₁) (L₂.1 a) := by
      have : ∀ (E₁ E₂ : Finset (Fin n)) (h₁ : 0 < E₁.card) (h₂ : 0 < E₂.card),
          E₁ = E₂ → rotPos E₁ h₁ = rotPos E₂ h₂ := by
        intro E₁ E₂ h₁ h₂ hE; subst hE; rfl
      rw [this (excSet L₂) (excSet L₁) (hexc_pos L₂) (hexc_pos L₁) hE_eq.symm] at h2
      exact h2
    exact (rotPos (excSet L₁) (hexc_pos L₁)).injective h3
  have hle := Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (d + 1)), Fintype.card_fin] at hle
  simpa [add_comm] using hle

/-- **Right Excursion-Rotation Bound** (dual of `slot4_left_rotation_bound`). -/
theorem slot4_right_rotation_bound {S EL ER : Finset α}
    (h : Slot4Spec S EL ER) (hU : Slot4Spec S EL (upperDist S)) :
    Nat.card (LinExt (Slot4 S EL ER h)) ≤
      (1 + (upperDist S \ ER).card) * Nat.card (LinExt (Slot4 S EL (upperDist S) hU)) := by
  have hmapU := map_upperDist_toDual S
  have hD' : Slot4Spec (S.map OrderDual.toDual.toEmbedding)
      (lowerDist (S.map OrderDual.toDual.toEmbedding)) (EL.map OrderDual.toDual.toEmbedding) := by
    have htmp := slot4Spec_dual hU; rwa [hmapU] at htmp
  have hrot := slot4_left_rotation_bound (slot4Spec_dual h) hD'
  have hcard_sdiff :
      (lowerDist (S.map OrderDual.toDual.toEmbedding) \ ER.map OrderDual.toDual.toEmbedding).card =
        (upperDist S \ ER).card := by
    rw [← hmapU, ← Finset.map_sdiff, Finset.card_map]
  have heqU : Nat.card (LinExt (Slot4 (S.map OrderDual.toDual.toEmbedding)
        (lowerDist (S.map OrderDual.toDual.toEmbedding))
        (EL.map OrderDual.toDual.toEmbedding) hD')) =
      Nat.card (LinExt (Slot4 S EL (upperDist S) hU)) :=
    (card_linExt_slot4_congr hD' (slot4Spec_dual hU) hmapU.symm rfl).trans
      (card_linExt_slot4_dual hU)
  rw [card_linExt_slot4_dual h, hcard_sdiff, heqU] at hrot
  exact hrot

end Slot4Template

section FourCapOneHelpers

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

private lemma lowerDist_lt_upperDist_of_cap1 {S : Finset α} (hS : IsDesignatedAntichain S)
    (hcard : S.card = 4) (hcaps : HasSideCaps S 1 1)
    {d u : α} (hd : d ∈ lowerDist S) (hu : u ∈ upperDist S) : d < u := by
  classical
  have hle : (omissionSet S d ∪ omissionSet S u).card ≤ 2 := by
    calc (omissionSet S d ∪ omissionSet S u).card
        ≤ (omissionSet S d).card + (omissionSet S u).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hcaps.1 d hd) (hcaps.2 u hu)
      _ = 2 := rfl
  have hsub : omissionSet S d ∪ omissionSet S u ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.union_subset
      (fun t ht => (mem_omissionSet.1 ht).1) (fun t ht => (mem_omissionSet.1 ht).1), fun hEq => ?_⟩
    rw [hEq, hcard] at hle; omega
  obtain ⟨t, htS, htnot⟩ := Finset.exists_of_ssubset hsub
  have hdt : d < t := by
    have hnot : ¬ Incomp d t := fun hi =>
      htnot (Finset.mem_union_left _ (mem_omissionSet.2 ⟨htS, hi⟩))
    have hnot_ge : ¬ t ≤ d := fun hle' => by
      obtain ⟨_, t', ht', hdt'⟩ := mem_lowerDist.1 hd
      have hlt' : t < t' := lt_of_le_of_lt hle' hdt'
      exact hS.not_le htS ht' hlt'.ne hlt'.le
    have hle' : d ≤ t := by by_contra h1; exact hnot ⟨h1, hnot_ge⟩
    exact lt_of_le_of_ne hle' fun hEq => (mem_lowerDist.1 hd).1 (hEq ▸ htS)
  have htu : t < u := by
    have hnot : ¬ Incomp u t := fun hi =>
      htnot (Finset.mem_union_right _ (mem_omissionSet.2 ⟨htS, hi⟩))
    have hnot_le : ¬ u ≤ t := fun hle' => by
      obtain ⟨_, t', ht', ht'u⟩ := mem_upperDist.1 hu
      have hlt' : t' < t := lt_of_lt_of_le ht'u hle'
      exact hS.not_le ht' htS hlt'.ne hlt'.le
    have hle' : t ≤ u := by by_contra h1; exact hnot ⟨hnot_le, h1⟩
    exact lt_of_le_of_ne hle' fun hEq => (mem_upperDist.1 hu).1 (hEq ▸ htS)
  exact hdt.trans htu

private noncomputable def cap1GrpL {S : Finset α} (f : Fin 4 ≃ S) (i : Fin 4) : Finset α := by
  classical exact (lowerDist S).filter fun d => Incomp d (f i).1

private noncomputable def cap1GrpR {S : Finset α} (f : Fin 4 ≃ S) (j : Fin 4) : Finset α := by
  classical exact (upperDist S).filter fun u => Incomp u (f j).1

omit [DecidableEq α] in
private lemma mem_cap1GrpL {S : Finset α} (f : Fin 4 ≃ S) (i : Fin 4) {d : α} :
    d ∈ cap1GrpL f i ↔ d ∈ lowerDist S ∧ Incomp d (f i).1 := by
  classical simp [cap1GrpL]

omit [DecidableEq α] in
private lemma mem_cap1GrpR {S : Finset α} (f : Fin 4 ≃ S) (j : Fin 4) {u : α} :
    u ∈ cap1GrpR f j ↔ u ∈ upperDist S ∧ Incomp u (f j).1 := by
  classical simp [cap1GrpR]

private noncomputable def cap1EL {S : Finset α} (f : Fin 4 ≃ S) (I : Finset (Fin 4)) : Finset α :=
  lowerDist S \ I.biUnion (cap1GrpL f)

private noncomputable def cap1ER {S : Finset α} (f : Fin 4 ≃ S) (J : Finset (Fin 4)) : Finset α :=
  upperDist S \ J.biUnion (cap1GrpR f)

private lemma cap1GrpL_disj {S : Finset α} (hcaps : HasSideCaps S 1 1) (f : Fin 4 ≃ S)
    {i₁ i₂ : Fin 4} (hne : i₁ ≠ i₂) : Disjoint (cap1GrpL f i₁) (cap1GrpL f i₂) := by
  classical
  rw [Finset.disjoint_left]; intro d h1 h2
  simp only [cap1GrpL, Finset.mem_filter] at h1 h2
  have hm1 : (f i₁).1 ∈ omissionSet S d := mem_omissionSet.2 ⟨(f i₁).2, h1.2⟩
  have hm2 : (f i₂).1 ∈ omissionSet S d := mem_omissionSet.2 ⟨(f i₂).2, h2.2⟩
  have hne' : (f i₁).1 ≠ (f i₂).1 := fun h => hne (f.injective (Subtype.ext h))
  have h2le : 2 ≤ (omissionSet S d).card := by
    have hsub : ({(f i₁).1, (f i₂).1} : Finset α) ⊆ omissionSet S d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hm1; exact hm2
    calc 2 = ({(f i₁).1, (f i₂).1} : Finset α).card := (Finset.card_pair hne').symm
      _ ≤ (omissionSet S d).card := Finset.card_le_card hsub
  have := hcaps.1 d h1.1; omega

private lemma cap1GrpR_disj {S : Finset α} (hcaps : HasSideCaps S 1 1) (f : Fin 4 ≃ S)
    {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂) : Disjoint (cap1GrpR f j₁) (cap1GrpR f j₂) := by
  classical
  rw [Finset.disjoint_left]; intro u h1 h2
  simp only [cap1GrpR, Finset.mem_filter] at h1 h2
  have hm1 : (f j₁).1 ∈ omissionSet S u := mem_omissionSet.2 ⟨(f j₁).2, h1.2⟩
  have hm2 : (f j₂).1 ∈ omissionSet S u := mem_omissionSet.2 ⟨(f j₂).2, h2.2⟩
  have hne' : (f j₁).1 ≠ (f j₂).1 := fun h => hne (f.injective (Subtype.ext h))
  have h2le : 2 ≤ (omissionSet S u).card := by
    have hsub : ({(f j₁).1, (f j₂).1} : Finset α) ⊆ omissionSet S u := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hm1; exact hm2
    calc 2 = ({(f j₁).1, (f j₂).1} : Finset α).card := (Finset.card_pair hne').symm
      _ ≤ (omissionSet S u).card := Finset.card_le_card hsub
  have := hcaps.2 u h1.1; omega

private lemma cap1Spec {S : Finset α} (hS : IsDesignatedAntichain S) (hcard : S.card = 4)
    (hcaps : HasSideCaps S 1 1) (f : Fin 4 ≃ S) (I J : Finset (Fin 4)) :
    Slot4Spec S (cap1EL f I) (cap1ER f J) := by
  classical
  refine ⟨hS, Finset.sdiff_subset, Finset.sdiff_subset, ?_, ?_,
    fun d hd u hu => lowerDist_lt_upperDist_of_cap1 hS hcard hcaps hd hu⟩
  · intro x y hx hy hlt
    obtain ⟨hyD, hynot⟩ := Finset.mem_sdiff.1 hy
    refine Finset.mem_sdiff.2 ⟨lowerDist_downward hx hyD hlt, fun hmem => hynot ?_⟩
    obtain ⟨i, hiI, hxi⟩ := Finset.mem_biUnion.1 hmem
    simp only [cap1GrpL, Finset.mem_filter] at hxi
    refine Finset.mem_biUnion.2 ⟨i, hiI, by
      simp only [cap1GrpL, Finset.mem_filter]
      refine ⟨hyD, fun hle => hxi.2.1 (hlt.le.trans hle), fun hle => ?_⟩
      obtain ⟨_, t, ht, hyt⟩ := mem_lowerDist.1 hyD
      exact hS.not_le (f i).2 ht (lt_of_le_of_lt hle hyt).ne (lt_of_le_of_lt hle hyt).le⟩
  · intro x y hx hy hlt
    obtain ⟨hxU, hxnot⟩ := Finset.mem_sdiff.1 hx
    refine Finset.mem_sdiff.2 ⟨upperDist_upward hxU hy hlt, fun hmem => hxnot ?_⟩
    obtain ⟨j, hjJ, hyj⟩ := Finset.mem_biUnion.1 hmem
    simp only [cap1GrpR, Finset.mem_filter] at hyj
    refine Finset.mem_biUnion.2 ⟨j, hjJ, by
      simp only [cap1GrpR, Finset.mem_filter]
      refine ⟨hxU, fun hle => ?_, fun hle => hyj.2.2 (hle.trans hlt.le)⟩
      obtain ⟨_, t, ht, htx⟩ := mem_upperDist.1 hxU
      exact hS.not_le ht (f j).2 (lt_of_lt_of_le htx hle).ne (lt_of_lt_of_le htx hle).le⟩

/-- Unique permutation `Fin 4 ≃ Fin 4` induced by a linear extension `L` on `f : Fin 4 ≃ S`. -/
private noncomputable def ordOf4 {S : Finset α} (f : Fin 4 ≃ S) (L : LinExt α) :
    Equiv.Perm (Fin 4) := by
  classical
  let vals : Finset (Fin (Fintype.card α)) := Finset.univ.image fun i : Fin 4 => L.1 (f i).1
  have hcard_v : vals.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun i j h => f.injective (Subtype.ext (L.1.injective h))),
      Finset.card_univ, Fintype.card_fin]
  let emb := vals.orderEmbOfFin hcard_v
  exact Equiv.ofBijective
    (fun k : Fin 4 =>
      let p := emb k
      f.symm ⟨L.1.symm p, by
        have hp : p ∈ vals := Finset.orderEmbOfFin_mem vals hcard_v k
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hp
        have : L.1.symm p = (f i).1 := by rw [← hi, Equiv.symm_apply_apply]
        rw [this]; exact (f i).2⟩)
    ((Finite.injective_iff_bijective).1 fun k₁ k₂ h => by
      have h1 : (⟨L.1.symm (emb k₁), _⟩ : S) = ⟨L.1.symm (emb k₂), _⟩ := f.symm.injective h
      exact emb.injective (L.1.symm.injective (congrArg Subtype.val h1)))

omit [DecidableEq α] in
private lemma ordOf4_spec {S : Finset α} (f : Fin 4 ≃ S) (L : LinExt α) (π : Equiv.Perm (Fin 4)) :
    ordOf4 f L = π ↔ ∀ k m : Fin 4, k < m → L.Before (f (π k)).1 (f (π m)).1 := by
  classical
  have hord_mono : ∀ k m : Fin 4, k < m → L.Before (f (ordOf4 f L k)).1 (f (ordOf4 f L m)).1 := by
    intro k m hkm
    change L.1 (f (ordOf4 f L k)).1 < L.1 (f (ordOf4 f L m)).1
    simp only [ordOf4, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
    exact (Finset.orderEmbOfFin _ _).strictMono hkm
  constructor
  · rintro rfl; exact hord_mono
  · intro hπ; apply Equiv.ext; intro k; by_contra hne
    have hcard_lt : ∀ (σ : Equiv.Perm (Fin 4)),
        (∀ a b : Fin 4, a < b → L.Before (f (σ a)).1 (f (σ b)).1) →
        ∀ a : Fin 4, (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (σ a)).1).card =
          a.val := by
      intro σ hσ a
      have heq : (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (σ a)).1) =
          (Finset.univ.filter fun b : Fin 4 => b < a).image σ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt
          refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with hEq | hgt
          · rw [hEq, Equiv.apply_symm_apply] at hlt; exact lt_irrefl _ hlt
          · have h1 := hσ a (σ.symm j) hgt
            rw [Equiv.apply_symm_apply] at h1; exact lt_asymm hlt h1
        · rintro ⟨b, hba, rfl⟩; exact hσ b a hba
      rw [heq, Finset.card_image_of_injective _ σ.injective]
      fin_cases a <;> decide
    have h1 := hcard_lt (ordOf4 f L) hord_mono k
    have h2 := hcard_lt π hπ k
    have hne_pos : L.1 (f (ordOf4 f L k)).1 ≠ L.1 (f (π k)).1 := fun hEq =>
      hne (f.injective (Subtype.ext (L.1.injective hEq)))
    rcases lt_or_gt_of_ne hne_pos with hlt | hgt
    · have hss : (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (ordOf4 f L k)).1) ⊂
          (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (π k)).1) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hlt,
          fun hEq => ?_⟩
        have hm : ordOf4 f L k ∈
            Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (π k)).1 := by simp [hlt]
        rw [← hEq] at hm; simp at hm
      have := Finset.card_lt_card hss; omega
    · have hss : (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (π k)).1) ⊂
          (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (ordOf4 f L k)).1) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hgt,
          fun hEq => ?_⟩
        have hm : π k ∈
            Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (ordOf4 f L k)).1 := by
          simp [hgt]
        rw [← hEq] at hm; simp at hm
      have := Finset.card_lt_card hss; omega

private lemma cap1_perm_card {S : Finset α} (hS : IsDesignatedAntichain S) (hcard : S.card = 4)
    (hcaps : HasSideCaps S 1 1) (f : Fin 4 ≃ S) (π : Equiv.Perm (Fin 4)) :
    Nat.card {L : LinExt α // ordOf4 f L = π} =
      Nat.card (LinExt (Slot4 S (cap1EL f {π 0}) (cap1ER f {π 3})
        (cap1Spec hS hcard hcaps f {π 0} {π 3}))) := by
  classical
  let A := Slot4 S (cap1EL f {π 0}) (cap1ER f {π 3}) (cap1Spec hS hcard hcaps f {π 0} {π 3})
  let eV : α ≃ A :=
    { toFun := fun x =>
        if hx : x ∈ S then ⟨.inl (π.symm (f.symm ⟨x, hx⟩))⟩ else ⟨.inr ⟨x, hx⟩⟩
      invFun := fun a => match a.val with | .inl k => (f (π k)).1 | .inr x => x.1
      left_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun ⟨v⟩ => by rcases v with k | ⟨x, hx⟩; simp [(f (π k)).2]; simp [hx] }
  have hcardV : Fintype.card α = Fintype.card A := Fintype.card_congr eV
  refine Nat.card_congr
    { toFun := fun ⟨L, hL⟩ =>
        ⟨(eV.symm.trans L.1).trans (finCongr hcardV), by
          have hord := (ordOf4_spec f L π).1 hL
          intro ⟨va⟩ ⟨vb⟩ hab
          change (L.1 (eV.symm ⟨va⟩)).val < (L.1 (eV.symm ⟨vb⟩)).val
          rcases va with ka | ⟨xa, hxa⟩ <;> rcases vb with kb | ⟨xb, hxb⟩
          · exact hord ka kb hab
          · have hxbU : xb ∈ upperDist S := hab.1
            have hnotle : ∀ i : Fin 4, ¬ xb ≤ (f i).1 := fun i hle => by
              obtain ⟨_, t, ht, htx⟩ := mem_upperDist.1 hxbU
              exact hS.not_le ht (f i).2 (lt_of_lt_of_le htx hle).ne (lt_of_lt_of_le htx hle).le
            by_cases hka3 : ka = 3
            · subst hka3
              have hxbER : xb ∈ cap1ER f {π 3} := hab.2 rfl
              have hnotInc : ¬ Incomp xb (f (π 3)).1 := fun hi =>
                (Finset.mem_sdiff.1 hxbER).2 (Finset.mem_biUnion.2
                  ⟨π 3, Finset.mem_singleton_self _, by simp [cap1GrpR, hxbU, hi]⟩)
              have hle : (f (π 3)).1 ≤ xb := by by_contra h1; exact hnotInc ⟨hnotle _, h1⟩
              have hlt : (f (π 3)).1 < xb := lt_of_le_of_ne hle fun hEq => hxb (hEq ▸ (f (π 3)).2)
              exact L.2 hlt
            · have hlt3 : ka < 3 := by have := ka.isLt; exact Fin.lt_def.2 (by
                have hne' : ka.val ≠ 3 := fun h => hka3 (Fin.ext h); omega)
              by_cases hinc : Incomp xb (f (π ka)).1
              · have hnotInc3 : ¬ Incomp xb (f (π 3)).1 := fun hinc3 => by
                  have h1 : xb ∈ cap1GrpR f (π ka) := by simp [cap1GrpR, hxbU, hinc]
                  have h2 : xb ∈ cap1GrpR f (π 3) := by simp [cap1GrpR, hxbU, hinc3]
                  exact Finset.disjoint_left.1
                    (cap1GrpR_disj hcaps f (fun h => hka3 (π.injective h))) h1 h2
                have hle : (f (π 3)).1 ≤ xb := by by_contra h1; exact hnotInc3 ⟨hnotle _, h1⟩
                have hlt : (f (π 3)).1 < xb := lt_of_le_of_ne hle fun hEq => hxb (hEq ▸ (f (π 3)).2)
                exact (hord ka 3 hlt3).trans (L.2 hlt)
              · have hle : (f (π ka)).1 ≤ xb := by by_contra h1; exact hinc ⟨hnotle _, h1⟩
                have hlt : (f (π ka)).1 < xb :=
                  lt_of_le_of_ne hle fun hEq => hxb (hEq ▸ (f (π ka)).2)
                exact L.2 hlt
          · have hxaD : xa ∈ lowerDist S := hab.1
            have hnotge : ∀ i : Fin 4, ¬ (f i).1 ≤ xa := fun i hle => by
              obtain ⟨_, t, ht, hxt⟩ := mem_lowerDist.1 hxaD
              exact hS.not_le (f i).2 ht (lt_of_le_of_lt hle hxt).ne (lt_of_le_of_lt hle hxt).le
            by_cases hkb0 : kb = 0
            · subst hkb0
              have hxaEL : xa ∈ cap1EL f {π 0} := hab.2 rfl
              have hnotInc : ¬ Incomp xa (f (π 0)).1 := fun hi =>
                (Finset.mem_sdiff.1 hxaEL).2 (Finset.mem_biUnion.2
                  ⟨π 0, Finset.mem_singleton_self _, by simp [cap1GrpL, hxaD, hi]⟩)
              have hle : xa ≤ (f (π 0)).1 := by by_contra h1; exact hnotInc ⟨h1, hnotge _⟩
              have hlt : xa < (f (π 0)).1 :=
                lt_of_le_of_ne hle fun hEq => hxa (hEq.symm ▸ (f (π 0)).2)
              exact L.2 hlt
            · have h0lt : (0 : Fin 4) < kb := Fin.lt_def.2 (by
                have hne' : kb.val ≠ 0 := fun h => hkb0 (Fin.ext h); omega)
              by_cases hinc : Incomp xa (f (π kb)).1
              · have hnotInc0 : ¬ Incomp xa (f (π 0)).1 := fun hinc0 => by
                  have h1 : xa ∈ cap1GrpL f (π kb) := by simp [cap1GrpL, hxaD, hinc]
                  have h2 : xa ∈ cap1GrpL f (π 0) := by simp [cap1GrpL, hxaD, hinc0]
                  exact Finset.disjoint_left.1
                    (cap1GrpL_disj hcaps f (fun h => hkb0 (π.injective h))) h1 h2
                have hle : xa ≤ (f (π 0)).1 := by by_contra h1; exact hnotInc0 ⟨h1, hnotge _⟩
                have hlt : xa < (f (π 0)).1 :=
                  lt_of_le_of_ne hle fun hEq => hxa (hEq.symm ▸ (f (π 0)).2)
                exact (L.2 hlt).trans (hord 0 kb h0lt)
              · have hle : xa ≤ (f (π kb)).1 := by by_contra h1; exact hinc ⟨h1, hnotge _⟩
                have hlt : xa < (f (π kb)).1 :=
                  lt_of_le_of_ne hle fun hEq => hxa (hEq.symm ▸ (f (π kb)).2)
                exact L.2 hlt
          · exact L.2 hab⟩
      invFun := fun L =>
        ⟨⟨(eV.trans L.1).trans (finCongr hcardV.symm), by
          intro x y hxy
          change (L.1 (eV x)).val < (L.1 (eV y)).val
          by_cases hx : x ∈ S
          · by_cases hy : y ∈ S
            · exact False.elim (hS.not_le hx hy hxy.ne hxy.le)
            · have hyU : y ∈ upperDist S := mem_upperDist.2 ⟨hy, x, hx, hxy⟩
              simp only [eV, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
              apply L.2; refine ⟨hyU, fun hk3 => Finset.mem_sdiff.2 ⟨hyU, ?_⟩⟩
              simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, cap1GrpR,
                Finset.mem_filter, not_and]
              intro _ hinc
              have hx_eq : x = (f (π 3)).1 := by
                have h1 : π (π.symm (f.symm ⟨x, hx⟩)) = π 3 := congrArg π hk3
                rw [Equiv.apply_symm_apply] at h1
                simpa using congrArg (fun z => (f z).1) h1
              exact hinc.2 (hx_eq ▸ hxy.le)
          · by_cases hy : y ∈ S
            · have hxD : x ∈ lowerDist S := mem_lowerDist.2 ⟨hx, y, hy, hxy⟩
              simp only [eV, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
              apply L.2; refine ⟨hxD, fun hk0 => Finset.mem_sdiff.2 ⟨hxD, ?_⟩⟩
              simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, cap1GrpL,
                Finset.mem_filter, not_and]
              intro _ hinc
              have hy_eq : y = (f (π 0)).1 := by
                have h1 : π (π.symm (f.symm ⟨y, hy⟩)) = π 0 := congrArg π hk0
                rw [Equiv.apply_symm_apply] at h1
                simpa using congrArg (fun z => (f z).1) h1
              exact hinc.1 (hy_eq ▸ hxy.le)
            · simp only [eV, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
              exact L.2 (show (⟨.inr ⟨x, hx⟩⟩ : A) < ⟨.inr ⟨y, hy⟩⟩ from hxy)⟩,
        (ordOf4_spec f _ π).2 fun k m hkm => by
          change (L.1 (eV (f (π k)).1)).val < (L.1 (eV (f (π m)).1)).val
          have hk : eV (f (π k)).1 = ⟨.inl k⟩ := by simp [eV, (f (π k)).2]
          have hm : eV (f (π m)).1 = ⟨.inl m⟩ := by simp [eV, (f (π m)).2]
          rw [hk, hm]; exact L.2 (show (⟨.inl k⟩ : A) < ⟨.inl m⟩ from hkm)⟩
      left_inv := fun ⟨L, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext; simp }

private lemma cap1_baseline_card {S : Finset α} (hS : IsDesignatedAntichain S) (hcard : S.card = 4)
    (_hcaps : HasSideCaps S 1 1) (hspecDU : Slot4Spec S (lowerDist S) (upperDist S)) :
    Nat.card {L : LinExt α // IsBaseline S L} =
      24 * Nat.card (LinExt (Slot4 S (lowerDist S) (upperDist S) hspecDU)) := by
  classical
  let f : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let A := Slot4 S (lowerDist S) (upperDist S) hspecDU
  let _ : Fintype (LinExt α) := Fintype.ofFinite _
  have hfib : ∀ π : Equiv.Perm (Fin 4),
      Nat.card {L : LinExt α // IsBaseline S L ∧ ordOf4 f L = π} = Nat.card (LinExt A) := by
    intro π
    let eV : α ≃ A :=
      { toFun := fun x =>
          if hx : x ∈ S then ⟨.inl (π.symm (f.symm ⟨x, hx⟩))⟩ else ⟨.inr ⟨x, hx⟩⟩
        invFun := fun a => match a.val with | .inl k => (f (π k)).1 | .inr x => x.1
        left_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx]
        right_inv := fun ⟨v⟩ => by rcases v with k | ⟨x, hx⟩; simp [(f (π k)).2]; simp [hx] }
    have hcardV : Fintype.card α = Fintype.card A := Fintype.card_congr eV
    exact Nat.card_congr
      { toFun := fun ⟨L, hB, hL⟩ =>
          ⟨(eV.symm.trans L.1).trans (finCongr hcardV), by
            have hord := (ordOf4_spec f L π).1 hL
            intro ⟨va⟩ ⟨vb⟩ hab
            change (L.1 (eV.symm ⟨va⟩)).val < (L.1 (eV.symm ⟨vb⟩)).val
            rcases va with ka | ⟨xa, hxa⟩ <;> rcases vb with kb | ⟨xb, hxb⟩
            · exact hord ka kb hab
            · exact hB.2 xb hab.1 (f (π ka)).1 (f (π ka)).2
            · exact hB.1 xa hab.1 (f (π kb)).1 (f (π kb)).2
            · exact L.2 hab⟩
        invFun := fun L =>
          ⟨⟨(eV.trans L.1).trans (finCongr hcardV.symm), by
            intro x y hxy
            change (L.1 (eV x)).val < (L.1 (eV y)).val
            by_cases hx : x ∈ S
            · by_cases hy : y ∈ S
              · exact False.elim (hS.not_le hx hy hxy.ne hxy.le)
              · simp only [eV, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
                have hyU : y ∈ upperDist S := mem_upperDist.2 ⟨hy, x, hx, hxy⟩
                exact L.2 (show (⟨.inl _⟩ : A) < ⟨.inr ⟨y, hy⟩⟩ from ⟨hyU, fun _ => hyU⟩)
            · by_cases hy : y ∈ S
              · simp only [eV, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
                have hxD : x ∈ lowerDist S := mem_lowerDist.2 ⟨hx, y, hy, hxy⟩
                exact L.2 (show (⟨.inr ⟨x, hx⟩⟩ : A) < ⟨.inl _⟩ from ⟨hxD, fun _ => hxD⟩)
              · simp only [eV, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
                exact L.2 (show (⟨.inr ⟨x, hx⟩⟩ : A) < ⟨.inr ⟨y, hy⟩⟩ from hxy)⟩,
          ⟨fun d hd t ht => by
            change (L.1 (eV d)).val < (L.1 (eV t)).val
            have hdnot : d ∉ S := (mem_lowerDist.1 hd).1
            simp only [eV, Equiv.coe_fn_mk, hdnot, ht, ↓reduceDIte]
            exact L.2 (show (⟨.inr ⟨d, hdnot⟩⟩ : A) < ⟨.inl _⟩ from ⟨hd, fun _ => hd⟩),
           fun u hu t ht => by
            change (L.1 (eV t)).val < (L.1 (eV u)).val
            have hunot : u ∉ S := (mem_upperDist.1 hu).1
            simp only [eV, Equiv.coe_fn_mk, ht, hunot, ↓reduceDIte]
            exact L.2 (show (⟨.inl _⟩ : A) < ⟨.inr ⟨u, hunot⟩⟩ from ⟨hu, fun _ => hu⟩)⟩,
          (ordOf4_spec f _ π).2 fun k m hkm => by
            change (L.1 (eV (f (π k)).1)).val < (L.1 (eV (f (π m)).1)).val
            have hk : eV (f (π k)).1 = ⟨.inl k⟩ := by simp [eV, (f (π k)).2]
            have hm : eV (f (π m)).1 = ⟨.inl m⟩ := by simp [eV, (f (π m)).2]
            rw [hk, hm]; exact L.2 (show (⟨.inl k⟩ : A) < ⟨.inl m⟩ from hkm)⟩
        left_inv := fun ⟨L, _, _⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
        right_inv := fun L => by
          apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext; simp }
  have hsum : (Finset.univ.filter fun L : LinExt α => IsBaseline S L).card =
      ∑ π : Equiv.Perm (Fin 4),
        ((Finset.univ.filter fun L : LinExt α => IsBaseline S L).filter
          fun L => ordOf4 f L = π).card := by
    have := Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter fun L : LinExt α => IsBaseline S L)
      (t := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) (g := ordOf4 f)
    simpa using this.symm
  have hfib' : ∀ π : Equiv.Perm (Fin 4),
      ((Finset.univ.filter fun L : LinExt α => IsBaseline S L).filter
        fun L => ordOf4 f L = π).card = Nat.card (LinExt A) := fun π => by
    have h1 := hfib π
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    rw [← h1]; congr 1; ext L; simp [Finset.mem_filter]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsum,
    Finset.sum_congr rfl fun π _ => hfib' π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  norm_num; rfl

private lemma card_perm4_endpoints_le_two (i j : Fin 4) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = j).card ≤ 2 := by
  classical
  by_cases hij : i = j
  · subst hij
    have hemp : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = i) = ∅ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h0 h3; exact (by decide : (0 : Fin 4) ≠ 3) (π.injective (h0.trans h3.symm))
    rw [hemp]; simp
  · have hle : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = j).card ≤
        (Finset.univ \ ({i, j} : Finset (Fin 4))).card := by
      refine Finset.card_le_card_of_injOn (fun π => π 1) ?_ ?_
      · intro π hπ
        obtain ⟨h0, h3⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hπ)).2
        refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => (by decide : (1 : Fin 4) ≠ 0) (π.injective (h.trans h0.symm)),
               fun h => (by decide : (1 : Fin 4) ≠ 3) (π.injective (h.trans h3.symm))⟩
      · intro π₁ h1 π₂ h2 h1eq
        obtain ⟨h10, h13⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
        obtain ⟨h20, h23⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
        apply Equiv.ext; intro k
        fin_cases k
        · exact h10.trans h20.symm
        · exact h1eq
        · have h2eq : π₁ 2 = π₂ 2 := by
            by_contra hne
            have hmem : π₁.symm (π₂ 2) = 0 ∨ π₁.symm (π₂ 2) = 1 ∨
                π₁.symm (π₂ 2) = 2 ∨ π₁.symm (π₂ 2) = 3 := by
              generalize π₁.symm (π₂ 2) = m; fin_cases m <;> simp
            rcases hmem with h | h | h | h
            · have hEq : π₂ 2 = π₁ 0 := by rw [← π₁.apply_symm_apply (π₂ 2), h]
              exact (by decide : (2 : Fin 4) ≠ 0) (π₂.injective (hEq.trans (h10.trans h20.symm)))
            · have hEq : π₂ 2 = π₁ 1 := by rw [← π₁.apply_symm_apply (π₂ 2), h]
              exact (by decide : (2 : Fin 4) ≠ 1) (π₂.injective (hEq.trans h1eq))
            · have hEq : π₂ 2 = π₁ 2 := by rw [← π₁.apply_symm_apply (π₂ 2), h]
              exact hne hEq.symm
            · have hEq : π₂ 2 = π₁ 3 := by rw [← π₁.apply_symm_apply (π₂ 2), h]
              exact (by decide : (2 : Fin 4) ≠ 3) (π₂.injective (hEq.trans (h13.trans h23.symm)))
          exact h2eq
        · exact h13.trans h23.symm
    have hcard2 : (Finset.univ \ ({i, j} : Finset (Fin 4))).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hij]
    omega

private lemma cap1_Z_rotation_bound {S : Finset α} (hS : IsDesignatedAntichain S)
    (hcard : S.card = 4)
    (hcaps : HasSideCaps S 1 1) (hspecDU : Slot4Spec S (lowerDist S) (upperDist S)) :
    (Nat.card (LinExt α) : ℝ) ≤
      ((Fintype.card α : ℝ) + 4) ^ 2 / 2 *
        (Nat.card (LinExt (Slot4 S (lowerDist S) (upperDist S) hspecDU)) : ℝ) := by
  classical
  let f : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let Cnat : ℕ := Nat.card (LinExt (Slot4 S (lowerDist S) (upperDist S) hspecDU))
  let _ : Fintype (LinExt α) := Fintype.ofFinite _
  have hfib_le : ∀ π : Equiv.Perm (Fin 4),
      (Finset.univ.filter fun L : LinExt α => ordOf4 f L = π).card ≤
        (1 + (cap1GrpL f (π 0)).card) * (1 + (cap1GrpR f (π 3)).card) * Cnat := by
    intro π
    have h1 := cap1_perm_card hS hcard hcaps f π
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    rw [h1]
    have hEL0 : lowerDist S \ cap1EL f {π 0} = cap1GrpL f (π 0) := by
      ext d; simp only [cap1EL, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_singleton,
        exists_eq_left, not_and, not_not]
      exact ⟨fun ⟨hD, h2⟩ => h2 hD, fun hg => ⟨(Finset.mem_filter.1 hg).1, fun _ => hg⟩⟩
    have hER0 : upperDist S \ cap1ER f {π 3} = cap1GrpR f (π 3) := by
      ext u; simp only [cap1ER, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_singleton,
        exists_eq_left, not_and, not_not]
      exact ⟨fun ⟨hU, h2⟩ => h2 hU, fun hg => ⟨(Finset.mem_filter.1 hg).1, fun _ => hg⟩⟩
    have hspecR : Slot4Spec S (lowerDist S) (cap1ER f {π 3}) :=
      ⟨hS, Finset.Subset.rfl, Finset.sdiff_subset,
       fun _ _ hx hy hlt => lowerDist_downward hx hy hlt,
       (cap1Spec hS hcard hcaps f ∅ {π 3}).hER_up, hspecDU.hDU⟩
    have hrot1 := slot4_left_rotation_bound (cap1Spec hS hcard hcaps f {π 0} {π 3}) hspecR
    have hrot2 := slot4_right_rotation_bound hspecR hspecDU
    rw [hEL0] at hrot1; rw [hER0] at hrot2
    calc Nat.card (LinExt (Slot4 S (cap1EL f {π 0}) (cap1ER f {π 3}) _))
        ≤ (1 + (cap1GrpL f (π 0)).card) * Nat.card (LinExt (Slot4 S _ _ hspecR)) := hrot1
      _ ≤ (1 + (cap1GrpL f (π 0)).card) * ((1 + (cap1GrpR f (π 3)).card) * Cnat) :=
            Nat.mul_le_mul_left _ hrot2
      _ = (1 + (cap1GrpL f (π 0)).card) * (1 + (cap1GrpR f (π 3)).card) * Cnat := by ring
  have hsum : (Finset.univ : Finset (LinExt α)).card =
      ∑ π : Equiv.Perm (Fin 4), (Finset.univ.filter fun L : LinExt α => ordOf4 f L = π).card := by
    have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (LinExt α)))
      (t := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) (g := ordOf4 f)
    simpa using this.symm
  have hpair : ∀ (i j : Fin 4),
      (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = j).card ≤ 2 :=
    card_perm4_endpoints_le_two
  have h24 : (∑ π : Equiv.Perm (Fin 4),
        (1 + (cap1GrpL f (π 0)).card) * (1 + (cap1GrpR f (π 3)).card) * Cnat) ≤
      2 * ((∑ i : Fin 4, (1 + (cap1GrpL f i).card)) *
        (∑ j : Fin 4, (1 + (cap1GrpR f j).card))) * Cnat := by
    rw [← Finset.sum_mul]; refine Nat.mul_le_mul_right Cnat ?_
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
      (t := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (g := fun π => (π 0, π 3)) (fun _ _ => Finset.mem_univ _)
      (fun π => (1 + (cap1GrpL f (π 0)).card) * (1 + (cap1GrpR f (π 3)).card))
    rw [← hfib]
    calc ∑ p : Fin 4 × Fin 4,
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => (π 0, π 3) = p),
          (1 + (cap1GrpL f (π 0)).card) * (1 + (cap1GrpR f (π 3)).card)
        = ∑ p : Fin 4 × Fin 4,
            (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = p.1 ∧ π 3 = p.2).card *
              ((1 + (cap1GrpL f p.1).card) * (1 + (cap1GrpR f p.2).card)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hcongr : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => (π 0, π 3) = p),
              (1 + (cap1GrpL f (π 0)).card) * (1 + (cap1GrpR f (π 3)).card) =
                (1 + (cap1GrpL f p.1).card) * (1 + (cap1GrpR f p.2).card) := by
            intro π hπ; have hp := (Finset.mem_filter.1 hπ).2
            have h1 : π 0 = p.1 := congrArg Prod.fst hp
            have h2 : π 3 = p.2 := congrArg Prod.snd hp
            rw [h1, h2]
          have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => (π 0, π 3) = p) =
              Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = p.1 ∧ π 3 = p.2 := by
            ext π; simp [Prod.ext_iff]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hfilt]
      _ ≤ ∑ p : Fin 4 × Fin 4, 2 * ((1 + (cap1GrpL f p.1).card) * (1 + (cap1GrpR f p.2).card)) :=
          Finset.sum_le_sum fun p _ => Nat.mul_le_mul_right _ (hpair p.1 p.2)
      _ = 2 * ((∑ i : Fin 4, (1 + (cap1GrpL f i).card)) *
            (∑ j : Fin 4, (1 + (cap1GrpR f j).card))) := by
          rw [← Finset.mul_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have hsum_disj : (∑ i : Fin 4, (cap1GrpL f i).card) + (∑ j : Fin 4, (cap1GrpR f j).card) + 4 ≤
      Fintype.card α := by
    have hL_le : (∑ i : Fin 4, (cap1GrpL f i).card) ≤ (lowerDist S).card := by
      rw [← Finset.card_biUnion (fun i _ j _ hne => cap1GrpL_disj hcaps f hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => Finset.filter_subset _ _)
    have hR_le : (∑ j : Fin 4, (cap1GrpR f j).card) ≤ (upperDist S).card := by
      rw [← Finset.card_biUnion (fun i _ j _ hne => cap1GrpR_disj hcaps f hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.2 fun j _ => Finset.filter_subset _ _)
    have hd1 : Disjoint (lowerDist S) (upperDist S) := disjoint_lowerDist_upperDist hS
    have hd2 : Disjoint (lowerDist S ∪ upperDist S) S := by
      rw [Finset.disjoint_left]; intro x hx hxS
      rcases Finset.mem_union.1 hx with hd | hu
      · exact (mem_lowerDist.1 hd).1 hxS
      · exact (mem_upperDist.1 hu).1 hxS
    have htot : (lowerDist S).card + (upperDist S).card + S.card ≤ Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      exact Finset.card_le_univ _
    omega
  have hZ_nat : Nat.card (LinExt α) ≤
      2 * ((∑ i : Fin 4, (1 + (cap1GrpL f i).card)) *
        (∑ j : Fin 4, (1 + (cap1GrpR f j).card))) * Cnat := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hsum]
    exact (Finset.sum_le_sum fun π _ => hfib_le π).trans h24
  let A1 : ℕ := ∑ i : Fin 4, (1 + (cap1GrpL f i).card)
  let A2 : ℕ := ∑ j : Fin 4, (1 + (cap1GrpR f j).card)
  have hA_nat : A1 + A2 ≤ Fintype.card α + 4 := by
    have h1 : A1 = 4 + ∑ i : Fin 4, (cap1GrpL f i).card := by
      dsimp only [A1]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
    have h2 : A2 = 4 + ∑ j : Fin 4, (cap1GrpR f j).card := by
      dsimp only [A2]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
    omega
  have hZ_r : (Nat.card (LinExt α) : ℝ) ≤ 2 * ((A1 : ℝ) * (A2 : ℝ)) * (Cnat : ℝ) := by
    have h : (Nat.card (LinExt α) : ℝ) ≤ ((2 * (A1 * A2) * Cnat : ℕ) : ℝ) := by
      exact_mod_cast hZ_nat
    simpa [Nat.cast_mul] using h
  have hA_r : (A1 : ℝ) + (A2 : ℝ) ≤ (Fintype.card α : ℝ) + 4 := by
    have h : ((A1 + A2 : ℕ) : ℝ) ≤ ((Fintype.card α + 4 : ℕ) : ℝ) := by exact_mod_cast hA_nat
    simpa [Nat.cast_add] using h
  have hAMGM_aux : ∀ (x y m c : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ c → x + y ≤ m →
      2 * (x * y) * c ≤ m ^ 2 / 2 * c := by
    intro x y m c hx hy hc hxy
    have h1 : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
    have h2 : (x + y) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (add_nonneg hx hy) hxy 2
    have h3 : 2 * (x * y) ≤ m ^ 2 / 2 := by linarith only [h1, h2]
    exact mul_le_mul_of_nonneg_right h3 hc
  exact hZ_r.trans (hAMGM_aux (A1 : ℝ) (A2 : ℝ) ((Fintype.card α : ℝ) + 4) (Cnat : ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA_r)

/-- Nonnegativity of `L_i`, `R_j`, `K_ij` in the `W_ij = C + L_i + R_j + K_ij` decomposition. -/
private lemma cap1_excess_nonneg {S : Finset α} (hS : IsDesignatedAntichain S) (hcard : S.card = 4)
    (hcaps : HasSideCaps S 1 1) (hspecDU : Slot4Spec S (lowerDist S) (upperDist S))
    (f : Fin 4 ≃ S) (i j : Fin 4) :
    let hL : Slot4Spec S (cap1EL f {i}) (upperDist S) :=
      ⟨hS, Finset.sdiff_subset, Finset.Subset.rfl, (cap1Spec hS hcard hcaps f {i} ∅).hEL_down,
       fun _ _ hx hy hlt => upperDist_upward hx hy hlt, hspecDU.hDU⟩
    let hR : Slot4Spec S (lowerDist S) (cap1ER f {j}) :=
      ⟨hS, Finset.Subset.rfl, Finset.sdiff_subset,
       fun _ _ hx hy hlt => lowerDist_downward hx hy hlt,
       (cap1Spec hS hcard hcaps f ∅ {j}).hER_up, hspecDU.hDU⟩
    let C : ℝ := (Nat.card (LinExt (Slot4 S (lowerDist S) (upperDist S) hspecDU)) : ℝ)
    let WL : ℝ := (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (upperDist S) hL)) : ℝ)
    let WR : ℝ := (Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) : ℝ)
    let W : ℝ := (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
      (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ)
    C ≤ WL ∧ C ≤ WR ∧ WL + WR ≤ W + C := by
  classical
  intro hL hR C WL WR W
  let A := Slot4 S (cap1EL f {i}) (cap1ER f {j}) (cap1Spec hS hcard hcaps f {i} {j})
  let _ : Fintype (LinExt A) := Fintype.ofFinite _
  let noL (L : LinExt A) : Prop :=
    ∀ d : {x : α // x ∉ S}, d.1 ∈ cap1GrpL f i → L.Before ⟨.inr d⟩ ⟨.inl 0⟩
  let noR (L : LinExt A) : Prop :=
    ∀ u : {x : α // x ∉ S}, u.1 ∈ cap1GrpR f j → L.Before ⟨.inl 3⟩ ⟨.inr u⟩
  have hcard_noLR : (Finset.univ.filter fun L : LinExt A => noL L ∧ noR L).card =
      Nat.card (LinExt (Slot4 S (lowerDist S) (upperDist S) hspecDU)) := by
    let eC : Slot4 S (lowerDist S) (upperDist S) hspecDU ≃ A :=
      { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hcf := Fintype.card_congr eC
    have heq : Nat.card {L : LinExt A // noL L ∧ noR L} =
        Nat.card (LinExt (Slot4 S (lowerDist S) (upperDist S) hspecDU)) := Nat.card_congr
      { toFun := fun ⟨L, hnl, hnr⟩ =>
          ⟨(eC.trans L.1).trans (finCongr hcf.symm), fun a b hab => by
            change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
            rcases a with ⟨va⟩; rcases b with ⟨vb⟩
            rcases va with ka | xa <;> rcases vb with kb | xb
            · exact L.2 (show (⟨.inl ka⟩ : A) < ⟨.inl kb⟩ from hab)
            · by_cases h3 : ka = 3
              · subst h3
                by_cases hmem : xb.1 ∈ cap1GrpR f j
                · exact hnr xb hmem
                · exact L.2 (show (⟨.inl 3⟩ : A) < ⟨.inr xb⟩ from ⟨hab.1, fun _ =>
                    Finset.mem_sdiff.2 ⟨hab.1, by simpa using hmem⟩⟩)
              · exact L.2 (show (⟨.inl ka⟩ : A) < ⟨.inr xb⟩ from
                  ⟨hab.1, fun h => False.elim (h3 h)⟩)
            · by_cases h0 : kb = 0
              · subst h0
                by_cases hmem : xa.1 ∈ cap1GrpL f i
                · exact hnl xa hmem
                · exact L.2 (show (⟨.inr xa⟩ : A) < ⟨.inl 0⟩ from ⟨hab.1, fun _ =>
                    Finset.mem_sdiff.2 ⟨hab.1, by simpa using hmem⟩⟩)
              · exact L.2 (show (⟨.inr xa⟩ : A) < ⟨.inl kb⟩ from
                  ⟨hab.1, fun h => False.elim (h0 h)⟩)
            · exact L.2 (show (⟨.inr xa⟩ : A) < ⟨.inr xb⟩ from hab)⟩
        invFun := fun L =>
          ⟨⟨(eC.symm.trans L.1).trans (finCongr hcf), fun a b hab => by
            change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
            apply L.2; rcases a with ⟨va⟩; rcases b with ⟨vb⟩
            rcases va with ka | xa <;> rcases vb with kb | xb
            · exact hab
            · exact ⟨hab.1, fun _ => hab.1⟩
            · exact ⟨hab.1, fun _ => hab.1⟩
            · exact hab⟩,
          fun d hd => by
            change (L.1 ⟨.inr d⟩).val < (L.1 ⟨.inl 0⟩).val
            have hD : d.1 ∈ lowerDist S := (Finset.mem_filter.1 hd).1
            exact L.2 (show (⟨.inr d⟩ : Slot4 S _ _ hspecDU) < ⟨.inl 0⟩ from ⟨hD, fun _ => hD⟩),
          fun u hu => by
            change (L.1 ⟨.inl 3⟩).val < (L.1 ⟨.inr u⟩).val
            have hU : u.1 ∈ upperDist S := (Finset.mem_filter.1 hu).1
            exact L.2 (show (⟨.inl 3⟩ : Slot4 S _ _ hspecDU) < ⟨.inr u⟩ from ⟨hU, fun _ => hU⟩)⟩
        left_inv := fun ⟨L, _, _⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
        right_inv := fun L => by
          apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp }
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at heq
  have hcard_noR : (Finset.univ.filter fun L : LinExt A => noR L).card =
      Nat.card (LinExt (Slot4 S (cap1EL f {i}) (upperDist S) hL)) := by
    let eC : Slot4 S (cap1EL f {i}) (upperDist S) hL ≃ A :=
      { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hcf := Fintype.card_congr eC
    have heq : Nat.card {L : LinExt A // noR L} =
        Nat.card (LinExt (Slot4 S (cap1EL f {i}) (upperDist S) hL)) := Nat.card_congr
      { toFun := fun ⟨L, hnr⟩ =>
          ⟨(eC.trans L.1).trans (finCongr hcf.symm), fun a b hab => by
            change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
            rcases a with ⟨va⟩; rcases b with ⟨vb⟩
            rcases va with ka | xa <;> rcases vb with kb | xb
            · exact L.2 (show (⟨.inl ka⟩ : A) < ⟨.inl kb⟩ from hab)
            · by_cases h3 : ka = 3
              · subst h3
                by_cases hmem : xb.1 ∈ cap1GrpR f j
                · exact hnr xb hmem
                · exact L.2 (show (⟨.inl 3⟩ : A) < ⟨.inr xb⟩ from ⟨hab.1, fun _ =>
                    Finset.mem_sdiff.2 ⟨hab.1, by simpa using hmem⟩⟩)
              · exact L.2 (show (⟨.inl ka⟩ : A) < ⟨.inr xb⟩ from
                  ⟨hab.1, fun h => False.elim (h3 h)⟩)
            · exact L.2 (show (⟨.inr xa⟩ : A) < ⟨.inl kb⟩ from hab)
            · exact L.2 (show (⟨.inr xa⟩ : A) < ⟨.inr xb⟩ from hab)⟩
        invFun := fun L =>
          ⟨⟨(eC.symm.trans L.1).trans (finCongr hcf), fun a b hab => by
            change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
            apply L.2; rcases a with ⟨va⟩; rcases b with ⟨vb⟩
            rcases va with ka | xa <;> rcases vb with kb | xb
            · exact hab
            · exact ⟨hab.1, fun _ => hab.1⟩
            · exact hab
            · exact hab⟩,
          fun u hu => by
            change (L.1 ⟨.inl 3⟩).val < (L.1 ⟨.inr u⟩).val
            have hU : u.1 ∈ upperDist S := (Finset.mem_filter.1 hu).1
            exact L.2 (show (⟨.inl 3⟩ : Slot4 S _ _ hL) < ⟨.inr u⟩ from ⟨hU, fun _ => hU⟩)⟩
        left_inv := fun ⟨L, _⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
        right_inv := fun L => by
          apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp }
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at heq
  have hcard_noL : (Finset.univ.filter fun L : LinExt A => noL L).card =
      Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) := by
    let eC : Slot4 S (lowerDist S) (cap1ER f {j}) hR ≃ A :=
      { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hcf := Fintype.card_congr eC
    have heq : Nat.card {L : LinExt A // noL L} =
        Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) := Nat.card_congr
      { toFun := fun ⟨L, hnl⟩ =>
          ⟨(eC.trans L.1).trans (finCongr hcf.symm), fun a b hab => by
            change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
            rcases a with ⟨va⟩; rcases b with ⟨vb⟩
            rcases va with ka | xa <;> rcases vb with kb | xb
            · exact L.2 (show (⟨.inl ka⟩ : A) < ⟨.inl kb⟩ from hab)
            · exact L.2 (show (⟨.inl ka⟩ : A) < ⟨.inr xb⟩ from hab)
            · by_cases h0 : kb = 0
              · subst h0
                by_cases hmem : xa.1 ∈ cap1GrpL f i
                · exact hnl xa hmem
                · exact L.2 (show (⟨.inr xa⟩ : A) < ⟨.inl 0⟩ from ⟨hab.1, fun _ =>
                    Finset.mem_sdiff.2 ⟨hab.1, by simpa using hmem⟩⟩)
              · exact L.2 (show (⟨.inr xa⟩ : A) < ⟨.inl kb⟩ from
                  ⟨hab.1, fun h => False.elim (h0 h)⟩)
            · exact L.2 (show (⟨.inr xa⟩ : A) < ⟨.inr xb⟩ from hab)⟩
        invFun := fun L =>
          ⟨⟨(eC.symm.trans L.1).trans (finCongr hcf), fun a b hab => by
            change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
            apply L.2; rcases a with ⟨va⟩; rcases b with ⟨vb⟩
            rcases va with ka | xa <;> rcases vb with kb | xb
            · exact hab
            · exact hab
            · exact ⟨hab.1, fun _ => hab.1⟩
            · exact hab⟩,
          fun d hd => by
            change (L.1 ⟨.inr d⟩).val < (L.1 ⟨.inl 0⟩).val
            have hD : d.1 ∈ lowerDist S := (Finset.mem_filter.1 hd).1
            exact L.2 (show (⟨.inr d⟩ : Slot4 S _ _ hR) < ⟨.inl 0⟩ from ⟨hD, fun _ => hD⟩)⟩
        left_inv := fun ⟨L, _⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
        right_inv := fun L => by
          apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp }
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at heq
  have hle1 : (Finset.univ.filter fun L : LinExt A => noL L ∧ noR L).card ≤
      (Finset.univ.filter fun L : LinExt A => noR L).card :=
    Finset.card_le_card fun L h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩
  have hle2 : (Finset.univ.filter fun L : LinExt A => noL L ∧ noR L).card ≤
      (Finset.univ.filter fun L : LinExt A => noL L).card :=
    Finset.card_le_card fun L h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩
  have hIE := (Finset.card_union_add_card_inter
    (Finset.univ.filter fun L : LinExt A => noL L)
    (Finset.univ.filter fun L : LinExt A => noR L)).symm
  have hinter : (Finset.univ.filter fun L : LinExt A => noL L) ∩
      (Finset.univ.filter fun L : LinExt A => noR L) =
      Finset.univ.filter fun L : LinExt A => noL L ∧ noR L := by
    ext L; simp [Finset.mem_inter, Finset.mem_filter]
  have hunion_le : ((Finset.univ.filter fun L : LinExt A => noL L) ∪
      (Finset.univ.filter fun L : LinExt A => noR L)).card ≤ Nat.card (LinExt A) := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  rw [hcard_noL, hcard_noR, hinter, hcard_noLR] at hIE
  rw [hcard_noLR, hcard_noR] at hle1
  rw [hcard_noLR, hcard_noL] at hle2
  refine ⟨by dsimp only [C, WL]; exact_mod_cast hle1,
    by dsimp only [C, WR]; exact_mod_cast hle2, ?_⟩
  have hnat : Nat.card (LinExt (Slot4 S (cap1EL f {i}) (upperDist S) hL)) +
      Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) ≤
      Nat.card (LinExt A) + Nat.card (LinExt (Slot4 S (lowerDist S) (upperDist S) hspecDU)) := by
    omega
  dsimp only [C, WL, WR, W]; exact_mod_cast hnat

/-- Grouped left-excess product inequality on `Slot4` for disjoint group subsets `I₁, I₂`. -/
private lemma cap1_left_grouped_cut {S : Finset α} (hS : IsDesignatedAntichain S)
    (hcard : S.card = 4) (hcaps : HasSideCaps S 1 1)
    (hspecDU : Slot4Spec S (lowerDist S) (upperDist S))
    (f : Fin 4 ≃ S) (j : Fin 4) (I₁ I₂ : Finset (Fin 4)) (hdisj : Disjoint I₁ I₂) :
    let hR : Slot4Spec S (lowerDist S) (cap1ER f {j}) :=
      ⟨hS, Finset.Subset.rfl, Finset.sdiff_subset,
       fun _ _ hx hy hlt => lowerDist_downward hx hy hlt,
       (cap1Spec hS hcard hcaps f ∅ {j}).hER_up, hspecDU.hDU⟩
    let WR : ℝ := (Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) : ℝ)
    let exc (i : Fin 4) : ℝ :=
      (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
        (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ) - WR
    (∑ i ∈ I₁, exc i) * (∑ i ∈ I₂, exc i) ≤ WR ^ 2 := by
  classical
  intro hR WR exc
  have hunion : cap1EL f I₁ ∪ cap1EL f I₂ = lowerDist S := by
    ext d; simp only [cap1EL, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
    · intro hD
      by_contra hnot; push Not at hnot
      obtain ⟨i₁, hi₁, hd₁⟩ := hnot.1 hD
      obtain ⟨i₂, hi₂, hd₂⟩ := hnot.2 hD
      have hne : i₁ ≠ i₂ := fun hEq => Finset.disjoint_left.1 hdisj hi₁ (hEq ▸ hi₂)
      exact Finset.disjoint_left.1 (cap1GrpL_disj hcaps f hne) hd₁ hd₂
  have hraw := slot4_left_product_raw (cap1Spec hS hcard hcaps f I₁ {j})
    (cap1Spec hS hcard hcaps f I₂ {j}) hR hunion
  have hgroup_le : ∀ (I : Finset (Fin 4)),
      (∑ i ∈ I, exc i) ≤
        (Nat.card (LinExt (Slot4 S (cap1EL f I) (cap1ER f {j})
          (cap1Spec hS hcard hcaps f I {j}))) : ℝ) - WR ∧
      0 ≤ ∑ i ∈ I, exc i := by
    intro I
    let M := Slot4 S (cap1EL f I) (cap1ER f {j}) (cap1Spec hS hcard hcaps f I {j})
    let _ : Fintype (LinExt M) := Fintype.ofFinite _
    let baseSet : Finset (LinExt M) := Finset.univ.filter fun L =>
      ∀ d : {x : α // x ∉ S}, d.1 ∈ lowerDist S → L.Before ⟨.inr d⟩ ⟨.inl 0⟩
    let excI (i : Fin 4) : Finset (LinExt M) := Finset.univ.filter fun L =>
      (∃ d : {x : α // x ∉ S}, d.1 ∈ cap1GrpL f i ∧ L.Before ⟨.inl 0⟩ ⟨.inr d⟩) ∧
      (∀ d : {x : α // x ∉ S}, d.1 ∈ lowerDist S \ cap1GrpL f i → L.Before ⟨.inr d⟩ ⟨.inl 0⟩)
    have hdisj_exc : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → Disjoint (excI i₁) (excI i₂) := by
      intro i₁ _ i₂ _ hne
      rw [Finset.disjoint_left]; intro L h1 h2
      obtain ⟨⟨d, hd1, hlt⟩, _⟩ := (Finset.mem_filter.1 h1).2
      obtain ⟨_, hall2⟩ := (Finset.mem_filter.1 h2).2
      have hd_not2 : d.1 ∉ cap1GrpL f i₂ := fun hd2 =>
        Finset.disjoint_left.1 (cap1GrpL_disj hcaps f hne) hd1 hd2
      exact L.before_asymm hlt (hall2 d (Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hd1).1, hd_not2⟩))
    have hdisj_base : Disjoint baseSet (I.biUnion excI) := by
      rw [Finset.disjoint_left]; intro L hb he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 he
      obtain ⟨⟨d, hd, hlt⟩, _⟩ := (Finset.mem_filter.1 hi).2
      exact L.before_asymm hlt ((Finset.mem_filter.1 hb).2 d (Finset.mem_filter.1 hd).1)
    have hbase_cardM :
        baseSet.card = Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) := by
      let eC : Slot4 S (lowerDist S) (cap1ER f {j}) hR ≃ M :=
        { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hcf := Fintype.card_congr eC
      have heq : Nat.card {L : LinExt M // ∀ d : {x : α // x ∉ S},
          d.1 ∈ lowerDist S → L.Before ⟨.inr d⟩ ⟨.inl 0⟩} =
          Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) := Nat.card_congr
        { toFun := fun ⟨L, hb⟩ =>
            ⟨(eC.trans L.1).trans (finCongr hcf.symm), fun a b hab => by
              change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
              rcases a with ⟨va⟩; rcases b with ⟨vb⟩
              rcases va with ka | xa <;> rcases vb with kb | xb
              · exact L.2 (show (⟨.inl ka⟩ : M) < ⟨.inl kb⟩ from hab)
              · exact L.2 (show (⟨.inl ka⟩ : M) < ⟨.inr xb⟩ from hab)
              · by_cases h0 : kb = 0
                · subst h0; exact hb xa hab.1
                · exact L.2 (show (⟨.inr xa⟩ : M) < ⟨.inl kb⟩ from
                    ⟨hab.1, fun h => False.elim (h0 h)⟩)
              · exact L.2 (show (⟨.inr xa⟩ : M) < ⟨.inr xb⟩ from hab)⟩
          invFun := fun L =>
            ⟨⟨(eC.symm.trans L.1).trans (finCongr hcf), fun a b hab => by
              change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
              apply L.2; rcases a with ⟨va⟩; rcases b with ⟨vb⟩
              rcases va with ka | xa <;> rcases vb with kb | xb
              · exact hab
              · exact hab
              · exact ⟨hab.1, fun _ => hab.1⟩
              · exact hab⟩,
            fun d hd => by
              change (L.1 ⟨.inr d⟩).val < (L.1 ⟨.inl 0⟩).val
              exact L.2 (show (⟨.inr d⟩ : Slot4 S _ _ hR) < ⟨.inl 0⟩ from ⟨hd, fun _ => hd⟩)⟩
          left_inv := fun ⟨L, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
          right_inv := fun L => by
            apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp }
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at heq
    have hexc_cardM : ∀ i ∈ I, (excI i).card +
        Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) =
        Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
          (cap1Spec hS hcard hcaps f {i} {j}))) := by
      intro i hiI
      let Ai := Slot4 S (cap1EL f {i}) (cap1ER f {j}) (cap1Spec hS hcard hcaps f {i} {j})
      let _ : Fintype (LinExt Ai) := Fintype.ofFinite _
      let eC : Ai ≃ M :=
        { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hcf := Fintype.card_congr eC
      have hEL_sub : cap1EL f I ⊆ cap1EL f {i} :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.singleton_subset_iff.2 hiI))
      let hasExc (L : LinExt Ai) : Prop :=
        ∃ d : {x : α // x ∉ S}, d.1 ∈ cap1GrpL f i ∧ L.Before ⟨.inl 0⟩ ⟨.inr d⟩
      have hbi : Nat.card {L : LinExt M //
          (∃ d : {x : α // x ∉ S}, d.1 ∈ cap1GrpL f i ∧ L.Before ⟨.inl 0⟩ ⟨.inr d⟩) ∧
          (∀ d : {x : α // x ∉ S}, d.1 ∈ lowerDist S \ cap1GrpL f i →
            L.Before ⟨.inr d⟩ ⟨.inl 0⟩)} =
          Nat.card {L : LinExt Ai // hasExc L} := Nat.card_congr
        { toFun := fun ⟨L, h1, h2⟩ =>
            ⟨⟨(eC.trans L.1).trans (finCongr hcf.symm), fun a b hab => by
              change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
              rcases a with ⟨va⟩; rcases b with ⟨vb⟩
              rcases va with ka | xa <;> rcases vb with kb | xb
              · exact L.2 (show (⟨.inl ka⟩ : M) < ⟨.inl kb⟩ from hab)
              · exact L.2 (show (⟨.inl ka⟩ : M) < ⟨.inr xb⟩ from hab)
              · by_cases h0 : kb = 0
                · subst h0
                  have hx_not : xa.1 ∉ cap1GrpL f i := fun hm =>
                    (Finset.mem_sdiff.1 (hab.2 rfl)).2 (by simpa using hm)
                  exact h2 xa (Finset.mem_sdiff.2 ⟨hab.1, hx_not⟩)
                · exact L.2 (show (⟨.inr xa⟩ : M) < ⟨.inl kb⟩ from
                    ⟨hab.1, fun h => False.elim (h0 h)⟩)
              · exact L.2 (show (⟨.inr xa⟩ : M) < ⟨.inr xb⟩ from hab)⟩,
            by obtain ⟨d, hd, hlt⟩ := h1; exact ⟨d, hd, hlt⟩⟩
          invFun := fun ⟨L, h1⟩ =>
            ⟨⟨(eC.symm.trans L.1).trans (finCongr hcf), fun a b hab => by
              change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
              apply L.2; rcases a with ⟨va⟩; rcases b with ⟨vb⟩
              rcases va with ka | xa <;> rcases vb with kb | xb
              · exact hab
              · exact hab
              · exact ⟨hab.1, fun hk => hEL_sub (hab.2 hk)⟩
              · exact hab⟩,
            by obtain ⟨d, hd, hlt⟩ := h1; exact ⟨d, hd, hlt⟩,
            fun d hd => by
              change (L.1 ⟨.inr d⟩).val < (L.1 ⟨.inl 0⟩).val
              obtain ⟨hdD, hdnot⟩ := Finset.mem_sdiff.1 hd
              exact L.2 (show (⟨.inr d⟩ : Ai) < ⟨.inl 0⟩ from ⟨hdD, fun _ =>
                Finset.mem_sdiff.2 ⟨hdD, by simpa using hdnot⟩⟩)⟩
          left_inv := fun ⟨L, _, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
          right_inv := fun ⟨L, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp }
      have hnoExc : Nat.card {L : LinExt Ai // ¬ hasExc L} =
          Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) := by
        let eR : Slot4 S (lowerDist S) (cap1ER f {j}) hR ≃ Ai :=
          { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hcfR := Fintype.card_congr eR
        exact Nat.card_congr
          { toFun := fun ⟨L, hne⟩ =>
              ⟨(eR.trans L.1).trans (finCongr hcfR.symm), fun a b hab => by
                change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
                rcases a with ⟨va⟩; rcases b with ⟨vb⟩
                rcases va with ka | xa <;> rcases vb with kb | xb
                · exact L.2 (show (⟨.inl ka⟩ : Ai) < ⟨.inl kb⟩ from hab)
                · exact L.2 (show (⟨.inl ka⟩ : Ai) < ⟨.inr xb⟩ from hab)
                · by_cases h0 : kb = 0
                  · subst h0
                    by_cases hm : xa.1 ∈ cap1GrpL f i
                    · have hnot : ¬ L.Before ⟨.inl 0⟩ ⟨.inr xa⟩ := fun h => hne ⟨xa, hm, h⟩
                      have hne' : (⟨.inr xa⟩ : Ai) ≠ ⟨.inl 0⟩ := fun hEq => by cases hEq
                      exact (L.before_or_before hne').resolve_right hnot
                    · exact L.2 (show (⟨.inr xa⟩ : Ai) < ⟨.inl 0⟩ from ⟨hab.1, fun _ =>
                        Finset.mem_sdiff.2 ⟨hab.1, by simpa using hm⟩⟩)
                  · exact L.2 (show (⟨.inr xa⟩ : Ai) < ⟨.inl kb⟩ from
                      ⟨hab.1, fun h => False.elim (h0 h)⟩)
                · exact L.2 (show (⟨.inr xa⟩ : Ai) < ⟨.inr xb⟩ from hab)⟩
            invFun := fun L =>
              ⟨⟨(eR.symm.trans L.1).trans (finCongr hcfR), fun a b hab => by
                change (L.1 ⟨a.val⟩).val < (L.1 ⟨b.val⟩).val
                apply L.2; rcases a with ⟨va⟩; rcases b with ⟨vb⟩
                rcases va with ka | xa <;> rcases vb with kb | xb
                · exact hab
                · exact hab
                · exact ⟨hab.1, fun _ => hab.1⟩
                · exact hab⟩,
              by
                rintro ⟨d, hd, hlt⟩
                have hD : d.1 ∈ lowerDist S := (Finset.mem_filter.1 hd).1
                have hgt : L.Before ⟨.inr d⟩ ⟨.inl 0⟩ :=
                  L.2 (show (⟨.inr d⟩ : Slot4 S _ _ hR) < ⟨.inl 0⟩ from ⟨hD, fun _ => hD⟩)
                exact lt_asymm hlt hgt⟩
            left_inv := fun ⟨L, _⟩ => by
              apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp
            right_inv := fun L => by
              apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; simp }
      have htot : (Finset.univ.filter hasExc).card + (Finset.univ.filter fun L => ¬ hasExc L).card =
          Nat.card (LinExt Ai) := by
        have hu : (Finset.univ.filter hasExc) ∪ (Finset.univ.filter fun L => ¬ hasExc L) =
            Finset.univ := by ext L; simp; tauto
        have hd : Disjoint (Finset.univ.filter hasExc) (Finset.univ.filter fun L => ¬ hasExc L) :=
          Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, ← Nat.card_eq_fintype_card]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnoExc
      have hbi' : (excI i).card = (Finset.univ.filter hasExc).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
          Nat.card_eq_fintype_card, Fintype.card_subtype] at hbi
        exact hbi
      change (excI i).card + Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) =
        Nat.card (LinExt Ai)
      omega
    have htot_le : Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j}) hR)) +
        ∑ i ∈ I, (excI i).card ≤ Nat.card (LinExt M) := by
      rw [← hbase_cardM, ← Finset.card_biUnion hdisj_exc,
        ← Finset.card_union_of_disjoint hdisj_base, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    have hsum_eq : (∑ i ∈ I, exc i) = ((∑ i ∈ I, (excI i).card : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : ((excI i).card : ℝ) + WR =
          (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
            (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ) := by
        dsimp only [WR]; exact_mod_cast hexc_cardM i hi
      dsimp only [exc]; linarith
    have htot_r : WR + ((∑ i ∈ I, (excI i).card : ℕ) : ℝ) ≤ (Nat.card (LinExt M) : ℝ) := by
      dsimp only [WR]; exact_mod_cast htot_le
    exact ⟨by linarith, by rw [hsum_eq]; exact Nat.cast_nonneg _⟩
  obtain ⟨hle1, hnn1⟩ := hgroup_le I₁
  obtain ⟨hle2, hnn2⟩ := hgroup_le I₂
  exact (mul_le_mul hle1 hle2 hnn2 (hnn1.trans hle1)).trans hraw

/-- Grouped right-excess product inequality on `Slot4` (dual of `cap1_left_grouped_cut`). -/
private lemma cap1_right_grouped_cut {S : Finset α} (hS : IsDesignatedAntichain S)
    (hcard : S.card = 4) (hcaps : HasSideCaps S 1 1)
    (hspecDU : Slot4Spec S (lowerDist S) (upperDist S))
    (f : Fin 4 ≃ S) (i : Fin 4) (J₁ J₂ : Finset (Fin 4)) (hdisj : Disjoint J₁ J₂) :
    let hL : Slot4Spec S (cap1EL f {i}) (upperDist S) :=
      ⟨hS, Finset.sdiff_subset, Finset.Subset.rfl, (cap1Spec hS hcard hcaps f {i} ∅).hEL_down,
       fun _ _ hx hy hlt => upperDist_upward hx hy hlt, hspecDU.hDU⟩
    let WL : ℝ := (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (upperDist S) hL)) : ℝ)
    let exc (j : Fin 4) : ℝ :=
      (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
        (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ) - WL
    (∑ j ∈ J₁, exc j) * (∑ j ∈ J₂, exc j) ≤ WL ^ 2 := by
  classical
  intro hL WL exc
  let S' := S.map OrderDual.toDual.toEmbedding
  have hS' : IsDesignatedAntichain S' := isDesignatedAntichain_dual hS
  have hcard' : S'.card = 4 := by simp [S', hcard]
  have hcaps' : HasSideCaps S' 1 1 := hasSideCaps_dual hcaps
  let f' : Fin 4 ≃ S' :=
    { toFun := fun k => ⟨OrderDual.toDual (f k).1, Finset.mem_map.2 ⟨_, (f k).2, rfl⟩⟩
      invFun := fun x => f.symm ⟨OrderDual.ofDual x.1, by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 x.2; exact by cases hyx; exact hy⟩
      left_inv := fun k => by simp
      right_inv := fun x => by
        apply Subtype.ext; dsimp only; rw [Equiv.apply_symm_apply]
        exact OrderDual.toDual_ofDual x.1 }
  have hmapU := map_upperDist_toDual S
  have hmapD : (lowerDist S).map OrderDual.toDual.toEmbedding = upperDist S' := by
    ext x; simp only [S', Finset.mem_map, Equiv.coe_toEmbedding, mem_lowerDist, mem_upperDist]
    constructor
    · rintro ⟨y, ⟨hnot, t, ht, hyt⟩, rfl⟩
      exact ⟨by rintro ⟨z, hz, hzy⟩; exact hnot (by cases hzy; exact hz),
        OrderDual.toDual t, ⟨t, ht, rfl⟩, hyt⟩
    · rintro ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩
      exact ⟨OrderDual.ofDual x, ⟨fun hm => hnot ⟨OrderDual.ofDual x, hm, rfl⟩, t, ht, hlt⟩, rfl⟩
  have hspecDU' : Slot4Spec S' (lowerDist S') (upperDist S') := by
    have htmp := slot4Spec_dual hspecDU; rwa [hmapU, hmapD] at htmp
  have hcut := cap1_left_grouped_cut hS' hcard' hcaps' hspecDU' f' i J₁ J₂ hdisj
  have hEL_eq : ∀ J : Finset (Fin 4),
      cap1EL f' J = (cap1ER f J).map OrderDual.toDual.toEmbedding := by
    intro J; ext x
    dsimp only [cap1EL, cap1ER, S']
    rw [← hmapU]
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding,
      mem_cap1GrpL, mem_cap1GrpR]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
      refine ⟨y, ⟨hy, fun ⟨j, hj, hyU, hinc⟩ => hnot ⟨j, hj, ?_, hinc.2, hinc.1⟩⟩, rfl⟩
      rw [← hmapU]; exact Finset.mem_map.2 ⟨y, hyU, rfl⟩
    · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun ⟨j, hj, _, hinc⟩ => hnot ⟨j, hj, hy, hinc.2, hinc.1⟩⟩
  have hER_eq : ∀ I : Finset (Fin 4),
      cap1ER f' I = (cap1EL f I).map OrderDual.toDual.toEmbedding := by
    intro I; ext x
    dsimp only [cap1EL, cap1ER]
    rw [← hmapD]
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding,
      mem_cap1GrpL, mem_cap1GrpR]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
      refine ⟨y, ⟨hy, fun ⟨k, hk, hyD, hinc⟩ => hnot ⟨k, hk, ?_, hinc.2, hinc.1⟩⟩, rfl⟩
      rw [← hmapD]; exact Finset.mem_map.2 ⟨y, hyD, rfl⟩
    · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun ⟨k, hk, _, hinc⟩ => hnot ⟨k, hk, hy, hinc.2, hinc.1⟩⟩
  have hWL_eq : (Nat.card (LinExt (Slot4 S' (lowerDist S') (cap1ER f' {i})
      ⟨hS', Finset.Subset.rfl, Finset.sdiff_subset,
       fun _ _ hx hy hlt => lowerDist_downward hx hy hlt,
       (cap1Spec hS' hcard' hcaps' f' ∅ {i}).hER_up, hspecDU'.hDU⟩)) : ℝ) = WL := by
    congr 1
    exact (card_linExt_slot4_congr _ (slot4Spec_dual hL) hmapU.symm (hER_eq {i})).trans
      (card_linExt_slot4_dual hL)
  have hW_eq : ∀ j : Fin 4,
      (Nat.card (LinExt (Slot4 S' (cap1EL f' {j}) (cap1ER f' {i})
        (cap1Spec hS' hcard' hcaps' f' {j} {i}))) : ℝ) =
      (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
        (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ) := fun j => by
    congr 1
    exact (card_linExt_slot4_congr _ (slot4Spec_dual (cap1Spec hS hcard hcaps f {i} {j}))
      (hEL_eq {j}) (hER_eq {i})).trans (card_linExt_slot4_dual _)
  simpa only [hWL_eq, hW_eq] using hcut

private def endpointCoeff (a b i j : Fin 4) : ℤ :=
  ∑ π ∈ Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = j,
    (1 - 3 * (if π.symm a < π.symm b then (1 : ℤ) else -1))

private def endpointCoeffVal (a b i j : Fin 4) : ℤ :=
  if i = j then 0
  else if a = i ∨ b = j then -4
  else if a = j ∨ b = i then 8
  else 2

private lemma endpointCoeff_eq_val {a b : Fin 4} (hab : a ≠ b) (i j : Fin 4) :
    endpointCoeff a b i j = endpointCoeffVal a b i j := by
  classical
  by_cases hij : i = j
  · subst hij
    have hemp : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = i) = ∅ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h0 h3
      have := π.injective (h0.trans h3.symm); exact (by decide : (0 : Fin 4) ≠ 3) this
    simp [endpointCoeff, endpointCoeffVal, hemp]
  · have hcard_rem : (Finset.univ \ ({i, j} : Finset (Fin 4))).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hij]
    obtain ⟨u, v, huv, hrem⟩ := Finset.card_eq_two.1 hcard_rem
    have hmem_rem : ∀ x : Fin 4, x ∈ ({u, v} : Finset (Fin 4)) ↔ x ≠ i ∧ x ≠ j := by
      intro x; rw [← hrem, Finset.mem_sdiff]; simp [Finset.mem_insert, Finset.mem_singleton]
    have hui : u ≠ i := ((hmem_rem u).1 (Finset.mem_insert_self _ _)).1
    have huj : u ≠ j := ((hmem_rem u).1 (Finset.mem_insert_self _ _)).2
    have hvi : v ≠ i := ((hmem_rem v).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    have hvj : v ≠ j := ((hmem_rem v).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
    let mkP (x y : Fin 4) (hxy : x ≠ y) (hxi : x ≠ i) (hxj : x ≠ j) (hyi : y ≠ i) (hyj : y ≠ j) :
        Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (fun k : Fin 4 =>
        match k.val with | 0 => i | 1 => x | 2 => y | _ => j)
        ((Finite.injective_iff_bijective).1 fun k₁ k₂ h => by
          fin_cases k₁ <;> fin_cases k₂ <;> simp_all [Ne.symm])
    let π₁ := mkP u v huv hui huj hvi hvj
    let π₂ := mkP v u huv.symm hvi hvj hui huj
    have hπ12 : π₁ ≠ π₂ := fun h => huv (congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h)
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = j) =
        {π₁, π₂} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h3⟩
        have h1_mem : π 1 ∈ ({u, v} : Finset (Fin 4)) := (hmem_rem (π 1)).2
          ⟨fun h => (by decide : (1 : Fin 4) ≠ 0) (π.injective (h.trans h0.symm)),
           fun h => (by decide : (1 : Fin 4) ≠ 3) (π.injective (h.trans h3.symm))⟩
        have h2_mem : π 2 ∈ ({u, v} : Finset (Fin 4)) := (hmem_rem (π 2)).2
          ⟨fun h => (by decide : (2 : Fin 4) ≠ 0) (π.injective (h.trans h0.symm)),
           fun h => (by decide : (2 : Fin 4) ≠ 3) (π.injective (h.trans h3.symm))⟩
        have h12 : π 1 ≠ π 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (π.injective h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
        rcases h1_mem with h1u | h1v
        · rcases h2_mem with h2u | h2v
          · exact False.elim (h12 (h1u.trans h2u.symm))
          · left; apply Equiv.ext; intro k; fin_cases k <;> simp [π₁, mkP, h0, h3, h1u, h2v]
        · rcases h2_mem with h2u | h2v
          · right; apply Equiv.ext; intro k; fin_cases k <;> simp [π₂, mkP, h0, h3, h1v, h2u]
          · exact False.elim (h12 (h1v.trans h2v.symm))
      · rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩
    have hπ1_0 : π₁.symm i = 0 := π₁.symm_apply_eq.2 rfl
    have hπ1_1 : π₁.symm u = 1 := π₁.symm_apply_eq.2 rfl
    have hπ1_2 : π₁.symm v = 2 := π₁.symm_apply_eq.2 rfl
    have hπ1_3 : π₁.symm j = 3 := π₁.symm_apply_eq.2 rfl
    have hπ2_0 : π₂.symm i = 0 := π₂.symm_apply_eq.2 rfl
    have hπ2_1 : π₂.symm v = 1 := π₂.symm_apply_eq.2 rfl
    have hπ2_2 : π₂.symm u = 2 := π₂.symm_apply_eq.2 rfl
    have hπ2_3 : π₂.symm j = 3 := π₂.symm_apply_eq.2 rfl
    have hsum : endpointCoeff a b i j =
        (1 - 3 * (if π₁.symm a < π₁.symm b then (1 : ℤ) else -1)) +
        (1 - 3 * (if π₂.symm a < π₂.symm b then (1 : ℤ) else -1)) := by
      unfold endpointCoeff; rw [hfilt, Finset.sum_pair hπ12]
    rw [hsum]; unfold endpointCoeffVal; simp only [hij, ↓reduceIte]
    have hlt_iff_pos : ∀ (π : Equiv.Perm (Fin 4)), π 0 = i → π 3 = j →
        (a = i → π.symm a < π.symm b) ∧ (b = j → π.symm a < π.symm b) ∧
        (a = j → ¬ π.symm a < π.symm b) ∧ (b = i → ¬ π.symm a < π.symm b) := by
      intro π h0 h3
      have hi0 : π.symm i = 0 := π.symm_apply_eq.2 h0.symm
      have hj3 : π.symm j = 3 := π.symm_apply_eq.2 h3.symm
      refine ⟨fun ha => ?_, fun hb => ?_, fun ha => ?_, fun hb => ?_⟩
      · rw [ha, hi0]
        exact Fin.pos_iff_ne_zero.2 (fun h => hab (ha ▸ π.symm.injective (hi0.trans h.symm)))
      · rw [hb, hj3]
        have hne3 : π.symm a ≠ 3 := fun h => hab (π.symm.injective (h.trans (hb ▸ hj3).symm))
        have := (π.symm a).isLt; exact Fin.lt_def.2 (by
          have : (π.symm a).val ≠ 3 := fun h => hne3 (Fin.ext h); omega)
      · rw [ha, hj3]; exact not_lt.2 (Fin.le_def.2 (by have := (π.symm b).isLt; omega))
      · rw [hb, hi0]; exact not_lt.2 (Fin.zero_le _)
    have hc1 := hlt_iff_pos π₁ rfl rfl
    have hc2 := hlt_iff_pos π₂ rfl rfl
    by_cases h1 : a = i ∨ b = j
    · simp only [h1, ↓reduceIte]
      have hlt1 : π₁.symm a < π₁.symm b := h1.elim hc1.1 hc1.2.1
      have hlt2 : π₂.symm a < π₂.symm b := h1.elim hc2.1 hc2.2.1
      simp [hlt1, hlt2]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a = j ∨ b = i
      · simp only [h2, ↓reduceIte]
        have hlt1 : ¬ π₁.symm a < π₁.symm b := h2.elim hc1.2.2.1 hc1.2.2.2
        have hlt2 : ¬ π₂.symm a < π₂.symm b := h2.elim hc2.2.2.1 hc2.2.2.2
        simp [hlt1, hlt2]
      · simp only [h2, ↓reduceIte]
        push Not at h1 h2
        have ha_mem : a ∈ ({u, v} : Finset (Fin 4)) := (hmem_rem a).2 ⟨h1.1, h2.1⟩
        have hb_mem : b ∈ ({u, v} : Finset (Fin 4)) := (hmem_rem b).2 ⟨h2.2, h1.2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
        · exact False.elim (hab rfl)
        · rw [hπ1_1, hπ1_2, hπ2_2, hπ2_1]; decide
        · rw [hπ1_2, hπ1_1, hπ2_1, hπ2_2]; decide
        · exact False.elim (hab rfl)

private lemma cap1_bias_row {S : Finset α} (hS : IsDesignatedAntichain S) (hcard : S.card = 4)
    (hcaps : HasSideCaps S 1 1) (f : Fin 4 ≃ S) (C : ℝ)
    (hZ_pos : 0 < (Nat.card (LinExt α) : ℝ))
    {a b : Fin 4} (hab : a < b)
    (hgt : 1 / 3 - 10 * C / (3 * (Nat.card (LinExt α) : ℝ)) < signedBias (f a).1 (f b).1) :
    (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal a b i j : ℝ) *
      (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
        (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ)) < 10 * C := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite _
  let Z : ℝ := (Nat.card (LinExt α) : ℝ)
  have hne : (f a).1 ≠ (f b).1 := fun h => hab.ne (f.injective (Subtype.ext h))
  rw [signedBias_eq_avg_sign hne] at hgt
  have hZ_eq : (Fintype.card (LinExt α) : ℝ) = Z := by
    dsimp only [Z]; rw [Nat.card_eq_fintype_card]
  rw [hZ_eq] at hgt
  have hmul : Z - 3 * ∑ L : LinExt α, signOf L (f a).1 (f b).1 < 10 * C := by
    have h1 : (1 / 3 - 10 * C / (3 * Z)) * Z < ∑ L : LinExt α, signOf L (f a).1 (f b).1 :=
      (lt_div_iff₀ hZ_pos).1 hgt
    have hneZ : Z ≠ 0 := hZ_pos.ne'
    have h2 : 3 * ((1 / 3 - 10 * C / (3 * Z)) * Z) = Z - 10 * C := by
      field_simp [hneZ]
    linarith
  have hfib_card : ∀ π : Equiv.Perm (Fin 4),
      ((Finset.univ.filter fun L : LinExt α => ordOf4 f L = π).card : ℝ) =
        (Nat.card (LinExt (Slot4 S (cap1EL f {π 0}) (cap1ER f {π 3})
          (cap1Spec hS hcard hcaps f {π 0} {π 3}))) : ℝ) := fun π => by
    have h1 := cap1_perm_card hS hcard hcaps f π
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  have hsum_eq : Z - 3 * ∑ L : LinExt α, signOf L (f a).1 (f b).1 =
      ∑ π : Equiv.Perm (Fin 4),
        (1 - 3 * (if π.symm a < π.symm b then (1 : ℝ) else -1)) *
          (Nat.card (LinExt (Slot4 S (cap1EL f {π 0}) (cap1ER f {π 3})
            (cap1Spec hS hcard hcaps f {π 0} {π 3}))) : ℝ) := by
    have hZ_sum : Z = ∑ _L : LinExt α, (1 : ℝ) := by rw [← hZ_eq]; simp
    rw [hZ_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (LinExt α)))
      (t := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
      (g := ordOf4 f) (fun _ _ => Finset.mem_univ _)
      (fun L => (1 : ℝ) - 3 * signOf L (f a).1 (f b).1)
    rw [← hfib]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hsign_eq : ∀ L ∈ Finset.univ.filter fun L : LinExt α => ordOf4 f L = π,
        (1 : ℝ) - 3 * signOf L (f a).1 (f b).1 =
          1 - 3 * (if π.symm a < π.symm b then (1 : ℝ) else -1) := by
      intro L hL
      have hord := (ordOf4_spec f L π).1 (Finset.mem_filter.1 hL).2
      unfold signOf
      by_cases hlt : π.symm a < π.symm b
      · have hb : L.Before (f a).1 (f b).1 := by simpa using hord (π.symm a) (π.symm b) hlt
        simp [hlt, hb]
      · have hgt' : π.symm b < π.symm a :=
          lt_of_le_of_ne (not_lt.1 hlt) (fun h => hab.ne (π.symm.injective h).symm)
        have hb : ¬ L.Before (f a).1 (f b).1 :=
          L.before_asymm (by simpa using hord (π.symm b) (π.symm a) hgt')
        simp [hlt, hb]
    rw [Finset.sum_congr rfl hsign_eq, Finset.sum_const, nsmul_eq_mul, hfib_card π, mul_comm]
  have hfib2 := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
    (t := (Finset.univ : Finset (Fin 4 × Fin 4)))
    (g := fun π => (π 0, π 3)) (fun _ _ => Finset.mem_univ _)
    (fun π => (1 - 3 * (if π.symm a < π.symm b then (1 : ℝ) else -1)) *
      (Nat.card (LinExt (Slot4 S (cap1EL f {π 0}) (cap1ER f {π 3})
        (cap1Spec hS hcard hcaps f {π 0} {π 3}))) : ℝ))
  have hexp : (∑ π : Equiv.Perm (Fin 4),
        (1 - 3 * (if π.symm a < π.symm b then (1 : ℝ) else -1)) *
          (Nat.card (LinExt (Slot4 S (cap1EL f {π 0}) (cap1ER f {π 3})
            (cap1Spec hS hcard hcaps f {π 0} {π 3}))) : ℝ)) =
      ∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal a b i j : ℝ) *
        (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
          (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ) := by
    rw [← hfib2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => (π 0, π 3) = (i, j)) =
        Finset.univ.filter fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = j := by
      ext π; simp [Prod.ext_iff]
    rw [hfilt]
    have hcongr : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => π 0 = i ∧ π 3 = j),
        (1 - 3 * (if π.symm a < π.symm b then (1 : ℝ) else -1)) *
          (Nat.card (LinExt (Slot4 S (cap1EL f {π 0}) (cap1ER f {π 3})
            (cap1Spec hS hcard hcaps f {π 0} {π 3}))) : ℝ) =
        (1 - 3 * (if π.symm a < π.symm b then (1 : ℝ) else -1)) *
          (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
            (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ) := by
      intro π hπ; obtain ⟨h0, h3⟩ := (Finset.mem_filter.1 hπ).2; rw [h0, h3]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    congr 1
    rw [← endpointCoeff_eq_val hab.ne i j]
    dsimp only [endpointCoeff]; push_cast
    refine Finset.sum_congr rfl fun π _ => ?_; split_ifs <;> norm_num
  linarith

end FourCapOneHelpers

section FourCapOneMain

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Helper expanding a single `endpointCoeffVal` bias row without heavy tactics. -/
private lemma cap1_bias_row_01 (C : ℝ) (L R : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ)
    (h : (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal 0 1 i j : ℝ) *
      (C + L i + R j + K i j)) < 10 * C) :
    12 * C + (-6) * L 0 + 12 * L 1 + 3 * L 2 + 3 * L 3 +
      12 * R 0 + (-6) * R 1 + 3 * R 2 + 3 * R 3 +
      (-2) * K 0 1 + (-2) * K 0 2 + (-2) * K 0 3 +
      4 * K 1 0 + 4 * K 1 2 + 4 * K 1 3 +
      4 * K 2 0 + (-2) * K 2 1 + K 2 3 +
      4 * K 3 0 + (-2) * K 3 1 + K 3 2 < 5 * C := by
  simp only [Fin.sum_univ_four, endpointCoeffVal] at h; norm_num at h; linarith

private lemma cap1_bias_row_02 (C : ℝ) (L R : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ)
    (h : (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal 0 2 i j : ℝ) *
      (C + L i + R j + K i j)) < 10 * C) :
    12 * C + (-6) * L 0 + 3 * L 1 + 12 * L 2 + 3 * L 3 +
      12 * R 0 + 3 * R 1 + (-6) * R 2 + 3 * R 3 +
      (-2) * K 0 1 + (-2) * K 0 2 + (-2) * K 0 3 +
      4 * K 1 0 + (-2) * K 1 2 + K 1 3 +
      4 * K 2 0 + 4 * K 2 1 + 4 * K 2 3 +
      4 * K 3 0 + K 3 1 + (-2) * K 3 2 < 5 * C := by
  simp only [Fin.sum_univ_four, endpointCoeffVal] at h; norm_num at h; linarith

private lemma cap1_bias_row_03 (C : ℝ) (L R : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ)
    (h : (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal 0 3 i j : ℝ) *
      (C + L i + R j + K i j)) < 10 * C) :
    12 * C + (-6) * L 0 + 3 * L 1 + 3 * L 2 + 12 * L 3 +
      12 * R 0 + 3 * R 1 + 3 * R 2 + (-6) * R 3 +
      (-2) * K 0 1 + (-2) * K 0 2 + (-2) * K 0 3 +
      4 * K 1 0 + K 1 2 + (-2) * K 1 3 +
      4 * K 2 0 + K 2 1 + (-2) * K 2 3 +
      4 * K 3 0 + 4 * K 3 1 + 4 * K 3 2 < 5 * C := by
  simp only [Fin.sum_univ_four, endpointCoeffVal] at h; norm_num at h; linarith

private lemma cap1_bias_row_12 (C : ℝ) (L R : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ)
    (h : (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal 1 2 i j : ℝ) *
      (C + L i + R j + K i j)) < 10 * C) :
    12 * C + 3 * L 0 + (-6) * L 1 + 12 * L 2 + 3 * L 3 +
      3 * R 0 + 12 * R 1 + (-6) * R 2 + 3 * R 3 +
      4 * K 0 1 + (-2) * K 0 2 + K 0 3 +
      (-2) * K 1 0 + (-2) * K 1 2 + (-2) * K 1 3 +
      4 * K 2 0 + 4 * K 2 1 + 4 * K 2 3 +
      K 3 0 + 4 * K 3 1 + (-2) * K 3 2 < 5 * C := by
  simp only [Fin.sum_univ_four, endpointCoeffVal] at h; norm_num at h; linarith

private lemma cap1_bias_row_13 (C : ℝ) (L R : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ)
    (h : (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal 1 3 i j : ℝ) *
      (C + L i + R j + K i j)) < 10 * C) :
    12 * C + 3 * L 0 + (-6) * L 1 + 3 * L 2 + 12 * L 3 +
      3 * R 0 + 12 * R 1 + 3 * R 2 + (-6) * R 3 +
      4 * K 0 1 + K 0 2 + (-2) * K 0 3 +
      (-2) * K 1 0 + (-2) * K 1 2 + (-2) * K 1 3 +
      K 2 0 + 4 * K 2 1 + (-2) * K 2 3 +
      4 * K 3 0 + 4 * K 3 1 + 4 * K 3 2 < 5 * C := by
  simp only [Fin.sum_univ_four, endpointCoeffVal] at h; norm_num at h; linarith

private lemma cap1_bias_row_23 (C : ℝ) (L R : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ)
    (h : (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal 2 3 i j : ℝ) *
      (C + L i + R j + K i j)) < 10 * C) :
    12 * C + 3 * L 0 + 3 * L 1 + (-6) * L 2 + 12 * L 3 +
      3 * R 0 + 3 * R 1 + 12 * R 2 + (-6) * R 3 +
      K 0 1 + 4 * K 0 2 + (-2) * K 0 3 +
      K 1 0 + 4 * K 1 2 + (-2) * K 1 3 +
      (-2) * K 2 0 + (-2) * K 2 1 + (-2) * K 2 3 +
      4 * K 3 0 + 4 * K 3 1 + 4 * K 3 2 < 5 * C := by
  simp only [Fin.sum_univ_four, endpointCoeffVal] at h; norm_num at h; linarith

/-- Purely algebraic bridge from abstract `C, L, R, K` parameters to
`noFourNearCanonicalMajorities`. -/
private lemma cap1_apply_noFour (C : ℝ) (L R : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ)
    (hC_pos : 0 < C) (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ j, 0 ≤ R j) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hbias : ∀ a b : Fin 4, a < b →
      (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal a b i j : ℝ) *
        (C + L i + R j + K i j)) < 10 * C)
    (hleft : ∀ (j : Fin 4) (I₁ I₂ : Finset (Fin 4)), Disjoint I₁ I₂ →
      (∑ i ∈ I₁, (L i + K i j)) * (∑ i ∈ I₂, (L i + K i j)) ≤ (C + R j) ^ 2)
    (hright : ∀ (i : Fin 4) (J₁ J₂ : Finset (Fin 4)), Disjoint J₁ J₂ →
      (∑ j ∈ J₁, (R j + K i j)) * (∑ j ∈ J₂, (R j + K i j)) ≤ (C + L i) ^ 2) : False := by
  have hb0 := cap1_bias_row_01 C L R K (hbias 0 1 (by decide))
  have hb1 := cap1_bias_row_02 C L R K (hbias 0 2 (by decide))
  have hb2 := cap1_bias_row_03 C L R K (hbias 0 3 (by decide))
  have hb3 := cap1_bias_row_12 C L R K (hbias 1 2 (by decide))
  have hb4 := cap1_bias_row_13 C L R K (hbias 1 3 (by decide))
  have hb5 := cap1_bias_row_23 C L R K (hbias 2 3 (by decide))
  have hp17 : (L 1 + K 1 0 + L 2 + K 2 0) * (L 0 + L 3 + K 3 0) ≤ (C + R 0) * (C + R 0) := by
    have h := hleft 0 {1, 2} {0, 3} (by decide)
    simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] at h
    have hnnA : 0 ≤ L 1 + K 1 0 + L 2 + K 2 0 := by
      linarith [hL_nn 1, hK_nn 1 0, hL_nn 2, hK_nn 2 0]
    have hleB : L 0 + L 3 + K 3 0 ≤ (L 0 + K 0 0) + (L 3 + K 3 0) := by linarith [hK_nn 0 0]
    calc (L 1 + K 1 0 + L 2 + K 2 0) * (L 0 + L 3 + K 3 0)
        ≤ (L 1 + K 1 0 + L 2 + K 2 0) * ((L 0 + K 0 0) + (L 3 + K 3 0)) :=
          mul_le_mul_of_nonneg_left hleB hnnA
      _ = ((L 1 + K 1 0) + (L 2 + K 2 0)) * ((L 0 + K 0 0) + (L 3 + K 3 0)) := by ring
      _ ≤ (C + R 0) ^ 2 := h
      _ = (C + R 0) * (C + R 0) := sq _
  have hp60 : (L 0 + K 0 2 + L 1 + K 1 2 + L 2) * (L 3 + K 3 2) ≤ (C + R 2) * (C + R 2) := by
    have h := hleft 2 {0, 1, 2} {3} (by decide)
    have hs1 : (∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), (L i + K i 2)) =
        (L 0 + K 0 2) + (L 1 + K 1 2) + (L 2 + K 2 2) := by simp [Finset.sum_insert, add_assoc]
    rw [hs1, Finset.sum_singleton] at h
    have hnnB : 0 ≤ L 3 + K 3 2 := add_nonneg (hL_nn 3) (hK_nn 3 2)
    have hleA : L 0 + K 0 2 + L 1 + K 1 2 + L 2 ≤
        (L 0 + K 0 2) + (L 1 + K 1 2) + (L 2 + K 2 2) := by linarith [hK_nn 2 2]
    exact (mul_le_mul_of_nonneg_right hleA hnnB).trans (h.trans_eq (sq _))
  have hp78 : (L 1 + K 1 3 + L 2 + K 2 3) * (L 0 + K 0 3 + L 3) ≤ (C + R 3) * (C + R 3) := by
    have h := hleft 3 {1, 2} {0, 3} (by decide)
    simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] at h
    have hnnA : 0 ≤ L 1 + K 1 3 + L 2 + K 2 3 := by
      linarith [hL_nn 1, hK_nn 1 3, hL_nn 2, hK_nn 2 3]
    have hleB : L 0 + K 0 3 + L 3 ≤ (L 0 + K 0 3) + (L 3 + K 3 3) := by linarith [hK_nn 3 3]
    calc (L 1 + K 1 3 + L 2 + K 2 3) * (L 0 + K 0 3 + L 3)
        ≤ (L 1 + K 1 3 + L 2 + K 2 3) * ((L 0 + K 0 3) + (L 3 + K 3 3)) :=
          mul_le_mul_of_nonneg_left hleB hnnA
      _ = ((L 1 + K 1 3) + (L 2 + K 2 3)) * ((L 0 + K 0 3) + (L 3 + K 3 3)) := by ring
      _ ≤ (C + R 3) ^ 2 := h
      _ = (C + R 3) * (C + R 3) := sq _
  have hp123 : (R 0 + R 1 + K 0 1 + R 2 + K 0 2) * (R 3 + K 0 3) ≤ (C + L 0) * (C + L 0) := by
    have h := hright 0 {0, 1, 2} {3} (by decide)
    have hs1 : (∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), (R j + K 0 j)) =
        (R 0 + K 0 0) + (R 1 + K 0 1) + (R 2 + K 0 2) := by simp [Finset.sum_insert, add_assoc]
    rw [hs1, Finset.sum_singleton] at h
    have hnnB : 0 ≤ R 3 + K 0 3 := add_nonneg (hR_nn 3) (hK_nn 0 3)
    have hleA : R 0 + R 1 + K 0 1 + R 2 + K 0 2 ≤
        (R 0 + K 0 0) + (R 1 + K 0 1) + (R 2 + K 0 2) := by linarith [hK_nn 0 0]
    exact (mul_le_mul_of_nonneg_right hleA hnnB).trans (h.trans_eq (sq _))
  have hp142 : (R 1 + R 2 + K 1 2) * (R 0 + K 1 0 + R 3 + K 1 3) ≤ (C + L 1) * (C + L 1) := by
    have h := hright 1 {1, 2} {0, 3} (by decide)
    simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] at h
    have hnnB : 0 ≤ R 0 + K 1 0 + R 3 + K 1 3 := by
      linarith [hR_nn 0, hK_nn 1 0, hR_nn 3, hK_nn 1 3]
    have hleA : R 1 + R 2 + K 1 2 ≤ (R 1 + K 1 1) + (R 2 + K 1 2) := by linarith [hK_nn 1 1]
    calc (R 1 + R 2 + K 1 2) * (R 0 + K 1 0 + R 3 + K 1 3)
        ≤ ((R 1 + K 1 1) + (R 2 + K 1 2)) * (R 0 + K 1 0 + R 3 + K 1 3) :=
          mul_le_mul_of_nonneg_right hleA hnnB
      _ = ((R 1 + K 1 1) + (R 2 + K 1 2)) * ((R 0 + K 1 0) + (R 3 + K 1 3)) := by ring
      _ ≤ (C + L 1) ^ 2 := h
      _ = (C + L 1) * (C + L 1) := sq _
  have hp146 : (R 0 + K 1 0 + R 1 + R 2 + K 1 2) * (R 3 + K 1 3) ≤ (C + L 1) * (C + L 1) := by
    have h := hright 1 {0, 1, 2} {3} (by decide)
    have hs1 : (∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), (R j + K 1 j)) =
        (R 0 + K 1 0) + (R 1 + K 1 1) + (R 2 + K 1 2) := by simp [Finset.sum_insert, add_assoc]
    rw [hs1, Finset.sum_singleton] at h
    have hnnB : 0 ≤ R 3 + K 1 3 := add_nonneg (hR_nn 3) (hK_nn 1 3)
    have hleA : R 0 + K 1 0 + R 1 + R 2 + K 1 2 ≤
        (R 0 + K 1 0) + (R 1 + K 1 1) + (R 2 + K 1 2) := by linarith [hK_nn 1 1]
    exact (mul_le_mul_of_nonneg_right hleA hnnB).trans (h.trans_eq (sq _))
  have hp188 : (R 0 + K 3 0 + R 1 + K 3 1 + R 2 + K 3 2) * R 3 ≤ (C + L 3) * (C + L 3) := by
    have h := hright 3 {0, 1, 2} {3} (by decide)
    have hs1 : (∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), (R j + K 3 j)) =
        (R 0 + K 3 0) + (R 1 + K 3 1) + (R 2 + K 3 2) := by simp [Finset.sum_insert, add_assoc]
    rw [hs1, Finset.sum_singleton] at h
    have hnnA : 0 ≤ R 0 + K 3 0 + R 1 + K 3 1 + R 2 + K 3 2 := by
      linarith [hR_nn 0, hK_nn 3 0, hR_nn 1, hK_nn 3 1, hR_nn 2, hK_nn 3 2]
    have hleB : R 3 ≤ R 3 + K 3 3 := by linarith [hK_nn 3 3]
    calc (R 0 + K 3 0 + R 1 + K 3 1 + R 2 + K 3 2) * R 3
        ≤ (R 0 + K 3 0 + R 1 + K 3 1 + R 2 + K 3 2) * (R 3 + K 3 3) :=
          mul_le_mul_of_nonneg_left hleB hnnA
      _ = ((R 0 + K 3 0) + (R 1 + K 3 1) + (R 2 + K 3 2)) * (R 3 + K 3 3) := by ring
      _ ≤ (C + L 3) ^ 2 := h
      _ = (C + L 3) * (C + L 3) := sq _
  exact noFourNearCanonicalMajorities C (L 0) (L 1) (L 2) (L 3)
    (R 0) (R 1) (R 2) (R 3)
    (K 0 1) (K 0 2) (K 0 3) (K 1 0) (K 1 2) (K 1 3)
    (K 2 0) (K 2 1) (K 2 3) (K 3 0) (K 3 1) (K 3 2) hC_pos
    (hL_nn 0) (hL_nn 1) (hL_nn 2) (hL_nn 3) (hR_nn 0) (hR_nn 1) (hR_nn 2) (hR_nn 3)
    (hK_nn 0 1) (hK_nn 0 2) (hK_nn 0 3) (hK_nn 1 0) (hK_nn 1 2) (hK_nn 1 3)
    (hK_nn 2 0) (hK_nn 2 1) (hK_nn 2 3) (hK_nn 3 0) (hK_nn 3 1) (hK_nn 3 2)
    hb0 hb1 hb2 hb3 hb4 hb5 hp17 hp60 hp78 hp123 hp142 hp146 hp188

private theorem four_cap_one_balance_exact4 {S : Finset α} (hS : IsDesignatedAntichain S)
    (hcard : S.card = 4) (hcaps : HasSideCaps S 1 1) :
    HasBalanceMargin S (1 / 3 + 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2)) := by
  classical
  have hDU : ∀ d ∈ lowerDist S, ∀ u ∈ upperDist S, d < u :=
    fun d hd u hu => lowerDist_lt_upperDist_of_cap1 hS hcard hcaps hd hu
  have hspecDU : Slot4Spec S (lowerDist S) (upperDist S) :=
    ⟨hS, Finset.Subset.rfl, Finset.Subset.rfl,
     fun _ _ hx hy hlt => lowerDist_downward hx hy hlt,
     fun _ _ hx hy hlt => upperDist_upward hx hy hlt, hDU⟩
  let C : ℝ := (Nat.card (LinExt (Slot4 S (lowerDist S) (upperDist S) hspecDU)) : ℝ)
  let Z : ℝ := (Nat.card (LinExt α) : ℝ)
  have hC_pos : 0 < C := by
    dsimp only [C]; exact_mod_cast card_linExt_pos (α := Slot4 S _ _ hspecDU)
  have hZ_pos : 0 < Z := by dsimp only [Z]; exact_mod_cast card_linExt_pos (α := α)
  have hZ_bound : Z ≤ ((Fintype.card α : ℝ) + 4) ^ 2 / 2 * C :=
    cap1_Z_rotation_bound hS hcard hcaps hspecDU
  have hprob_base : prob (IsBaseline S) = 24 * C / Z := by
    unfold prob; rw [cap1_baseline_card hS hcard hcaps hspecDU]; push_cast; rfl
  let θ : ℝ := 1 / 3 - 10 * C / (3 * Z)
  have hθ : 1 - prob (IsBaseline S) ≤ 3 * θ := by
    rw [hprob_base]; dsimp only [θ]
    have h1 : 10 * C / Z ≤ 24 * C / Z := div_le_div_of_nonneg_right (by linarith) hZ_pos.le
    have h3 : 3 * (1 / 3 - 10 * C / (3 * Z)) = 1 - 10 * C / Z := by ring
    linarith
  have hmargin_ge : 1 / 3 + 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2) ≤ (1 - θ) / 2 := by
    dsimp only [θ]
    have hn4_pos : (0 : ℝ) < ((Fintype.card α : ℝ) + 4) ^ 2 := by positivity
    have hCZ : 2 / ((Fintype.card α : ℝ) + 4) ^ 2 ≤ C / Z := by
      rw [div_le_div_iff₀ hn4_pos hZ_pos]; linarith
    have hsimp : (1 - (1 / 3 - 10 * C / (3 * Z))) / 2 = 1 / 3 + (5 / 3) * (C / Z) := by ring
    have hsimp2 : 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2) =
        (5 / 3) * (2 / ((Fintype.card α : ℝ) + 4) ^ 2) := by
      have hne := hn4_pos.ne'; field_simp [hne]; ring
    rw [hsimp, hsimp2]; linarith
  rcases exists_canonical_order_or_margin (unbiasedOn_baseline hS) hθ with hbal | ⟨σ, hσ⟩
  · obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := hbal
    exact ⟨x, hx, y, hy, hne, hmargin_ge.trans h1, hmargin_ge.trans h2⟩
  exfalso
  let f : Fin 4 ≃ S := (finCongr hcard.symm).trans σ
  let W (i j : Fin 4) : ℝ :=
    (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (cap1ER f {j})
      (cap1Spec hS hcard hcaps f {i} {j}))) : ℝ)
  let WL (i : Fin 4) : ℝ :=
    (Nat.card (LinExt (Slot4 S (cap1EL f {i}) (upperDist S)
      ⟨hS, Finset.sdiff_subset, Finset.Subset.rfl, (cap1Spec hS hcard hcaps f {i} ∅).hEL_down,
       fun _ _ hx hy hlt => upperDist_upward hx hy hlt, hDU⟩)) : ℝ)
  let WR (j : Fin 4) : ℝ :=
    (Nat.card (LinExt (Slot4 S (lowerDist S) (cap1ER f {j})
      ⟨hS, Finset.Subset.rfl, Finset.sdiff_subset,
       fun _ _ hx hy hlt => lowerDist_downward hx hy hlt,
       (cap1Spec hS hcard hcaps f ∅ {j}).hER_up, hDU⟩)) : ℝ)
  let L_ex (i : Fin 4) : ℝ := WL i - C
  let R_ex (j : Fin 4) : ℝ := WR j - C
  let K_ex (i j : Fin 4) : ℝ := W i j - WL i - WR j + C
  have hL_nn : ∀ i : Fin 4, 0 ≤ L_ex i := fun i => by
    have := (cap1_excess_nonneg hS hcard hcaps hspecDU f i 0).1; dsimp only [L_ex]; linarith
  have hR_nn : ∀ j : Fin 4, 0 ≤ R_ex j := fun j => by
    have := (cap1_excess_nonneg hS hcard hcaps hspecDU f 0 j).2.1; dsimp only [R_ex]; linarith
  have hK_nn : ∀ i j : Fin 4, 0 ≤ K_ex i j := fun i j => by
    have := (cap1_excess_nonneg hS hcard hcaps hspecDU f i j).2.2; dsimp only [K_ex]; linarith
  have hW_decomp : ∀ i j : Fin 4, W i j = C + L_ex i + R_ex j + K_ex i j := fun i j => by
    dsimp only [L_ex, R_ex, K_ex]; ring
  have hbias_eval : ∀ a b : Fin 4, a < b →
      (∑ i : Fin 4, ∑ j : Fin 4, (endpointCoeffVal a b i j : ℝ) *
        (C + L_ex i + R_ex j + K_ex i j)) < 10 * C := fun a b hab => by
    have h := cap1_bias_row hS hcard hcaps f C hZ_pos hab
      (hσ (finCongr hcard.symm a) (finCongr hcard.symm b) hab)
    simpa only [← hW_decomp] using h
  have hleft_cut : ∀ (j : Fin 4) (I₁ I₂ : Finset (Fin 4)), Disjoint I₁ I₂ →
      (∑ i ∈ I₁, (L_ex i + K_ex i j)) * (∑ i ∈ I₂, (L_ex i + K_ex i j)) ≤ (C + R_ex j) ^ 2 := by
    intro j I₁ I₂ hd
    have h := cap1_left_grouped_cut hS hcard hcaps hspecDU f j I₁ I₂ hd
    have h1 : ∀ i, L_ex i + K_ex i j = W i j - WR j := fun i => by dsimp only [L_ex, K_ex]; ring
    have h2 : C + R_ex j = WR j := by dsimp only [R_ex]; ring
    simpa only [h1, h2] using h
  have hright_cut : ∀ (i : Fin 4) (J₁ J₂ : Finset (Fin 4)), Disjoint J₁ J₂ →
      (∑ j ∈ J₁, (R_ex j + K_ex i j)) * (∑ j ∈ J₂, (R_ex j + K_ex i j)) ≤ (C + L_ex i) ^ 2 := by
    intro i J₁ J₂ hd
    have h := cap1_right_grouped_cut hS hcard hcaps hspecDU f i J₁ J₂ hd
    have h1 : ∀ j, R_ex j + K_ex i j = W i j - WL i := fun j => by dsimp only [R_ex, K_ex]; ring
    have h2 : C + L_ex i = WL i := by dsimp only [L_ex]; ring
    simpa only [h1, h2] using h
  exact cap1_apply_noFour C L_ex R_ex K_ex hC_pos hL_nn hR_nn hK_nn hbias_eval hleft_cut hright_cut

/-- **Unconditional Four-Label Cap-1 Balance Theorem** (`balance-four-full-neutral.md`):
in ANY finite poset `α` (arbitrary neutral relations), every designated antichain `T` with
`4 ≤ T.card` and `HasSideCaps T 1 1` contains a pair whose orientation probabilities are both at least
`1 / 3 + 10 / (3 * (|α| + 4)^2)`. -/
theorem four_cap_one_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcard : 4 ≤ T.card) (hcaps : HasSideCaps T 1 1) :
    HasBalanceMargin T (1 / 3 + 10 / (3 * ((Fintype.card α : ℝ) + 4) ^ 2)) := by
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hcard
  exact (four_cap_one_balance_exact4 (hT.subset hST) hScard (hcaps.subset hT hST)).mono hST

/-- Strict `1/3` balance corollary of `four_cap_one_balance`. -/
theorem four_cap_one_strict_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcard : 4 ≤ T.card) (hcaps : HasSideCaps T 1 1) :
    HasStrictBalance T :=
  hasStrictBalance_of_margin (lt_add_of_pos_right _ (by positivity))
    (four_cap_one_balance hT hcard hcaps)

end FourCapOneMain

end DesignatedAntichainBalance
