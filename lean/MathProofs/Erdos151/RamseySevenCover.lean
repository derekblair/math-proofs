import MathProofs.Erdos151.RamseySevenMatch
import MathProofs.Erdos151.RamseyCover131T3V02
import MathProofs.Erdos151.RamseyCover131T3V05
import MathProofs.Erdos151.RamseyCover131T3V01Distinct
import MathProofs.Erdos151.RamseyCover131T3V02Distinct
import MathProofs.Erdos151.RamseyCover131T3V03Distinct
import MathProofs.Erdos151.RamseyCover131T3V04Distinct
import MathProofs.Erdos151.RamseyCover131T3V05Distinct
import MathProofs.Erdos151.RamseyCover131T3V02EqualQuad
import MathProofs.Erdos151.RamseyCover131T3V03EqualQuad
import MathProofs.Erdos151.RamseyCover131T3V04EqualQuad

/-! Subtract the first 108 ordered groups from the coverage obligation. -/
namespace Erdos151

/-- The five sorted vectors for which we check both orders of 7 and 11. -/
def Cnt.DistinctSizes37 (v : List ℕ) : Prop :=
  v = [4,4,3,3,3,2] ∨ v = [4,4,4,3,2,2] ∨ v = [4,4,4,3,3,1] ∨
  v = [4,4,4,4,2,1] ∨ v = [4,4,4,4,3,0]

/-- Masks 7 and 11 share the first two marks. Mask 15 is the first four marks. -/
def Cnt.Checked37 (v ts : List ℕ) : Prop :=
  ((v = [4,4,4,3,2,2] ∨ v = [4,4,4,3,3,1] ∨ v = [4,4,4,4,2,1] ∨ v = [4,4,4,4,3,0]) ∧
    (ts = [7,7] ∨ ts = [15])) ∨
  (Cnt.DistinctSizes37 v ∧ (ts = [7,11] ∨ ts = [11,7]))

theorem Cnt.Checked37.group {v ts : List ℕ} (h : Cnt.Checked37 v ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) v ts := by
  rcases h with ⟨hv, ht⟩ | ⟨hv, ht⟩
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl
    · fin_cases i
      · exact cover3_02_0_7_7
      · exact cover3_02_1_7_7
      · exact cover3_02_2_7_7
      · exact cover3_02_3_7_7
      · exact cover3_02_4_7_7
      · exact cover3_02_5_7_7
    · fin_cases i
      · exact cover3_02_equalquad_0_15
      · exact cover3_02_equalquad_1_15
      · exact cover3_02_equalquad_2_15
      · exact cover3_02_equalquad_3_15
      · exact cover3_02_equalquad_4_15
      · exact cover3_02_equalquad_5_15
    · fin_cases i
      · exact cover3_03_equalquad_0_7_7
      · exact cover3_03_equalquad_1_7_7
      · exact cover3_03_equalquad_2_7_7
      · exact cover3_03_equalquad_3_7_7
      · exact cover3_03_equalquad_4_7_7
      · exact cover3_03_equalquad_5_7_7
    · fin_cases i
      · exact cover3_03_equalquad_0_15
      · exact cover3_03_equalquad_1_15
      · exact cover3_03_equalquad_2_15
      · exact cover3_03_equalquad_3_15
      · exact cover3_03_equalquad_4_15
      · exact cover3_03_equalquad_5_15
    · fin_cases i
      · exact cover3_04_equalquad_0_7_7
      · exact cover3_04_equalquad_1_7_7
      · exact cover3_04_equalquad_2_7_7
      · exact cover3_04_equalquad_3_7_7
      · exact cover3_04_equalquad_4_7_7
      · exact cover3_04_equalquad_5_7_7
    · fin_cases i
      · exact cover3_04_equalquad_0_15
      · exact cover3_04_equalquad_1_15
      · exact cover3_04_equalquad_2_15
      · exact cover3_04_equalquad_3_15
      · exact cover3_04_equalquad_4_15
      · exact cover3_04_equalquad_5_15
    · fin_cases i
      · exact cover3_05_0_7_7
      · exact cover3_05_1_7_7
      · exact cover3_05_2_7_7
      · exact cover3_05_3_7_7
      · exact cover3_05_4_7_7
      · exact cover3_05_5_7_7
    · fin_cases i
      · exact cover3_05_0_15
      · exact cover3_05_1_15
      · exact cover3_05_2_15
      · exact cover3_05_3_15
      · exact cover3_05_4_15
      · exact cover3_05_5_15
  · rcases hv with rfl | rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl
    · fin_cases i
      · exact cover3_01_distinct_0_7_11
      · exact cover3_01_distinct_1_7_11
      · exact cover3_01_distinct_2_7_11
      · exact cover3_01_distinct_3_7_11
      · exact cover3_01_distinct_4_7_11
      · exact cover3_01_distinct_5_7_11
    · fin_cases i
      · exact cover3_01_distinct_0_11_7
      · exact cover3_01_distinct_1_11_7
      · exact cover3_01_distinct_2_11_7
      · exact cover3_01_distinct_3_11_7
      · exact cover3_01_distinct_4_11_7
      · exact cover3_01_distinct_5_11_7
    · fin_cases i
      · exact cover3_02_distinct_0_7_11
      · exact cover3_02_distinct_1_7_11
      · exact cover3_02_distinct_2_7_11
      · exact cover3_02_distinct_3_7_11
      · exact cover3_02_distinct_4_7_11
      · exact cover3_02_distinct_5_7_11
    · fin_cases i
      · exact cover3_02_distinct_0_11_7
      · exact cover3_02_distinct_1_11_7
      · exact cover3_02_distinct_2_11_7
      · exact cover3_02_distinct_3_11_7
      · exact cover3_02_distinct_4_11_7
      · exact cover3_02_distinct_5_11_7
    · fin_cases i
      · exact cover3_03_distinct_0_7_11
      · exact cover3_03_distinct_1_7_11
      · exact cover3_03_distinct_2_7_11
      · exact cover3_03_distinct_3_7_11
      · exact cover3_03_distinct_4_7_11
      · exact cover3_03_distinct_5_7_11
    · fin_cases i
      · exact cover3_03_distinct_0_11_7
      · exact cover3_03_distinct_1_11_7
      · exact cover3_03_distinct_2_11_7
      · exact cover3_03_distinct_3_11_7
      · exact cover3_03_distinct_4_11_7
      · exact cover3_03_distinct_5_11_7
    · fin_cases i
      · exact cover3_04_distinct_0_7_11
      · exact cover3_04_distinct_1_7_11
      · exact cover3_04_distinct_2_7_11
      · exact cover3_04_distinct_3_7_11
      · exact cover3_04_distinct_4_7_11
      · exact cover3_04_distinct_5_7_11
    · fin_cases i
      · exact cover3_04_distinct_0_11_7
      · exact cover3_04_distinct_1_11_7
      · exact cover3_04_distinct_2_11_7
      · exact cover3_04_distinct_3_11_7
      · exact cover3_04_distinct_4_11_7
      · exact cover3_04_distinct_5_11_7
    · fin_cases i
      · exact cover3_05_distinct_0_7_11
      · exact cover3_05_distinct_1_7_11
      · exact cover3_05_distinct_2_7_11
      · exact cover3_05_distinct_3_7_11
      · exact cover3_05_distinct_4_7_11
      · exact cover3_05_distinct_5_7_11
    · fin_cases i
      · exact cover3_05_distinct_0_11_7
      · exact cover3_05_distinct_1_11_7
      · exact cover3_05_distinct_2_11_7
      · exact cover3_05_distinct_3_11_7
      · exact cover3_05_distinct_4_11_7
      · exact cover3_05_distinct_5_11_7

/-- The groups still required by this route. -/
def Cnt.Remaining37 : Prop :=
  ∀ v ∈ Vec.sorted 19, ∀ i ts, Cnt.ExcessTwo ts → ¬ Cnt.Checked37 v ts →
    Cnt.Group 262 7 (Cnt.seven i) v ts

theorem Cnt.Remaining37.covered (h : Cnt.Remaining37) : Cnt.Covered37 := by
  intro v hv i ts he
  by_cases hc : Cnt.Checked37 v ts
  · exact hc.group i
  · exact h v hv i ts he hc

end Erdos151
