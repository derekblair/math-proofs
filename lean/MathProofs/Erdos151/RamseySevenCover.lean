import MathProofs.Erdos151.RamseySevenMatch
import MathProofs.Erdos151.RamseyCover131T3V00Repeat11
import MathProofs.Erdos151.RamseyCover131T3V00Repeat13
import MathProofs.Erdos151.RamseyCover131T3V00Repeat19
import MathProofs.Erdos151.RamseyCover131T3V00Repeat21
import MathProofs.Erdos151.RamseyCover131T3V00Repeat22
import MathProofs.Erdos151.RamseyCover131T3V00Repeat25
import MathProofs.Erdos151.RamseyCover131T3V00Repeat26
import MathProofs.Erdos151.RamseyCover131T3V00Repeat28
import MathProofs.Erdos151.RamseyCover131T3V00Repeat35
import MathProofs.Erdos151.RamseyCover131T3V00Repeat37
import MathProofs.Erdos151.RamseyCover131T3V00Repeat38
import MathProofs.Erdos151.RamseyCover131T3V00Repeat41
import MathProofs.Erdos151.RamseyCover131T3V00Repeat42
import MathProofs.Erdos151.RamseyCover131T3V00Repeat44
import MathProofs.Erdos151.RamseyCover131T3V00Repeat49
import MathProofs.Erdos151.RamseyCover131T3V00Repeat50
import MathProofs.Erdos151.RamseyCover131T3V00Repeat52
import MathProofs.Erdos151.RamseyCover131T3V00Repeat56
import MathProofs.Erdos151.RamseyCover131T3V00Repeated
import MathProofs.Erdos151.RamseyCover131T3V00Shifted
import MathProofs.Erdos151.RamseyCover131T3V01Disjoint
import MathProofs.Erdos151.RamseyCover131T3V01Distinct
import MathProofs.Erdos151.RamseyCover131T3V01Last
import MathProofs.Erdos151.RamseyCover131T3V01Middle
import MathProofs.Erdos151.RamseyCover131T3V01Outer
import MathProofs.Erdos151.RamseyCover131T3V01Overlap
import MathProofs.Erdos151.RamseyCover131T3V01Quad
import MathProofs.Erdos151.RamseyCover131T3V01Repeated
import MathProofs.Erdos151.RamseyCover131T3V02
import MathProofs.Erdos151.RamseyCover131T3V02Disjoint
import MathProofs.Erdos151.RamseyCover131T3V02Distinct
import MathProofs.Erdos151.RamseyCover131T3V02EqualQuad
import MathProofs.Erdos151.RamseyCover131T3V02Last
import MathProofs.Erdos151.RamseyCover131T3V02Other
import MathProofs.Erdos151.RamseyCover131T3V02Overlap
import MathProofs.Erdos151.RamseyCover131T3V03Disjoint
import MathProofs.Erdos151.RamseyCover131T3V03Distinct
import MathProofs.Erdos151.RamseyCover131T3V03EqualQuad
import MathProofs.Erdos151.RamseyCover131T3V03Last
import MathProofs.Erdos151.RamseyCover131T3V03Other
import MathProofs.Erdos151.RamseyCover131T3V03Outer
import MathProofs.Erdos151.RamseyCover131T3V03Overlap
import MathProofs.Erdos151.RamseyCover131T3V04Disjoint
import MathProofs.Erdos151.RamseyCover131T3V04Distinct
import MathProofs.Erdos151.RamseyCover131T3V04EqualQuad
import MathProofs.Erdos151.RamseyCover131T3V04Last
import MathProofs.Erdos151.RamseyCover131T3V04Other
import MathProofs.Erdos151.RamseyCover131T3V04Outer
import MathProofs.Erdos151.RamseyCover131T3V04Overlap
import MathProofs.Erdos151.RamseyCover131T3V05
import MathProofs.Erdos151.RamseyCover131T3V05Disjoint
import MathProofs.Erdos151.RamseyCover131T3V05Distinct
import MathProofs.Erdos151.RamseyCover131T3V05Last
import MathProofs.Erdos151.RamseyCover131T3V05Other
import MathProofs.Erdos151.RamseyCover131T3V05Outer
import MathProofs.Erdos151.RamseyCover131T3V05Overlap

/-! Subtract 540 ordered groups from the coverage obligation. -/
namespace Erdos151

/-- The five sorted vectors for which we check both orders of six pairs of distinct triples. -/
def Cnt.DistinctSizes37 (v : List ℕ) : Prop :=
  v = [4,4,3,3,3,2] ∨ v = [4,4,4,3,2,2] ∨ v = [4,4,4,3,3,1] ∨
  v = [4,4,4,4,2,1] ∨ v = [4,4,4,4,3,0]

def Cnt.Repeated37 (ts : List ℕ) : Prop :=
  ts = [7,7] ∨ ts = [11,11] ∨ ts = [13,13] ∨ ts = [14,14] ∨
  ts = [19,19] ∨ ts = [21,21] ∨ ts = [22,22] ∨ ts = [25,25] ∨
  ts = [26,26] ∨ ts = [28,28] ∨ ts = [35,35] ∨ ts = [37,37] ∨
  ts = [38,38] ∨ ts = [41,41] ∨ ts = [42,42] ∨ ts = [44,44] ∨
  ts = [49,49] ∨ ts = [50,50] ∨ ts = [52,52] ∨ ts = [56,56]

def Cnt.Distinct37 (ts : List ℕ) : Prop :=
  ts = [7,11] ∨ ts = [11,7] ∨ ts = [7,25] ∨ ts = [25,7] ∨
  ts = [7,28] ∨ ts = [28,7] ∨ ts = [7,35] ∨ ts = [35,7] ∨
  ts = [7,41] ∨ ts = [41,7] ∨ ts = [7,56] ∨ ts = [56,7]

/-- After sorting, the exceptional vector allows every placement of a repeated triple. -/
def Cnt.Checked37 (v ts : List ℕ) : Prop :=
  (v = [4,3,3,3,3,3] ∧ Cnt.Repeated37 ts) ∨
  (Cnt.DistinctSizes37 v ∧ (ts = [7,7] ∨ ts = [15] ∨ Cnt.Distinct37 ts))

theorem Cnt.Repeated37.group {ts : List ℕ} (ht : Cnt.Repeated37 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_00_repeated_0_7_7
    · exact cover3_00_repeated_1_7_7
    · exact cover3_00_repeated_2_7_7
    · exact cover3_00_repeated_3_7_7
    · exact cover3_00_repeated_4_7_7
    · exact cover3_00_repeated_5_7_7
  · fin_cases i
    · exact cover3_00_repeat11_0_11_11
    · exact cover3_00_repeat11_1_11_11
    · exact cover3_00_repeat11_2_11_11
    · exact cover3_00_repeat11_3_11_11
    · exact cover3_00_repeat11_4_11_11
    · exact cover3_00_repeat11_5_11_11
  · fin_cases i
    · exact cover3_00_repeat13_0_13_13
    · exact cover3_00_repeat13_1_13_13
    · exact cover3_00_repeat13_2_13_13
    · exact cover3_00_repeat13_3_13_13
    · exact cover3_00_repeat13_4_13_13
    · exact cover3_00_repeat13_5_13_13
  · fin_cases i
    · exact cover3_00_shifted_0_14_14
    · exact cover3_00_shifted_1_14_14
    · exact cover3_00_shifted_2_14_14
    · exact cover3_00_shifted_3_14_14
    · exact cover3_00_shifted_4_14_14
    · exact cover3_00_shifted_5_14_14
  · fin_cases i
    · exact cover3_00_repeat19_0_19_19
    · exact cover3_00_repeat19_1_19_19
    · exact cover3_00_repeat19_2_19_19
    · exact cover3_00_repeat19_3_19_19
    · exact cover3_00_repeat19_4_19_19
    · exact cover3_00_repeat19_5_19_19
  · fin_cases i
    · exact cover3_00_repeat21_0_21_21
    · exact cover3_00_repeat21_1_21_21
    · exact cover3_00_repeat21_2_21_21
    · exact cover3_00_repeat21_3_21_21
    · exact cover3_00_repeat21_4_21_21
    · exact cover3_00_repeat21_5_21_21
  · fin_cases i
    · exact cover3_00_repeat22_0_22_22
    · exact cover3_00_repeat22_1_22_22
    · exact cover3_00_repeat22_2_22_22
    · exact cover3_00_repeat22_3_22_22
    · exact cover3_00_repeat22_4_22_22
    · exact cover3_00_repeat22_5_22_22
  · fin_cases i
    · exact cover3_00_repeat25_0_25_25
    · exact cover3_00_repeat25_1_25_25
    · exact cover3_00_repeat25_2_25_25
    · exact cover3_00_repeat25_3_25_25
    · exact cover3_00_repeat25_4_25_25
    · exact cover3_00_repeat25_5_25_25
  · fin_cases i
    · exact cover3_00_repeat26_0_26_26
    · exact cover3_00_repeat26_1_26_26
    · exact cover3_00_repeat26_2_26_26
    · exact cover3_00_repeat26_3_26_26
    · exact cover3_00_repeat26_4_26_26
    · exact cover3_00_repeat26_5_26_26
  · fin_cases i
    · exact cover3_00_repeat28_0_28_28
    · exact cover3_00_repeat28_1_28_28
    · exact cover3_00_repeat28_2_28_28
    · exact cover3_00_repeat28_3_28_28
    · exact cover3_00_repeat28_4_28_28
    · exact cover3_00_repeat28_5_28_28
  · fin_cases i
    · exact cover3_00_repeat35_0_35_35
    · exact cover3_00_repeat35_1_35_35
    · exact cover3_00_repeat35_2_35_35
    · exact cover3_00_repeat35_3_35_35
    · exact cover3_00_repeat35_4_35_35
    · exact cover3_00_repeat35_5_35_35
  · fin_cases i
    · exact cover3_00_repeat37_0_37_37
    · exact cover3_00_repeat37_1_37_37
    · exact cover3_00_repeat37_2_37_37
    · exact cover3_00_repeat37_3_37_37
    · exact cover3_00_repeat37_4_37_37
    · exact cover3_00_repeat37_5_37_37
  · fin_cases i
    · exact cover3_00_repeat38_0_38_38
    · exact cover3_00_repeat38_1_38_38
    · exact cover3_00_repeat38_2_38_38
    · exact cover3_00_repeat38_3_38_38
    · exact cover3_00_repeat38_4_38_38
    · exact cover3_00_repeat38_5_38_38
  · fin_cases i
    · exact cover3_00_repeat41_0_41_41
    · exact cover3_00_repeat41_1_41_41
    · exact cover3_00_repeat41_2_41_41
    · exact cover3_00_repeat41_3_41_41
    · exact cover3_00_repeat41_4_41_41
    · exact cover3_00_repeat41_5_41_41
  · fin_cases i
    · exact cover3_00_repeat42_0_42_42
    · exact cover3_00_repeat42_1_42_42
    · exact cover3_00_repeat42_2_42_42
    · exact cover3_00_repeat42_3_42_42
    · exact cover3_00_repeat42_4_42_42
    · exact cover3_00_repeat42_5_42_42
  · fin_cases i
    · exact cover3_00_repeat44_0_44_44
    · exact cover3_00_repeat44_1_44_44
    · exact cover3_00_repeat44_2_44_44
    · exact cover3_00_repeat44_3_44_44
    · exact cover3_00_repeat44_4_44_44
    · exact cover3_00_repeat44_5_44_44
  · fin_cases i
    · exact cover3_00_repeat49_0_49_49
    · exact cover3_00_repeat49_1_49_49
    · exact cover3_00_repeat49_2_49_49
    · exact cover3_00_repeat49_3_49_49
    · exact cover3_00_repeat49_4_49_49
    · exact cover3_00_repeat49_5_49_49
  · fin_cases i
    · exact cover3_00_repeat50_0_50_50
    · exact cover3_00_repeat50_1_50_50
    · exact cover3_00_repeat50_2_50_50
    · exact cover3_00_repeat50_3_50_50
    · exact cover3_00_repeat50_4_50_50
    · exact cover3_00_repeat50_5_50_50
  · fin_cases i
    · exact cover3_00_repeat52_0_52_52
    · exact cover3_00_repeat52_1_52_52
    · exact cover3_00_repeat52_2_52_52
    · exact cover3_00_repeat52_3_52_52
    · exact cover3_00_repeat52_4_52_52
    · exact cover3_00_repeat52_5_52_52
  · fin_cases i
    · exact cover3_00_repeat56_0_56_56
    · exact cover3_00_repeat56_1_56_56
    · exact cover3_00_repeat56_2_56_56
    · exact cover3_00_repeat56_3_56_56
    · exact cover3_00_repeat56_4_56_56
    · exact cover3_00_repeat56_5_56_56

theorem group37_443332 {ts : List ℕ} (ht : ts = [7,7] ∨ ts = [15] ∨ Cnt.Distinct37 ts)
    (i : Fin 6) : Cnt.Group 262 7 (Cnt.seven i) [4,4,3,3,3,2] ts := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_01_repeated_0_7_7
    · exact cover3_01_repeated_1_7_7
    · exact cover3_01_repeated_2_7_7
    · exact cover3_01_repeated_3_7_7
    · exact cover3_01_repeated_4_7_7
    · exact cover3_01_repeated_5_7_7
  · fin_cases i
    · exact cover3_01_quad_0_15
    · exact cover3_01_quad_1_15
    · exact cover3_01_quad_2_15
    · exact cover3_01_quad_3_15
    · exact cover3_01_quad_4_15
    · exact cover3_01_quad_5_15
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
    · exact cover3_01_overlap_0_7_25
    · exact cover3_01_overlap_1_7_25
    · exact cover3_01_overlap_2_7_25
    · exact cover3_01_overlap_3_7_25
    · exact cover3_01_overlap_4_7_25
    · exact cover3_01_overlap_5_7_25
  · fin_cases i
    · exact cover3_01_overlap_0_25_7
    · exact cover3_01_overlap_1_25_7
    · exact cover3_01_overlap_2_25_7
    · exact cover3_01_overlap_3_25_7
    · exact cover3_01_overlap_4_25_7
    · exact cover3_01_overlap_5_25_7
  · fin_cases i
    · exact cover3_01_middle_0_7_28
    · exact cover3_01_middle_1_7_28
    · exact cover3_01_middle_2_7_28
    · exact cover3_01_middle_3_7_28
    · exact cover3_01_middle_4_7_28
    · exact cover3_01_middle_5_7_28
  · fin_cases i
    · exact cover3_01_middle_0_28_7
    · exact cover3_01_middle_1_28_7
    · exact cover3_01_middle_2_28_7
    · exact cover3_01_middle_3_28_7
    · exact cover3_01_middle_4_28_7
    · exact cover3_01_middle_5_28_7
  · fin_cases i
    · exact cover3_01_last_0_7_35
    · exact cover3_01_last_1_7_35
    · exact cover3_01_last_2_7_35
    · exact cover3_01_last_3_7_35
    · exact cover3_01_last_4_7_35
    · exact cover3_01_last_5_7_35
  · fin_cases i
    · exact cover3_01_last_0_35_7
    · exact cover3_01_last_1_35_7
    · exact cover3_01_last_2_35_7
    · exact cover3_01_last_3_35_7
    · exact cover3_01_last_4_35_7
    · exact cover3_01_last_5_35_7
  · fin_cases i
    · exact cover3_01_outer_0_7_41
    · exact cover3_01_outer_1_7_41
    · exact cover3_01_outer_2_7_41
    · exact cover3_01_outer_3_7_41
    · exact cover3_01_outer_4_7_41
    · exact cover3_01_outer_5_7_41
  · fin_cases i
    · exact cover3_01_outer_0_41_7
    · exact cover3_01_outer_1_41_7
    · exact cover3_01_outer_2_41_7
    · exact cover3_01_outer_3_41_7
    · exact cover3_01_outer_4_41_7
    · exact cover3_01_outer_5_41_7
  · fin_cases i
    · exact cover3_01_disjoint_0_7_56
    · exact cover3_01_disjoint_1_7_56
    · exact cover3_01_disjoint_2_7_56
    · exact cover3_01_disjoint_3_7_56
    · exact cover3_01_disjoint_4_7_56
    · exact cover3_01_disjoint_5_7_56
  · fin_cases i
    · exact cover3_01_disjoint_0_56_7
    · exact cover3_01_disjoint_1_56_7
    · exact cover3_01_disjoint_2_56_7
    · exact cover3_01_disjoint_3_56_7
    · exact cover3_01_disjoint_4_56_7
    · exact cover3_01_disjoint_5_56_7

theorem group37_444322 {ts : List ℕ} (ht : ts = [7,7] ∨ ts = [15] ∨ Cnt.Distinct37 ts)
    (i : Fin 6) : Cnt.Group 262 7 (Cnt.seven i) [4,4,4,3,2,2] ts := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact cover3_02_overlap_0_7_25
    · exact cover3_02_overlap_1_7_25
    · exact cover3_02_overlap_2_7_25
    · exact cover3_02_overlap_3_7_25
    · exact cover3_02_overlap_4_7_25
    · exact cover3_02_overlap_5_7_25
  · fin_cases i
    · exact cover3_02_overlap_0_25_7
    · exact cover3_02_overlap_1_25_7
    · exact cover3_02_overlap_2_25_7
    · exact cover3_02_overlap_3_25_7
    · exact cover3_02_overlap_4_25_7
    · exact cover3_02_overlap_5_25_7
  · fin_cases i
    · exact cover3_02_other_0_7_28
    · exact cover3_02_other_1_7_28
    · exact cover3_02_other_2_7_28
    · exact cover3_02_other_3_7_28
    · exact cover3_02_other_4_7_28
    · exact cover3_02_other_5_7_28
  · fin_cases i
    · exact cover3_02_other_0_28_7
    · exact cover3_02_other_1_28_7
    · exact cover3_02_other_2_28_7
    · exact cover3_02_other_3_28_7
    · exact cover3_02_other_4_28_7
    · exact cover3_02_other_5_28_7
  · fin_cases i
    · exact cover3_02_last_0_7_35
    · exact cover3_02_last_1_7_35
    · exact cover3_02_last_2_7_35
    · exact cover3_02_last_3_7_35
    · exact cover3_02_last_4_7_35
    · exact cover3_02_last_5_7_35
  · fin_cases i
    · exact cover3_02_last_0_35_7
    · exact cover3_02_last_1_35_7
    · exact cover3_02_last_2_35_7
    · exact cover3_02_last_3_35_7
    · exact cover3_02_last_4_35_7
    · exact cover3_02_last_5_35_7
  · fin_cases i
    · exact cover3_02_other_0_7_41
    · exact cover3_02_other_1_7_41
    · exact cover3_02_other_2_7_41
    · exact cover3_02_other_3_7_41
    · exact cover3_02_other_4_7_41
    · exact cover3_02_other_5_7_41
  · fin_cases i
    · exact cover3_02_other_0_41_7
    · exact cover3_02_other_1_41_7
    · exact cover3_02_other_2_41_7
    · exact cover3_02_other_3_41_7
    · exact cover3_02_other_4_41_7
    · exact cover3_02_other_5_41_7
  · fin_cases i
    · exact cover3_02_disjoint_0_7_56
    · exact cover3_02_disjoint_1_7_56
    · exact cover3_02_disjoint_2_7_56
    · exact cover3_02_disjoint_3_7_56
    · exact cover3_02_disjoint_4_7_56
    · exact cover3_02_disjoint_5_7_56
  · fin_cases i
    · exact cover3_02_disjoint_0_56_7
    · exact cover3_02_disjoint_1_56_7
    · exact cover3_02_disjoint_2_56_7
    · exact cover3_02_disjoint_3_56_7
    · exact cover3_02_disjoint_4_56_7
    · exact cover3_02_disjoint_5_56_7

theorem group37_444331 {ts : List ℕ} (ht : ts = [7,7] ∨ ts = [15] ∨ Cnt.Distinct37 ts)
    (i : Fin 6) : Cnt.Group 262 7 (Cnt.seven i) [4,4,4,3,3,1] ts := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact cover3_03_overlap_0_7_25
    · exact cover3_03_overlap_1_7_25
    · exact cover3_03_overlap_2_7_25
    · exact cover3_03_overlap_3_7_25
    · exact cover3_03_overlap_4_7_25
    · exact cover3_03_overlap_5_7_25
  · fin_cases i
    · exact cover3_03_overlap_0_25_7
    · exact cover3_03_overlap_1_25_7
    · exact cover3_03_overlap_2_25_7
    · exact cover3_03_overlap_3_25_7
    · exact cover3_03_overlap_4_25_7
    · exact cover3_03_overlap_5_25_7
  · fin_cases i
    · exact cover3_03_other_0_7_28
    · exact cover3_03_other_1_7_28
    · exact cover3_03_other_2_7_28
    · exact cover3_03_other_3_7_28
    · exact cover3_03_other_4_7_28
    · exact cover3_03_other_5_7_28
  · fin_cases i
    · exact cover3_03_other_0_28_7
    · exact cover3_03_other_1_28_7
    · exact cover3_03_other_2_28_7
    · exact cover3_03_other_3_28_7
    · exact cover3_03_other_4_28_7
    · exact cover3_03_other_5_28_7
  · fin_cases i
    · exact cover3_03_last_0_7_35
    · exact cover3_03_last_1_7_35
    · exact cover3_03_last_2_7_35
    · exact cover3_03_last_3_7_35
    · exact cover3_03_last_4_7_35
    · exact cover3_03_last_5_7_35
  · fin_cases i
    · exact cover3_03_last_0_35_7
    · exact cover3_03_last_1_35_7
    · exact cover3_03_last_2_35_7
    · exact cover3_03_last_3_35_7
    · exact cover3_03_last_4_35_7
    · exact cover3_03_last_5_35_7
  · fin_cases i
    · exact cover3_03_outer_0_7_41
    · exact cover3_03_outer_1_7_41
    · exact cover3_03_outer_2_7_41
    · exact cover3_03_outer_3_7_41
    · exact cover3_03_outer_4_7_41
    · exact cover3_03_outer_5_7_41
  · fin_cases i
    · exact cover3_03_outer_0_41_7
    · exact cover3_03_outer_1_41_7
    · exact cover3_03_outer_2_41_7
    · exact cover3_03_outer_3_41_7
    · exact cover3_03_outer_4_41_7
    · exact cover3_03_outer_5_41_7
  · fin_cases i
    · exact cover3_03_disjoint_0_7_56
    · exact cover3_03_disjoint_1_7_56
    · exact cover3_03_disjoint_2_7_56
    · exact cover3_03_disjoint_3_7_56
    · exact cover3_03_disjoint_4_7_56
    · exact cover3_03_disjoint_5_7_56
  · fin_cases i
    · exact cover3_03_disjoint_0_56_7
    · exact cover3_03_disjoint_1_56_7
    · exact cover3_03_disjoint_2_56_7
    · exact cover3_03_disjoint_3_56_7
    · exact cover3_03_disjoint_4_56_7
    · exact cover3_03_disjoint_5_56_7

theorem group37_444421 {ts : List ℕ} (ht : ts = [7,7] ∨ ts = [15] ∨ Cnt.Distinct37 ts)
    (i : Fin 6) : Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,2,1] ts := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact cover3_04_overlap_0_7_25
    · exact cover3_04_overlap_1_7_25
    · exact cover3_04_overlap_2_7_25
    · exact cover3_04_overlap_3_7_25
    · exact cover3_04_overlap_4_7_25
    · exact cover3_04_overlap_5_7_25
  · fin_cases i
    · exact cover3_04_overlap_0_25_7
    · exact cover3_04_overlap_1_25_7
    · exact cover3_04_overlap_2_25_7
    · exact cover3_04_overlap_3_25_7
    · exact cover3_04_overlap_4_25_7
    · exact cover3_04_overlap_5_25_7
  · fin_cases i
    · exact cover3_04_other_0_7_28
    · exact cover3_04_other_1_7_28
    · exact cover3_04_other_2_7_28
    · exact cover3_04_other_3_7_28
    · exact cover3_04_other_4_7_28
    · exact cover3_04_other_5_7_28
  · fin_cases i
    · exact cover3_04_other_0_28_7
    · exact cover3_04_other_1_28_7
    · exact cover3_04_other_2_28_7
    · exact cover3_04_other_3_28_7
    · exact cover3_04_other_4_28_7
    · exact cover3_04_other_5_28_7
  · fin_cases i
    · exact cover3_04_last_0_7_35
    · exact cover3_04_last_1_7_35
    · exact cover3_04_last_2_7_35
    · exact cover3_04_last_3_7_35
    · exact cover3_04_last_4_7_35
    · exact cover3_04_last_5_7_35
  · fin_cases i
    · exact cover3_04_last_0_35_7
    · exact cover3_04_last_1_35_7
    · exact cover3_04_last_2_35_7
    · exact cover3_04_last_3_35_7
    · exact cover3_04_last_4_35_7
    · exact cover3_04_last_5_35_7
  · fin_cases i
    · exact cover3_04_outer_0_7_41
    · exact cover3_04_outer_1_7_41
    · exact cover3_04_outer_2_7_41
    · exact cover3_04_outer_3_7_41
    · exact cover3_04_outer_4_7_41
    · exact cover3_04_outer_5_7_41
  · fin_cases i
    · exact cover3_04_outer_0_41_7
    · exact cover3_04_outer_1_41_7
    · exact cover3_04_outer_2_41_7
    · exact cover3_04_outer_3_41_7
    · exact cover3_04_outer_4_41_7
    · exact cover3_04_outer_5_41_7
  · fin_cases i
    · exact cover3_04_disjoint_0_7_56
    · exact cover3_04_disjoint_1_7_56
    · exact cover3_04_disjoint_2_7_56
    · exact cover3_04_disjoint_3_7_56
    · exact cover3_04_disjoint_4_7_56
    · exact cover3_04_disjoint_5_7_56
  · fin_cases i
    · exact cover3_04_disjoint_0_56_7
    · exact cover3_04_disjoint_1_56_7
    · exact cover3_04_disjoint_2_56_7
    · exact cover3_04_disjoint_3_56_7
    · exact cover3_04_disjoint_4_56_7
    · exact cover3_04_disjoint_5_56_7

theorem group37_444430 {ts : List ℕ} (ht : ts = [7,7] ∨ ts = [15] ∨ Cnt.Distinct37 ts)
    (i : Fin 6) : Cnt.Group 262 7 (Cnt.seven i) [4,4,4,4,3,0] ts := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · fin_cases i
    · exact cover3_05_overlap_0_7_25
    · exact cover3_05_overlap_1_7_25
    · exact cover3_05_overlap_2_7_25
    · exact cover3_05_overlap_3_7_25
    · exact cover3_05_overlap_4_7_25
    · exact cover3_05_overlap_5_7_25
  · fin_cases i
    · exact cover3_05_overlap_0_25_7
    · exact cover3_05_overlap_1_25_7
    · exact cover3_05_overlap_2_25_7
    · exact cover3_05_overlap_3_25_7
    · exact cover3_05_overlap_4_25_7
    · exact cover3_05_overlap_5_25_7
  · fin_cases i
    · exact cover3_05_other_0_7_28
    · exact cover3_05_other_1_7_28
    · exact cover3_05_other_2_7_28
    · exact cover3_05_other_3_7_28
    · exact cover3_05_other_4_7_28
    · exact cover3_05_other_5_7_28
  · fin_cases i
    · exact cover3_05_other_0_28_7
    · exact cover3_05_other_1_28_7
    · exact cover3_05_other_2_28_7
    · exact cover3_05_other_3_28_7
    · exact cover3_05_other_4_28_7
    · exact cover3_05_other_5_28_7
  · fin_cases i
    · exact cover3_05_last_0_7_35
    · exact cover3_05_last_1_7_35
    · exact cover3_05_last_2_7_35
    · exact cover3_05_last_3_7_35
    · exact cover3_05_last_4_7_35
    · exact cover3_05_last_5_7_35
  · fin_cases i
    · exact cover3_05_last_0_35_7
    · exact cover3_05_last_1_35_7
    · exact cover3_05_last_2_35_7
    · exact cover3_05_last_3_35_7
    · exact cover3_05_last_4_35_7
    · exact cover3_05_last_5_35_7
  · fin_cases i
    · exact cover3_05_outer_0_7_41
    · exact cover3_05_outer_1_7_41
    · exact cover3_05_outer_2_7_41
    · exact cover3_05_outer_3_7_41
    · exact cover3_05_outer_4_7_41
    · exact cover3_05_outer_5_7_41
  · fin_cases i
    · exact cover3_05_outer_0_41_7
    · exact cover3_05_outer_1_41_7
    · exact cover3_05_outer_2_41_7
    · exact cover3_05_outer_3_41_7
    · exact cover3_05_outer_4_41_7
    · exact cover3_05_outer_5_41_7
  · fin_cases i
    · exact cover3_05_disjoint_0_7_56
    · exact cover3_05_disjoint_1_7_56
    · exact cover3_05_disjoint_2_7_56
    · exact cover3_05_disjoint_3_7_56
    · exact cover3_05_disjoint_4_7_56
    · exact cover3_05_disjoint_5_7_56
  · fin_cases i
    · exact cover3_05_disjoint_0_56_7
    · exact cover3_05_disjoint_1_56_7
    · exact cover3_05_disjoint_2_56_7
    · exact cover3_05_disjoint_3_56_7
    · exact cover3_05_disjoint_4_56_7
    · exact cover3_05_disjoint_5_56_7

theorem Cnt.Checked37.group {v ts : List ℕ} (h : Cnt.Checked37 v ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) v ts := by
  rcases h with ⟨rfl, ht⟩ | ⟨hv, ht⟩
  · exact ht.group i
  · rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact group37_443332 ht i
    · exact group37_444322 ht i
    · exact group37_444331 ht i
    · exact group37_444421 ht i
    · exact group37_444430 ht i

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
