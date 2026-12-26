import MathProofs.Erdos151.RamseyCover131T3V00Long0Pair14And22
import MathProofs.Erdos151.RamseyCover131T3V00Long0Pair7And14
import MathProofs.Erdos151.RamseyCover131T3V00Long2Pair7And11
import MathProofs.Erdos151.RamseyCover131T3V00Long3Pair14And22
import MathProofs.Erdos151.RamseyCover131T3V00Long3Pair7And14
import MathProofs.Erdos151.RamseyCover131T3V00Long3Pair7And26
import MathProofs.Erdos151.RamseyCover131T3V00Long4Pair7And11
import MathProofs.Erdos151.RamseyCover131T3V00Long4Pair7And14
import MathProofs.Erdos151.RamseyCover131T3V00Long5Pair14And22
import MathProofs.Erdos151.RamseyCover131T3V00Long5Pair7And26
import MathProofs.Erdos151.RamseySevenOrder
import MathProofs.Erdos151.RamseyCover131T3V01Three13And14
import MathProofs.Erdos151.RamseyCover131T3V01Three13And21
import MathProofs.Erdos151.RamseyCover131T3V01Three28And35

namespace Erdos151

/-- Three orbits of increasing pairs under permutations preserving 443332. -/
def Cnt.ThreeOrbits (ts : List ℕ) : Prop :=
  ts = [13,14] ∨
  ts = [21,22] ∨
  ts = [25,26] ∨
  ts = [13,21] ∨
  ts = [13,25] ∨
  ts = [14,22] ∨
  ts = [14,26] ∨
  ts = [21,25] ∨
  ts = [22,26] ∨
  ts = [28,35]

theorem Cnt.ThreeOrbits.group {ts : List ℕ} (h : Cnt.ThreeOrbits ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,4,3,3,3,2] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_01_three13_14_0_13_14
    · exact cover3_01_three13_14_1_13_14
    · exact cover3_01_three13_14_2_13_14
    · exact cover3_01_three13_14_3_13_14
    · exact cover3_01_three13_14_4_13_14
    · exact cover3_01_three13_14_5_13_14
  · fin_cases i
    · exact cover3_01_three13_14_0_21_22
    · exact cover3_01_three13_14_1_21_22
    · exact cover3_01_three13_14_2_21_22
    · exact cover3_01_three13_14_3_21_22
    · exact cover3_01_three13_14_4_21_22
    · exact cover3_01_three13_14_5_21_22
  · fin_cases i
    · exact cover3_01_three13_14_0_25_26
    · exact cover3_01_three13_14_1_25_26
    · exact cover3_01_three13_14_2_25_26
    · exact cover3_01_three13_14_3_25_26
    · exact cover3_01_three13_14_4_25_26
    · exact cover3_01_three13_14_5_25_26
  · fin_cases i
    · exact cover3_01_three13_21_0_13_21
    · exact cover3_01_three13_21_1_13_21
    · exact cover3_01_three13_21_2_13_21
    · exact cover3_01_three13_21_3_13_21
    · exact cover3_01_three13_21_4_13_21
    · exact cover3_01_three13_21_5_13_21
  · fin_cases i
    · exact cover3_01_three13_21_0_13_25
    · exact cover3_01_three13_21_1_13_25
    · exact cover3_01_three13_21_2_13_25
    · exact cover3_01_three13_21_3_13_25
    · exact cover3_01_three13_21_4_13_25
    · exact cover3_01_three13_21_5_13_25
  · fin_cases i
    · exact cover3_01_three13_21_0_14_22
    · exact cover3_01_three13_21_1_14_22
    · exact cover3_01_three13_21_2_14_22
    · exact cover3_01_three13_21_3_14_22
    · exact cover3_01_three13_21_4_14_22
    · exact cover3_01_three13_21_5_14_22
  · fin_cases i
    · exact cover3_01_three13_21_0_14_26
    · exact cover3_01_three13_21_1_14_26
    · exact cover3_01_three13_21_2_14_26
    · exact cover3_01_three13_21_3_14_26
    · exact cover3_01_three13_21_4_14_26
    · exact cover3_01_three13_21_5_14_26
  · fin_cases i
    · exact cover3_01_three13_21_0_21_25
    · exact cover3_01_three13_21_1_21_25
    · exact cover3_01_three13_21_2_21_25
    · exact cover3_01_three13_21_3_21_25
    · exact cover3_01_three13_21_4_21_25
    · exact cover3_01_three13_21_5_21_25
  · fin_cases i
    · exact cover3_01_three13_21_0_22_26
    · exact cover3_01_three13_21_1_22_26
    · exact cover3_01_three13_21_2_22_26
    · exact cover3_01_three13_21_3_22_26
    · exact cover3_01_three13_21_4_22_26
    · exact cover3_01_three13_21_5_22_26
  · fin_cases i
    · exact cover3_01_three28_35_0_28_35
    · exact cover3_01_three28_35_1_28_35
    · exact cover3_01_three28_35_2_28_35
    · exact cover3_01_three28_35_3_28_35
    · exact cover3_01_three28_35_4_28_35
    · exact cover3_01_three28_35_5_28_35

def Cnt.LongPairs0 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 0 ∧ ts = [14,22]) ∨
  (i = 0 ∧ ts = [14,26]) ∨
  (i = 0 ∧ ts = [14,28]) ∨
  (i = 0 ∧ ts = [14,38]) ∨
  (i = 0 ∧ ts = [14,42]) ∨
  (i = 0 ∧ ts = [14,44]) ∨
  (i = 0 ∧ ts = [22,26]) ∨
  (i = 0 ∧ ts = [22,28]) ∨
  (i = 0 ∧ ts = [22,38]) ∨
  (i = 0 ∧ ts = [22,50]) ∨
  (i = 0 ∧ ts = [22,52]) ∨
  (i = 0 ∧ ts = [26,28]) ∨
  (i = 0 ∧ ts = [26,42]) ∨
  (i = 0 ∧ ts = [26,50]) ∨
  (i = 0 ∧ ts = [26,56]) ∨
  (i = 0 ∧ ts = [28,44]) ∨
  (i = 0 ∧ ts = [28,52]) ∨
  (i = 0 ∧ ts = [28,56]) ∨
  (i = 0 ∧ ts = [38,42]) ∨
  (i = 0 ∧ ts = [38,44]) ∨
  (i = 0 ∧ ts = [38,50]) ∨
  (i = 0 ∧ ts = [38,52]) ∨
  (i = 0 ∧ ts = [42,44]) ∨
  (i = 0 ∧ ts = [42,50]) ∨
  (i = 0 ∧ ts = [42,56]) ∨
  (i = 0 ∧ ts = [44,52]) ∨
  (i = 0 ∧ ts = [44,56]) ∨
  (i = 0 ∧ ts = [50,52]) ∨
  (i = 0 ∧ ts = [50,56]) ∨
  (i = 0 ∧ ts = [52,56])

theorem Cnt.LongPairs0.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs0 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long0_14_22_0_14_22
  · exact cover3_00_long0_14_22_0_14_26
  · exact cover3_00_long0_14_22_0_14_28
  · exact cover3_00_long0_14_22_0_14_38
  · exact cover3_00_long0_14_22_0_14_42
  · exact cover3_00_long0_14_22_0_14_44
  · exact cover3_00_long0_14_22_0_22_26
  · exact cover3_00_long0_14_22_0_22_28
  · exact cover3_00_long0_14_22_0_22_38
  · exact cover3_00_long0_14_22_0_22_50
  · exact cover3_00_long0_14_22_0_22_52
  · exact cover3_00_long0_14_22_0_26_28
  · exact cover3_00_long0_14_22_0_26_42
  · exact cover3_00_long0_14_22_0_26_50
  · exact cover3_00_long0_14_22_0_26_56
  · exact cover3_00_long0_14_22_0_28_44
  · exact cover3_00_long0_14_22_0_28_52
  · exact cover3_00_long0_14_22_0_28_56
  · exact cover3_00_long0_14_22_0_38_42
  · exact cover3_00_long0_14_22_0_38_44
  · exact cover3_00_long0_14_22_0_38_50
  · exact cover3_00_long0_14_22_0_38_52
  · exact cover3_00_long0_14_22_0_42_44
  · exact cover3_00_long0_14_22_0_42_50
  · exact cover3_00_long0_14_22_0_42_56
  · exact cover3_00_long0_14_22_0_44_52
  · exact cover3_00_long0_14_22_0_44_56
  · exact cover3_00_long0_14_22_0_50_52
  · exact cover3_00_long0_14_22_0_50_56
  · exact cover3_00_long0_14_22_0_52_56

def Cnt.LongPairs1 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 0 ∧ ts = [7,14]) ∨
  (i = 0 ∧ ts = [7,22]) ∨
  (i = 0 ∧ ts = [7,38]) ∨
  (i = 0 ∧ ts = [11,14]) ∨
  (i = 0 ∧ ts = [11,26]) ∨
  (i = 0 ∧ ts = [11,42]) ∨
  (i = 0 ∧ ts = [13,14]) ∨
  (i = 0 ∧ ts = [13,28]) ∨
  (i = 0 ∧ ts = [13,44]) ∨
  (i = 0 ∧ ts = [19,22]) ∨
  (i = 0 ∧ ts = [19,26]) ∨
  (i = 0 ∧ ts = [19,50]) ∨
  (i = 0 ∧ ts = [21,22]) ∨
  (i = 0 ∧ ts = [21,28]) ∨
  (i = 0 ∧ ts = [21,52]) ∨
  (i = 0 ∧ ts = [25,26]) ∨
  (i = 0 ∧ ts = [25,28]) ∨
  (i = 0 ∧ ts = [25,56]) ∨
  (i = 0 ∧ ts = [35,38]) ∨
  (i = 0 ∧ ts = [35,42]) ∨
  (i = 0 ∧ ts = [35,50]) ∨
  (i = 0 ∧ ts = [37,38]) ∨
  (i = 0 ∧ ts = [37,44]) ∨
  (i = 0 ∧ ts = [37,52]) ∨
  (i = 0 ∧ ts = [41,42]) ∨
  (i = 0 ∧ ts = [41,44]) ∨
  (i = 0 ∧ ts = [41,56]) ∨
  (i = 0 ∧ ts = [49,50]) ∨
  (i = 0 ∧ ts = [49,52]) ∨
  (i = 0 ∧ ts = [49,56])

theorem Cnt.LongPairs1.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs1 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long0_7_14_0_7_14
  · exact cover3_00_long0_7_14_0_7_22
  · exact cover3_00_long0_7_14_0_7_38
  · exact cover3_00_long0_7_14_0_11_14
  · exact cover3_00_long0_7_14_0_11_26
  · exact cover3_00_long0_7_14_0_11_42
  · exact cover3_00_long0_7_14_0_13_14
  · exact cover3_00_long0_7_14_0_13_28
  · exact cover3_00_long0_7_14_0_13_44
  · exact cover3_00_long0_7_14_0_19_22
  · exact cover3_00_long0_7_14_0_19_26
  · exact cover3_00_long0_7_14_0_19_50
  · exact cover3_00_long0_7_14_0_21_22
  · exact cover3_00_long0_7_14_0_21_28
  · exact cover3_00_long0_7_14_0_21_52
  · exact cover3_00_long0_7_14_0_25_26
  · exact cover3_00_long0_7_14_0_25_28
  · exact cover3_00_long0_7_14_0_25_56
  · exact cover3_00_long0_7_14_0_35_38
  · exact cover3_00_long0_7_14_0_35_42
  · exact cover3_00_long0_7_14_0_35_50
  · exact cover3_00_long0_7_14_0_37_38
  · exact cover3_00_long0_7_14_0_37_44
  · exact cover3_00_long0_7_14_0_37_52
  · exact cover3_00_long0_7_14_0_41_42
  · exact cover3_00_long0_7_14_0_41_44
  · exact cover3_00_long0_7_14_0_41_56
  · exact cover3_00_long0_7_14_0_49_50
  · exact cover3_00_long0_7_14_0_49_52
  · exact cover3_00_long0_7_14_0_49_56

def Cnt.LongPairs2 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 1 ∧ ts = [7,13]) ∨
  (i = 1 ∧ ts = [7,21]) ∨
  (i = 1 ∧ ts = [7,37]) ∨
  (i = 1 ∧ ts = [11,13]) ∨
  (i = 1 ∧ ts = [11,25]) ∨
  (i = 1 ∧ ts = [11,41]) ∨
  (i = 1 ∧ ts = [19,21]) ∨
  (i = 1 ∧ ts = [19,25]) ∨
  (i = 1 ∧ ts = [19,49]) ∨
  (i = 1 ∧ ts = [35,37]) ∨
  (i = 1 ∧ ts = [35,41]) ∨
  (i = 1 ∧ ts = [35,49]) ∨
  (i = 2 ∧ ts = [7,11]) ∨
  (i = 2 ∧ ts = [7,19]) ∨
  (i = 2 ∧ ts = [7,35]) ∨
  (i = 2 ∧ ts = [11,13]) ∨
  (i = 2 ∧ ts = [13,25]) ∨
  (i = 2 ∧ ts = [13,41]) ∨
  (i = 2 ∧ ts = [19,21]) ∨
  (i = 2 ∧ ts = [21,25]) ∨
  (i = 2 ∧ ts = [21,49]) ∨
  (i = 2 ∧ ts = [35,37]) ∨
  (i = 2 ∧ ts = [37,41]) ∨
  (i = 2 ∧ ts = [37,49]) ∨
  (i = 3 ∧ ts = [7,11]) ∨
  (i = 3 ∧ ts = [7,13]) ∨
  (i = 3 ∧ ts = [11,19]) ∨
  (i = 3 ∧ ts = [11,35]) ∨
  (i = 3 ∧ ts = [13,21]) ∨
  (i = 3 ∧ ts = [13,37])

theorem Cnt.LongPairs2.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs2 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long2_7_11_1_7_13
  · exact cover3_00_long2_7_11_1_7_21
  · exact cover3_00_long2_7_11_1_7_37
  · exact cover3_00_long2_7_11_1_11_13
  · exact cover3_00_long2_7_11_1_11_25
  · exact cover3_00_long2_7_11_1_11_41
  · exact cover3_00_long2_7_11_1_19_21
  · exact cover3_00_long2_7_11_1_19_25
  · exact cover3_00_long2_7_11_1_19_49
  · exact cover3_00_long2_7_11_1_35_37
  · exact cover3_00_long2_7_11_1_35_41
  · exact cover3_00_long2_7_11_1_35_49
  · exact cover3_00_long2_7_11_2_7_11
  · exact cover3_00_long2_7_11_2_7_19
  · exact cover3_00_long2_7_11_2_7_35
  · exact cover3_00_long2_7_11_2_11_13
  · exact cover3_00_long2_7_11_2_13_25
  · exact cover3_00_long2_7_11_2_13_41
  · exact cover3_00_long2_7_11_2_19_21
  · exact cover3_00_long2_7_11_2_21_25
  · exact cover3_00_long2_7_11_2_21_49
  · exact cover3_00_long2_7_11_2_35_37
  · exact cover3_00_long2_7_11_2_37_41
  · exact cover3_00_long2_7_11_2_37_49
  · exact cover3_00_long2_7_11_3_7_11
  · exact cover3_00_long2_7_11_3_7_13
  · exact cover3_00_long2_7_11_3_11_19
  · exact cover3_00_long2_7_11_3_11_35
  · exact cover3_00_long2_7_11_3_13_21
  · exact cover3_00_long2_7_11_3_13_37

def Cnt.LongPairs3 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 3 ∧ ts = [19,25]) ∨
  (i = 3 ∧ ts = [21,25]) ∨
  (i = 3 ∧ ts = [25,49]) ∨
  (i = 3 ∧ ts = [35,41]) ∨
  (i = 3 ∧ ts = [37,41]) ∨
  (i = 3 ∧ ts = [41,49]) ∨
  (i = 4 ∧ ts = [7,19]) ∨
  (i = 4 ∧ ts = [7,21]) ∨
  (i = 4 ∧ ts = [11,19]) ∨
  (i = 4 ∧ ts = [11,25]) ∨
  (i = 4 ∧ ts = [13,21]) ∨
  (i = 4 ∧ ts = [13,25]) ∨
  (i = 4 ∧ ts = [19,35]) ∨
  (i = 4 ∧ ts = [21,37]) ∨
  (i = 4 ∧ ts = [25,41]) ∨
  (i = 4 ∧ ts = [35,49]) ∨
  (i = 4 ∧ ts = [37,49]) ∨
  (i = 4 ∧ ts = [41,49]) ∨
  (i = 5 ∧ ts = [7,35]) ∨
  (i = 5 ∧ ts = [7,37]) ∨
  (i = 5 ∧ ts = [11,35]) ∨
  (i = 5 ∧ ts = [11,41]) ∨
  (i = 5 ∧ ts = [13,37]) ∨
  (i = 5 ∧ ts = [13,41]) ∨
  (i = 5 ∧ ts = [19,35]) ∨
  (i = 5 ∧ ts = [19,49]) ∨
  (i = 5 ∧ ts = [21,37]) ∨
  (i = 5 ∧ ts = [21,49]) ∨
  (i = 5 ∧ ts = [25,41]) ∨
  (i = 5 ∧ ts = [25,49])

theorem Cnt.LongPairs3.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs3 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long2_7_11_3_19_25
  · exact cover3_00_long2_7_11_3_21_25
  · exact cover3_00_long2_7_11_3_25_49
  · exact cover3_00_long2_7_11_3_35_41
  · exact cover3_00_long2_7_11_3_37_41
  · exact cover3_00_long2_7_11_3_41_49
  · exact cover3_00_long2_7_11_4_7_19
  · exact cover3_00_long2_7_11_4_7_21
  · exact cover3_00_long2_7_11_4_11_19
  · exact cover3_00_long2_7_11_4_11_25
  · exact cover3_00_long2_7_11_4_13_21
  · exact cover3_00_long2_7_11_4_13_25
  · exact cover3_00_long2_7_11_4_19_35
  · exact cover3_00_long2_7_11_4_21_37
  · exact cover3_00_long2_7_11_4_25_41
  · exact cover3_00_long2_7_11_4_35_49
  · exact cover3_00_long2_7_11_4_37_49
  · exact cover3_00_long2_7_11_4_41_49
  · exact cover3_00_long2_7_11_5_7_35
  · exact cover3_00_long2_7_11_5_7_37
  · exact cover3_00_long2_7_11_5_11_35
  · exact cover3_00_long2_7_11_5_11_41
  · exact cover3_00_long2_7_11_5_13_37
  · exact cover3_00_long2_7_11_5_13_41
  · exact cover3_00_long2_7_11_5_19_35
  · exact cover3_00_long2_7_11_5_19_49
  · exact cover3_00_long2_7_11_5_21_37
  · exact cover3_00_long2_7_11_5_21_49
  · exact cover3_00_long2_7_11_5_25_41
  · exact cover3_00_long2_7_11_5_25_49

def Cnt.LongPairs4 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 1 ∧ ts = [14,28]) ∨
  (i = 1 ∧ ts = [14,44]) ∨
  (i = 1 ∧ ts = [22,28]) ∨
  (i = 1 ∧ ts = [22,52]) ∨
  (i = 1 ∧ ts = [26,28]) ∨
  (i = 1 ∧ ts = [26,56]) ∨
  (i = 1 ∧ ts = [38,44]) ∨
  (i = 1 ∧ ts = [38,52]) ∨
  (i = 1 ∧ ts = [42,44]) ∨
  (i = 1 ∧ ts = [42,56]) ∨
  (i = 1 ∧ ts = [50,52]) ∨
  (i = 1 ∧ ts = [50,56]) ∨
  (i = 2 ∧ ts = [14,26]) ∨
  (i = 2 ∧ ts = [14,42]) ∨
  (i = 2 ∧ ts = [22,26]) ∨
  (i = 2 ∧ ts = [22,50]) ∨
  (i = 2 ∧ ts = [26,28]) ∨
  (i = 2 ∧ ts = [28,56]) ∨
  (i = 2 ∧ ts = [38,42]) ∨
  (i = 2 ∧ ts = [38,50]) ∨
  (i = 2 ∧ ts = [42,44]) ∨
  (i = 2 ∧ ts = [44,56]) ∨
  (i = 2 ∧ ts = [50,52]) ∨
  (i = 2 ∧ ts = [52,56]) ∨
  (i = 3 ∧ ts = [14,22]) ∨
  (i = 3 ∧ ts = [14,38]) ∨
  (i = 3 ∧ ts = [22,26]) ∨
  (i = 3 ∧ ts = [22,28]) ∨
  (i = 3 ∧ ts = [26,50]) ∨
  (i = 3 ∧ ts = [28,52])

theorem Cnt.LongPairs4.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs4 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long3_14_22_1_14_28
  · exact cover3_00_long3_14_22_1_14_44
  · exact cover3_00_long3_14_22_1_22_28
  · exact cover3_00_long3_14_22_1_22_52
  · exact cover3_00_long3_14_22_1_26_28
  · exact cover3_00_long3_14_22_1_26_56
  · exact cover3_00_long3_14_22_1_38_44
  · exact cover3_00_long3_14_22_1_38_52
  · exact cover3_00_long3_14_22_1_42_44
  · exact cover3_00_long3_14_22_1_42_56
  · exact cover3_00_long3_14_22_1_50_52
  · exact cover3_00_long3_14_22_1_50_56
  · exact cover3_00_long3_14_22_2_14_26
  · exact cover3_00_long3_14_22_2_14_42
  · exact cover3_00_long3_14_22_2_22_26
  · exact cover3_00_long3_14_22_2_22_50
  · exact cover3_00_long3_14_22_2_26_28
  · exact cover3_00_long3_14_22_2_28_56
  · exact cover3_00_long3_14_22_2_38_42
  · exact cover3_00_long3_14_22_2_38_50
  · exact cover3_00_long3_14_22_2_42_44
  · exact cover3_00_long3_14_22_2_44_56
  · exact cover3_00_long3_14_22_2_50_52
  · exact cover3_00_long3_14_22_2_52_56
  · exact cover3_00_long3_14_22_3_14_22
  · exact cover3_00_long3_14_22_3_14_38
  · exact cover3_00_long3_14_22_3_22_26
  · exact cover3_00_long3_14_22_3_22_28
  · exact cover3_00_long3_14_22_3_26_50
  · exact cover3_00_long3_14_22_3_28_52

def Cnt.LongPairs5 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 3 ∧ ts = [38,42]) ∨
  (i = 3 ∧ ts = [38,44]) ∨
  (i = 3 ∧ ts = [42,50]) ∨
  (i = 3 ∧ ts = [44,52]) ∨
  (i = 3 ∧ ts = [50,56]) ∨
  (i = 3 ∧ ts = [52,56]) ∨
  (i = 4 ∧ ts = [14,22]) ∨
  (i = 4 ∧ ts = [14,26]) ∨
  (i = 4 ∧ ts = [14,28]) ∨
  (i = 4 ∧ ts = [22,38]) ∨
  (i = 4 ∧ ts = [26,42]) ∨
  (i = 4 ∧ ts = [28,44]) ∨
  (i = 4 ∧ ts = [38,50]) ∨
  (i = 4 ∧ ts = [38,52]) ∨
  (i = 4 ∧ ts = [42,50]) ∨
  (i = 4 ∧ ts = [42,56]) ∨
  (i = 4 ∧ ts = [44,52]) ∨
  (i = 4 ∧ ts = [44,56]) ∨
  (i = 5 ∧ ts = [14,38]) ∨
  (i = 5 ∧ ts = [14,42]) ∨
  (i = 5 ∧ ts = [14,44]) ∨
  (i = 5 ∧ ts = [22,38]) ∨
  (i = 5 ∧ ts = [22,50]) ∨
  (i = 5 ∧ ts = [22,52]) ∨
  (i = 5 ∧ ts = [26,42]) ∨
  (i = 5 ∧ ts = [26,50]) ∨
  (i = 5 ∧ ts = [26,56]) ∨
  (i = 5 ∧ ts = [28,44]) ∨
  (i = 5 ∧ ts = [28,52]) ∨
  (i = 5 ∧ ts = [28,56])

theorem Cnt.LongPairs5.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs5 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long3_14_22_3_38_42
  · exact cover3_00_long3_14_22_3_38_44
  · exact cover3_00_long3_14_22_3_42_50
  · exact cover3_00_long3_14_22_3_44_52
  · exact cover3_00_long3_14_22_3_50_56
  · exact cover3_00_long3_14_22_3_52_56
  · exact cover3_00_long3_14_22_4_14_22
  · exact cover3_00_long3_14_22_4_14_26
  · exact cover3_00_long3_14_22_4_14_28
  · exact cover3_00_long3_14_22_4_22_38
  · exact cover3_00_long3_14_22_4_26_42
  · exact cover3_00_long3_14_22_4_28_44
  · exact cover3_00_long3_14_22_4_38_50
  · exact cover3_00_long3_14_22_4_38_52
  · exact cover3_00_long3_14_22_4_42_50
  · exact cover3_00_long3_14_22_4_42_56
  · exact cover3_00_long3_14_22_4_44_52
  · exact cover3_00_long3_14_22_4_44_56
  · exact cover3_00_long3_14_22_5_14_38
  · exact cover3_00_long3_14_22_5_14_42
  · exact cover3_00_long3_14_22_5_14_44
  · exact cover3_00_long3_14_22_5_22_38
  · exact cover3_00_long3_14_22_5_22_50
  · exact cover3_00_long3_14_22_5_22_52
  · exact cover3_00_long3_14_22_5_26_42
  · exact cover3_00_long3_14_22_5_26_50
  · exact cover3_00_long3_14_22_5_26_56
  · exact cover3_00_long3_14_22_5_28_44
  · exact cover3_00_long3_14_22_5_28_52
  · exact cover3_00_long3_14_22_5_28_56

def Cnt.LongPairs6 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 1 ∧ ts = [13,14]) ∨
  (i = 1 ∧ ts = [21,22]) ∨
  (i = 1 ∧ ts = [25,26]) ∨
  (i = 1 ∧ ts = [37,38]) ∨
  (i = 1 ∧ ts = [41,42]) ∨
  (i = 1 ∧ ts = [49,50]) ∨
  (i = 2 ∧ ts = [11,14]) ∨
  (i = 2 ∧ ts = [19,22]) ∨
  (i = 2 ∧ ts = [25,28]) ∨
  (i = 2 ∧ ts = [35,38]) ∨
  (i = 2 ∧ ts = [41,44]) ∨
  (i = 2 ∧ ts = [49,52]) ∨
  (i = 3 ∧ ts = [7,14]) ∨
  (i = 3 ∧ ts = [19,26]) ∨
  (i = 3 ∧ ts = [21,28]) ∨
  (i = 3 ∧ ts = [35,42]) ∨
  (i = 3 ∧ ts = [37,44]) ∨
  (i = 3 ∧ ts = [49,56]) ∨
  (i = 4 ∧ ts = [7,22]) ∨
  (i = 4 ∧ ts = [11,26]) ∨
  (i = 4 ∧ ts = [13,28]) ∨
  (i = 4 ∧ ts = [35,50]) ∨
  (i = 4 ∧ ts = [37,52]) ∨
  (i = 4 ∧ ts = [41,56]) ∨
  (i = 5 ∧ ts = [7,38]) ∨
  (i = 5 ∧ ts = [11,42]) ∨
  (i = 5 ∧ ts = [13,44]) ∨
  (i = 5 ∧ ts = [19,50]) ∨
  (i = 5 ∧ ts = [21,52]) ∨
  (i = 5 ∧ ts = [25,56])

theorem Cnt.LongPairs6.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs6 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long3_7_14_1_13_14
  · exact cover3_00_long3_7_14_1_21_22
  · exact cover3_00_long3_7_14_1_25_26
  · exact cover3_00_long3_7_14_1_37_38
  · exact cover3_00_long3_7_14_1_41_42
  · exact cover3_00_long3_7_14_1_49_50
  · exact cover3_00_long3_7_14_2_11_14
  · exact cover3_00_long3_7_14_2_19_22
  · exact cover3_00_long3_7_14_2_25_28
  · exact cover3_00_long3_7_14_2_35_38
  · exact cover3_00_long3_7_14_2_41_44
  · exact cover3_00_long3_7_14_2_49_52
  · exact cover3_00_long3_7_14_3_7_14
  · exact cover3_00_long3_7_14_3_19_26
  · exact cover3_00_long3_7_14_3_21_28
  · exact cover3_00_long3_7_14_3_35_42
  · exact cover3_00_long3_7_14_3_37_44
  · exact cover3_00_long3_7_14_3_49_56
  · exact cover3_00_long3_7_14_4_7_22
  · exact cover3_00_long3_7_14_4_11_26
  · exact cover3_00_long3_7_14_4_13_28
  · exact cover3_00_long3_7_14_4_35_50
  · exact cover3_00_long3_7_14_4_37_52
  · exact cover3_00_long3_7_14_4_41_56
  · exact cover3_00_long3_7_14_5_7_38
  · exact cover3_00_long3_7_14_5_11_42
  · exact cover3_00_long3_7_14_5_13_44
  · exact cover3_00_long3_7_14_5_19_50
  · exact cover3_00_long3_7_14_5_21_52
  · exact cover3_00_long3_7_14_5_25_56

def Cnt.LongPairs7 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 1 ∧ ts = [13,22]) ∨
  (i = 1 ∧ ts = [13,26]) ∨
  (i = 1 ∧ ts = [13,38]) ∨
  (i = 1 ∧ ts = [13,42]) ∨
  (i = 1 ∧ ts = [14,21]) ∨
  (i = 1 ∧ ts = [14,25]) ∨
  (i = 1 ∧ ts = [14,37]) ∨
  (i = 1 ∧ ts = [14,41]) ∨
  (i = 1 ∧ ts = [21,26]) ∨
  (i = 1 ∧ ts = [21,38]) ∨
  (i = 1 ∧ ts = [21,50]) ∨
  (i = 1 ∧ ts = [22,25]) ∨
  (i = 1 ∧ ts = [22,37]) ∨
  (i = 1 ∧ ts = [22,49]) ∨
  (i = 1 ∧ ts = [25,42]) ∨
  (i = 1 ∧ ts = [25,50]) ∨
  (i = 1 ∧ ts = [26,41]) ∨
  (i = 1 ∧ ts = [26,49]) ∨
  (i = 1 ∧ ts = [37,42]) ∨
  (i = 1 ∧ ts = [37,50]) ∨
  (i = 1 ∧ ts = [38,41]) ∨
  (i = 1 ∧ ts = [38,49]) ∨
  (i = 1 ∧ ts = [41,50]) ∨
  (i = 1 ∧ ts = [42,49]) ∨
  (i = 2 ∧ ts = [11,22]) ∨
  (i = 2 ∧ ts = [11,28]) ∨
  (i = 2 ∧ ts = [11,38]) ∨
  (i = 2 ∧ ts = [11,44]) ∨
  (i = 2 ∧ ts = [14,19]) ∨
  (i = 2 ∧ ts = [14,25])

theorem Cnt.LongPairs7.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs7 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long3_7_26_1_13_22
  · exact cover3_00_long3_7_26_1_13_26
  · exact cover3_00_long3_7_26_1_13_38
  · exact cover3_00_long3_7_26_1_13_42
  · exact cover3_00_long3_7_26_1_14_21
  · exact cover3_00_long3_7_26_1_14_25
  · exact cover3_00_long3_7_26_1_14_37
  · exact cover3_00_long3_7_26_1_14_41
  · exact cover3_00_long3_7_26_1_21_26
  · exact cover3_00_long3_7_26_1_21_38
  · exact cover3_00_long3_7_26_1_21_50
  · exact cover3_00_long3_7_26_1_22_25
  · exact cover3_00_long3_7_26_1_22_37
  · exact cover3_00_long3_7_26_1_22_49
  · exact cover3_00_long3_7_26_1_25_42
  · exact cover3_00_long3_7_26_1_25_50
  · exact cover3_00_long3_7_26_1_26_41
  · exact cover3_00_long3_7_26_1_26_49
  · exact cover3_00_long3_7_26_1_37_42
  · exact cover3_00_long3_7_26_1_37_50
  · exact cover3_00_long3_7_26_1_38_41
  · exact cover3_00_long3_7_26_1_38_49
  · exact cover3_00_long3_7_26_1_41_50
  · exact cover3_00_long3_7_26_1_42_49
  · exact cover3_00_long3_7_26_2_11_22
  · exact cover3_00_long3_7_26_2_11_28
  · exact cover3_00_long3_7_26_2_11_38
  · exact cover3_00_long3_7_26_2_11_44
  · exact cover3_00_long3_7_26_2_14_19
  · exact cover3_00_long3_7_26_2_14_25

def Cnt.LongPairs8 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 2 ∧ ts = [14,35]) ∨
  (i = 2 ∧ ts = [14,41]) ∨
  (i = 2 ∧ ts = [19,28]) ∨
  (i = 2 ∧ ts = [19,38]) ∨
  (i = 2 ∧ ts = [19,52]) ∨
  (i = 2 ∧ ts = [22,25]) ∨
  (i = 2 ∧ ts = [22,35]) ∨
  (i = 2 ∧ ts = [22,49]) ∨
  (i = 2 ∧ ts = [25,44]) ∨
  (i = 2 ∧ ts = [25,52]) ∨
  (i = 2 ∧ ts = [28,41]) ∨
  (i = 2 ∧ ts = [28,49]) ∨
  (i = 2 ∧ ts = [35,44]) ∨
  (i = 2 ∧ ts = [35,52]) ∨
  (i = 2 ∧ ts = [38,41]) ∨
  (i = 2 ∧ ts = [38,49]) ∨
  (i = 2 ∧ ts = [41,52]) ∨
  (i = 2 ∧ ts = [44,49]) ∨
  (i = 3 ∧ ts = [7,26]) ∨
  (i = 3 ∧ ts = [7,28]) ∨
  (i = 3 ∧ ts = [7,42]) ∨
  (i = 3 ∧ ts = [7,44]) ∨
  (i = 3 ∧ ts = [14,19]) ∨
  (i = 3 ∧ ts = [14,21]) ∨
  (i = 3 ∧ ts = [14,35]) ∨
  (i = 3 ∧ ts = [14,37]) ∨
  (i = 3 ∧ ts = [19,28]) ∨
  (i = 3 ∧ ts = [19,42]) ∨
  (i = 3 ∧ ts = [19,56]) ∨
  (i = 3 ∧ ts = [21,26])

theorem Cnt.LongPairs8.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs8 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long3_7_26_2_14_35
  · exact cover3_00_long3_7_26_2_14_41
  · exact cover3_00_long3_7_26_2_19_28
  · exact cover3_00_long3_7_26_2_19_38
  · exact cover3_00_long3_7_26_2_19_52
  · exact cover3_00_long3_7_26_2_22_25
  · exact cover3_00_long3_7_26_2_22_35
  · exact cover3_00_long3_7_26_2_22_49
  · exact cover3_00_long3_7_26_2_25_44
  · exact cover3_00_long3_7_26_2_25_52
  · exact cover3_00_long3_7_26_2_28_41
  · exact cover3_00_long3_7_26_2_28_49
  · exact cover3_00_long3_7_26_2_35_44
  · exact cover3_00_long3_7_26_2_35_52
  · exact cover3_00_long3_7_26_2_38_41
  · exact cover3_00_long3_7_26_2_38_49
  · exact cover3_00_long3_7_26_2_41_52
  · exact cover3_00_long3_7_26_2_44_49
  · exact cover3_00_long3_7_26_3_7_26
  · exact cover3_00_long3_7_26_3_7_28
  · exact cover3_00_long3_7_26_3_7_42
  · exact cover3_00_long3_7_26_3_7_44
  · exact cover3_00_long3_7_26_3_14_19
  · exact cover3_00_long3_7_26_3_14_21
  · exact cover3_00_long3_7_26_3_14_35
  · exact cover3_00_long3_7_26_3_14_37
  · exact cover3_00_long3_7_26_3_19_28
  · exact cover3_00_long3_7_26_3_19_42
  · exact cover3_00_long3_7_26_3_19_56
  · exact cover3_00_long3_7_26_3_21_26

def Cnt.LongPairs9 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 3 ∧ ts = [21,44]) ∨
  (i = 3 ∧ ts = [21,56]) ∨
  (i = 3 ∧ ts = [26,35]) ∨
  (i = 3 ∧ ts = [26,49]) ∨
  (i = 3 ∧ ts = [28,37]) ∨
  (i = 3 ∧ ts = [28,49]) ∨
  (i = 3 ∧ ts = [35,44]) ∨
  (i = 3 ∧ ts = [35,56]) ∨
  (i = 3 ∧ ts = [37,42]) ∨
  (i = 3 ∧ ts = [37,56]) ∨
  (i = 3 ∧ ts = [42,49]) ∨
  (i = 3 ∧ ts = [44,49]) ∨
  (i = 4 ∧ ts = [7,26]) ∨
  (i = 4 ∧ ts = [7,28]) ∨
  (i = 4 ∧ ts = [7,50]) ∨
  (i = 4 ∧ ts = [7,52]) ∨
  (i = 4 ∧ ts = [11,22]) ∨
  (i = 4 ∧ ts = [11,28]) ∨
  (i = 4 ∧ ts = [11,50]) ∨
  (i = 4 ∧ ts = [11,56]) ∨
  (i = 4 ∧ ts = [13,22]) ∨
  (i = 4 ∧ ts = [13,26]) ∨
  (i = 4 ∧ ts = [13,52]) ∨
  (i = 4 ∧ ts = [13,56]) ∨
  (i = 4 ∧ ts = [22,35]) ∨
  (i = 4 ∧ ts = [22,37]) ∨
  (i = 4 ∧ ts = [26,35]) ∨
  (i = 4 ∧ ts = [26,41]) ∨
  (i = 4 ∧ ts = [28,37]) ∨
  (i = 4 ∧ ts = [28,41])

theorem Cnt.LongPairs9.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs9 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long3_7_26_3_21_44
  · exact cover3_00_long3_7_26_3_21_56
  · exact cover3_00_long3_7_26_3_26_35
  · exact cover3_00_long3_7_26_3_26_49
  · exact cover3_00_long3_7_26_3_28_37
  · exact cover3_00_long3_7_26_3_28_49
  · exact cover3_00_long3_7_26_3_35_44
  · exact cover3_00_long3_7_26_3_35_56
  · exact cover3_00_long3_7_26_3_37_42
  · exact cover3_00_long3_7_26_3_37_56
  · exact cover3_00_long3_7_26_3_42_49
  · exact cover3_00_long3_7_26_3_44_49
  · exact cover3_00_long3_7_26_4_7_26
  · exact cover3_00_long3_7_26_4_7_28
  · exact cover3_00_long3_7_26_4_7_50
  · exact cover3_00_long3_7_26_4_7_52
  · exact cover3_00_long3_7_26_4_11_22
  · exact cover3_00_long3_7_26_4_11_28
  · exact cover3_00_long3_7_26_4_11_50
  · exact cover3_00_long3_7_26_4_11_56
  · exact cover3_00_long3_7_26_4_13_22
  · exact cover3_00_long3_7_26_4_13_26
  · exact cover3_00_long3_7_26_4_13_52
  · exact cover3_00_long3_7_26_4_13_56
  · exact cover3_00_long3_7_26_4_22_35
  · exact cover3_00_long3_7_26_4_22_37
  · exact cover3_00_long3_7_26_4_26_35
  · exact cover3_00_long3_7_26_4_26_41
  · exact cover3_00_long3_7_26_4_28_37
  · exact cover3_00_long3_7_26_4_28_41

def Cnt.LongPairs10 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 4 ∧ ts = [35,52]) ∨
  (i = 4 ∧ ts = [35,56]) ∨
  (i = 4 ∧ ts = [37,50]) ∨
  (i = 4 ∧ ts = [37,56]) ∨
  (i = 4 ∧ ts = [41,50]) ∨
  (i = 4 ∧ ts = [41,52]) ∨
  (i = 5 ∧ ts = [7,42]) ∨
  (i = 5 ∧ ts = [7,44]) ∨
  (i = 5 ∧ ts = [7,50]) ∨
  (i = 5 ∧ ts = [7,52]) ∨
  (i = 5 ∧ ts = [11,38]) ∨
  (i = 5 ∧ ts = [11,44]) ∨
  (i = 5 ∧ ts = [11,50]) ∨
  (i = 5 ∧ ts = [11,56]) ∨
  (i = 5 ∧ ts = [13,38]) ∨
  (i = 5 ∧ ts = [13,42]) ∨
  (i = 5 ∧ ts = [13,52]) ∨
  (i = 5 ∧ ts = [13,56]) ∨
  (i = 5 ∧ ts = [19,38]) ∨
  (i = 5 ∧ ts = [19,42]) ∨
  (i = 5 ∧ ts = [19,52]) ∨
  (i = 5 ∧ ts = [19,56]) ∨
  (i = 5 ∧ ts = [21,38]) ∨
  (i = 5 ∧ ts = [21,44]) ∨
  (i = 5 ∧ ts = [21,50]) ∨
  (i = 5 ∧ ts = [21,56]) ∨
  (i = 5 ∧ ts = [25,42]) ∨
  (i = 5 ∧ ts = [25,44]) ∨
  (i = 5 ∧ ts = [25,50]) ∨
  (i = 5 ∧ ts = [25,52])

theorem Cnt.LongPairs10.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs10 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long3_7_26_4_35_52
  · exact cover3_00_long3_7_26_4_35_56
  · exact cover3_00_long3_7_26_4_37_50
  · exact cover3_00_long3_7_26_4_37_56
  · exact cover3_00_long3_7_26_4_41_50
  · exact cover3_00_long3_7_26_4_41_52
  · exact cover3_00_long3_7_26_5_7_42
  · exact cover3_00_long3_7_26_5_7_44
  · exact cover3_00_long3_7_26_5_7_50
  · exact cover3_00_long3_7_26_5_7_52
  · exact cover3_00_long3_7_26_5_11_38
  · exact cover3_00_long3_7_26_5_11_44
  · exact cover3_00_long3_7_26_5_11_50
  · exact cover3_00_long3_7_26_5_11_56
  · exact cover3_00_long3_7_26_5_13_38
  · exact cover3_00_long3_7_26_5_13_42
  · exact cover3_00_long3_7_26_5_13_52
  · exact cover3_00_long3_7_26_5_13_56
  · exact cover3_00_long3_7_26_5_19_38
  · exact cover3_00_long3_7_26_5_19_42
  · exact cover3_00_long3_7_26_5_19_52
  · exact cover3_00_long3_7_26_5_19_56
  · exact cover3_00_long3_7_26_5_21_38
  · exact cover3_00_long3_7_26_5_21_44
  · exact cover3_00_long3_7_26_5_21_50
  · exact cover3_00_long3_7_26_5_21_56
  · exact cover3_00_long3_7_26_5_25_42
  · exact cover3_00_long3_7_26_5_25_44
  · exact cover3_00_long3_7_26_5_25_50
  · exact cover3_00_long3_7_26_5_25_52

def Cnt.LongPairs11 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 1 ∧ ts = [13,21]) ∨
  (i = 1 ∧ ts = [13,25]) ∨
  (i = 1 ∧ ts = [13,37]) ∨
  (i = 1 ∧ ts = [13,41]) ∨
  (i = 1 ∧ ts = [21,25]) ∨
  (i = 1 ∧ ts = [21,37]) ∨
  (i = 1 ∧ ts = [21,49]) ∨
  (i = 1 ∧ ts = [25,41]) ∨
  (i = 1 ∧ ts = [25,49]) ∨
  (i = 1 ∧ ts = [37,41]) ∨
  (i = 1 ∧ ts = [37,49]) ∨
  (i = 1 ∧ ts = [41,49]) ∨
  (i = 2 ∧ ts = [11,19]) ∨
  (i = 2 ∧ ts = [11,25]) ∨
  (i = 2 ∧ ts = [11,35]) ∨
  (i = 2 ∧ ts = [11,41]) ∨
  (i = 2 ∧ ts = [19,25]) ∨
  (i = 2 ∧ ts = [19,35]) ∨
  (i = 2 ∧ ts = [19,49]) ∨
  (i = 2 ∧ ts = [25,41]) ∨
  (i = 2 ∧ ts = [25,49]) ∨
  (i = 2 ∧ ts = [35,41]) ∨
  (i = 2 ∧ ts = [35,49]) ∨
  (i = 2 ∧ ts = [41,49]) ∨
  (i = 3 ∧ ts = [7,19]) ∨
  (i = 3 ∧ ts = [7,21]) ∨
  (i = 3 ∧ ts = [7,35]) ∨
  (i = 3 ∧ ts = [7,37]) ∨
  (i = 3 ∧ ts = [19,21]) ∨
  (i = 3 ∧ ts = [19,35])

theorem Cnt.LongPairs11.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs11 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long4_7_11_1_13_21
  · exact cover3_00_long4_7_11_1_13_25
  · exact cover3_00_long4_7_11_1_13_37
  · exact cover3_00_long4_7_11_1_13_41
  · exact cover3_00_long4_7_11_1_21_25
  · exact cover3_00_long4_7_11_1_21_37
  · exact cover3_00_long4_7_11_1_21_49
  · exact cover3_00_long4_7_11_1_25_41
  · exact cover3_00_long4_7_11_1_25_49
  · exact cover3_00_long4_7_11_1_37_41
  · exact cover3_00_long4_7_11_1_37_49
  · exact cover3_00_long4_7_11_1_41_49
  · exact cover3_00_long4_7_11_2_11_19
  · exact cover3_00_long4_7_11_2_11_25
  · exact cover3_00_long4_7_11_2_11_35
  · exact cover3_00_long4_7_11_2_11_41
  · exact cover3_00_long4_7_11_2_19_25
  · exact cover3_00_long4_7_11_2_19_35
  · exact cover3_00_long4_7_11_2_19_49
  · exact cover3_00_long4_7_11_2_25_41
  · exact cover3_00_long4_7_11_2_25_49
  · exact cover3_00_long4_7_11_2_35_41
  · exact cover3_00_long4_7_11_2_35_49
  · exact cover3_00_long4_7_11_2_41_49
  · exact cover3_00_long4_7_11_3_7_19
  · exact cover3_00_long4_7_11_3_7_21
  · exact cover3_00_long4_7_11_3_7_35
  · exact cover3_00_long4_7_11_3_7_37
  · exact cover3_00_long4_7_11_3_19_21
  · exact cover3_00_long4_7_11_3_19_35

def Cnt.LongPairs12 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 3 ∧ ts = [19,49]) ∨
  (i = 3 ∧ ts = [21,37]) ∨
  (i = 3 ∧ ts = [21,49]) ∨
  (i = 3 ∧ ts = [35,37]) ∨
  (i = 3 ∧ ts = [35,49]) ∨
  (i = 3 ∧ ts = [37,49]) ∨
  (i = 4 ∧ ts = [7,11]) ∨
  (i = 4 ∧ ts = [7,13]) ∨
  (i = 4 ∧ ts = [7,35]) ∨
  (i = 4 ∧ ts = [7,37]) ∨
  (i = 4 ∧ ts = [11,13]) ∨
  (i = 4 ∧ ts = [11,35]) ∨
  (i = 4 ∧ ts = [11,41]) ∨
  (i = 4 ∧ ts = [13,37]) ∨
  (i = 4 ∧ ts = [13,41]) ∨
  (i = 4 ∧ ts = [35,37]) ∨
  (i = 4 ∧ ts = [35,41]) ∨
  (i = 4 ∧ ts = [37,41]) ∨
  (i = 5 ∧ ts = [7,11]) ∨
  (i = 5 ∧ ts = [7,13]) ∨
  (i = 5 ∧ ts = [7,19]) ∨
  (i = 5 ∧ ts = [7,21]) ∨
  (i = 5 ∧ ts = [11,13]) ∨
  (i = 5 ∧ ts = [11,19]) ∨
  (i = 5 ∧ ts = [11,25]) ∨
  (i = 5 ∧ ts = [13,21]) ∨
  (i = 5 ∧ ts = [13,25]) ∨
  (i = 5 ∧ ts = [19,21]) ∨
  (i = 5 ∧ ts = [19,25]) ∨
  (i = 5 ∧ ts = [21,25])

theorem Cnt.LongPairs12.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs12 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long4_7_11_3_19_49
  · exact cover3_00_long4_7_11_3_21_37
  · exact cover3_00_long4_7_11_3_21_49
  · exact cover3_00_long4_7_11_3_35_37
  · exact cover3_00_long4_7_11_3_35_49
  · exact cover3_00_long4_7_11_3_37_49
  · exact cover3_00_long4_7_11_4_7_11
  · exact cover3_00_long4_7_11_4_7_13
  · exact cover3_00_long4_7_11_4_7_35
  · exact cover3_00_long4_7_11_4_7_37
  · exact cover3_00_long4_7_11_4_11_13
  · exact cover3_00_long4_7_11_4_11_35
  · exact cover3_00_long4_7_11_4_11_41
  · exact cover3_00_long4_7_11_4_13_37
  · exact cover3_00_long4_7_11_4_13_41
  · exact cover3_00_long4_7_11_4_35_37
  · exact cover3_00_long4_7_11_4_35_41
  · exact cover3_00_long4_7_11_4_37_41
  · exact cover3_00_long4_7_11_5_7_11
  · exact cover3_00_long4_7_11_5_7_13
  · exact cover3_00_long4_7_11_5_7_19
  · exact cover3_00_long4_7_11_5_7_21
  · exact cover3_00_long4_7_11_5_11_13
  · exact cover3_00_long4_7_11_5_11_19
  · exact cover3_00_long4_7_11_5_11_25
  · exact cover3_00_long4_7_11_5_13_21
  · exact cover3_00_long4_7_11_5_13_25
  · exact cover3_00_long4_7_11_5_19_21
  · exact cover3_00_long4_7_11_5_19_25
  · exact cover3_00_long4_7_11_5_21_25

def Cnt.LongPairs13 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 1 ∧ ts = [13,28]) ∨
  (i = 1 ∧ ts = [13,44]) ∨
  (i = 1 ∧ ts = [21,28]) ∨
  (i = 1 ∧ ts = [21,52]) ∨
  (i = 1 ∧ ts = [25,28]) ∨
  (i = 1 ∧ ts = [25,56]) ∨
  (i = 1 ∧ ts = [37,44]) ∨
  (i = 1 ∧ ts = [37,52]) ∨
  (i = 1 ∧ ts = [41,44]) ∨
  (i = 1 ∧ ts = [41,56]) ∨
  (i = 1 ∧ ts = [49,52]) ∨
  (i = 1 ∧ ts = [49,56]) ∨
  (i = 2 ∧ ts = [11,26]) ∨
  (i = 2 ∧ ts = [11,42]) ∨
  (i = 2 ∧ ts = [19,26]) ∨
  (i = 2 ∧ ts = [19,50]) ∨
  (i = 2 ∧ ts = [25,26]) ∨
  (i = 2 ∧ ts = [25,56]) ∨
  (i = 2 ∧ ts = [35,42]) ∨
  (i = 2 ∧ ts = [35,50]) ∨
  (i = 2 ∧ ts = [41,42]) ∨
  (i = 2 ∧ ts = [41,56]) ∨
  (i = 2 ∧ ts = [49,50]) ∨
  (i = 2 ∧ ts = [49,56]) ∨
  (i = 3 ∧ ts = [7,22]) ∨
  (i = 3 ∧ ts = [7,38]) ∨
  (i = 3 ∧ ts = [19,22]) ∨
  (i = 3 ∧ ts = [19,50]) ∨
  (i = 3 ∧ ts = [21,22]) ∨
  (i = 3 ∧ ts = [21,52])

theorem Cnt.LongPairs13.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs13 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long4_7_14_1_13_28
  · exact cover3_00_long4_7_14_1_13_44
  · exact cover3_00_long4_7_14_1_21_28
  · exact cover3_00_long4_7_14_1_21_52
  · exact cover3_00_long4_7_14_1_25_28
  · exact cover3_00_long4_7_14_1_25_56
  · exact cover3_00_long4_7_14_1_37_44
  · exact cover3_00_long4_7_14_1_37_52
  · exact cover3_00_long4_7_14_1_41_44
  · exact cover3_00_long4_7_14_1_41_56
  · exact cover3_00_long4_7_14_1_49_52
  · exact cover3_00_long4_7_14_1_49_56
  · exact cover3_00_long4_7_14_2_11_26
  · exact cover3_00_long4_7_14_2_11_42
  · exact cover3_00_long4_7_14_2_19_26
  · exact cover3_00_long4_7_14_2_19_50
  · exact cover3_00_long4_7_14_2_25_26
  · exact cover3_00_long4_7_14_2_25_56
  · exact cover3_00_long4_7_14_2_35_42
  · exact cover3_00_long4_7_14_2_35_50
  · exact cover3_00_long4_7_14_2_41_42
  · exact cover3_00_long4_7_14_2_41_56
  · exact cover3_00_long4_7_14_2_49_50
  · exact cover3_00_long4_7_14_2_49_56
  · exact cover3_00_long4_7_14_3_7_22
  · exact cover3_00_long4_7_14_3_7_38
  · exact cover3_00_long4_7_14_3_19_22
  · exact cover3_00_long4_7_14_3_19_50
  · exact cover3_00_long4_7_14_3_21_22
  · exact cover3_00_long4_7_14_3_21_52

def Cnt.LongPairs14 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 3 ∧ ts = [35,38]) ∨
  (i = 3 ∧ ts = [35,50]) ∨
  (i = 3 ∧ ts = [37,38]) ∨
  (i = 3 ∧ ts = [37,52]) ∨
  (i = 3 ∧ ts = [49,50]) ∨
  (i = 3 ∧ ts = [49,52]) ∨
  (i = 4 ∧ ts = [7,14]) ∨
  (i = 4 ∧ ts = [7,38]) ∨
  (i = 4 ∧ ts = [11,14]) ∨
  (i = 4 ∧ ts = [11,42]) ∨
  (i = 4 ∧ ts = [13,14]) ∨
  (i = 4 ∧ ts = [13,44]) ∨
  (i = 4 ∧ ts = [35,38]) ∨
  (i = 4 ∧ ts = [35,42]) ∨
  (i = 4 ∧ ts = [37,38]) ∨
  (i = 4 ∧ ts = [37,44]) ∨
  (i = 4 ∧ ts = [41,42]) ∨
  (i = 4 ∧ ts = [41,44]) ∨
  (i = 5 ∧ ts = [7,14]) ∨
  (i = 5 ∧ ts = [7,22]) ∨
  (i = 5 ∧ ts = [11,14]) ∨
  (i = 5 ∧ ts = [11,26]) ∨
  (i = 5 ∧ ts = [13,14]) ∨
  (i = 5 ∧ ts = [13,28]) ∨
  (i = 5 ∧ ts = [19,22]) ∨
  (i = 5 ∧ ts = [19,26]) ∨
  (i = 5 ∧ ts = [21,22]) ∨
  (i = 5 ∧ ts = [21,28]) ∨
  (i = 5 ∧ ts = [25,26]) ∨
  (i = 5 ∧ ts = [25,28])

theorem Cnt.LongPairs14.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs14 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long4_7_14_3_35_38
  · exact cover3_00_long4_7_14_3_35_50
  · exact cover3_00_long4_7_14_3_37_38
  · exact cover3_00_long4_7_14_3_37_52
  · exact cover3_00_long4_7_14_3_49_50
  · exact cover3_00_long4_7_14_3_49_52
  · exact cover3_00_long4_7_14_4_7_14
  · exact cover3_00_long4_7_14_4_7_38
  · exact cover3_00_long4_7_14_4_11_14
  · exact cover3_00_long4_7_14_4_11_42
  · exact cover3_00_long4_7_14_4_13_14
  · exact cover3_00_long4_7_14_4_13_44
  · exact cover3_00_long4_7_14_4_35_38
  · exact cover3_00_long4_7_14_4_35_42
  · exact cover3_00_long4_7_14_4_37_38
  · exact cover3_00_long4_7_14_4_37_44
  · exact cover3_00_long4_7_14_4_41_42
  · exact cover3_00_long4_7_14_4_41_44
  · exact cover3_00_long4_7_14_5_7_14
  · exact cover3_00_long4_7_14_5_7_22
  · exact cover3_00_long4_7_14_5_11_14
  · exact cover3_00_long4_7_14_5_11_26
  · exact cover3_00_long4_7_14_5_13_14
  · exact cover3_00_long4_7_14_5_13_28
  · exact cover3_00_long4_7_14_5_19_22
  · exact cover3_00_long4_7_14_5_19_26
  · exact cover3_00_long4_7_14_5_21_22
  · exact cover3_00_long4_7_14_5_21_28
  · exact cover3_00_long4_7_14_5_25_26
  · exact cover3_00_long4_7_14_5_25_28

def Cnt.LongPairs15 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 1 ∧ ts = [28,44]) ∨
  (i = 1 ∧ ts = [28,52]) ∨
  (i = 1 ∧ ts = [28,56]) ∨
  (i = 1 ∧ ts = [44,52]) ∨
  (i = 1 ∧ ts = [44,56]) ∨
  (i = 1 ∧ ts = [52,56]) ∨
  (i = 2 ∧ ts = [26,42]) ∨
  (i = 2 ∧ ts = [26,50]) ∨
  (i = 2 ∧ ts = [26,56]) ∨
  (i = 2 ∧ ts = [42,50]) ∨
  (i = 2 ∧ ts = [42,56]) ∨
  (i = 2 ∧ ts = [50,56]) ∨
  (i = 3 ∧ ts = [22,38]) ∨
  (i = 3 ∧ ts = [22,50]) ∨
  (i = 3 ∧ ts = [22,52]) ∨
  (i = 3 ∧ ts = [38,50]) ∨
  (i = 3 ∧ ts = [38,52]) ∨
  (i = 3 ∧ ts = [50,52]) ∨
  (i = 4 ∧ ts = [14,38]) ∨
  (i = 4 ∧ ts = [14,42]) ∨
  (i = 4 ∧ ts = [14,44]) ∨
  (i = 4 ∧ ts = [38,42]) ∨
  (i = 4 ∧ ts = [38,44]) ∨
  (i = 4 ∧ ts = [42,44]) ∨
  (i = 5 ∧ ts = [14,22]) ∨
  (i = 5 ∧ ts = [14,26]) ∨
  (i = 5 ∧ ts = [14,28]) ∨
  (i = 5 ∧ ts = [22,26]) ∨
  (i = 5 ∧ ts = [22,28]) ∨
  (i = 5 ∧ ts = [26,28])

theorem Cnt.LongPairs15.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs15 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long5_14_22_1_28_44
  · exact cover3_00_long5_14_22_1_28_52
  · exact cover3_00_long5_14_22_1_28_56
  · exact cover3_00_long5_14_22_1_44_52
  · exact cover3_00_long5_14_22_1_44_56
  · exact cover3_00_long5_14_22_1_52_56
  · exact cover3_00_long5_14_22_2_26_42
  · exact cover3_00_long5_14_22_2_26_50
  · exact cover3_00_long5_14_22_2_26_56
  · exact cover3_00_long5_14_22_2_42_50
  · exact cover3_00_long5_14_22_2_42_56
  · exact cover3_00_long5_14_22_2_50_56
  · exact cover3_00_long5_14_22_3_22_38
  · exact cover3_00_long5_14_22_3_22_50
  · exact cover3_00_long5_14_22_3_22_52
  · exact cover3_00_long5_14_22_3_38_50
  · exact cover3_00_long5_14_22_3_38_52
  · exact cover3_00_long5_14_22_3_50_52
  · exact cover3_00_long5_14_22_4_14_38
  · exact cover3_00_long5_14_22_4_14_42
  · exact cover3_00_long5_14_22_4_14_44
  · exact cover3_00_long5_14_22_4_38_42
  · exact cover3_00_long5_14_22_4_38_44
  · exact cover3_00_long5_14_22_4_42_44
  · exact cover3_00_long5_14_22_5_14_22
  · exact cover3_00_long5_14_22_5_14_26
  · exact cover3_00_long5_14_22_5_14_28
  · exact cover3_00_long5_14_22_5_22_26
  · exact cover3_00_long5_14_22_5_22_28
  · exact cover3_00_long5_14_22_5_26_28

def Cnt.LongPairs16 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 1 ∧ ts = [13,52]) ∨
  (i = 1 ∧ ts = [13,56]) ∨
  (i = 1 ∧ ts = [21,44]) ∨
  (i = 1 ∧ ts = [21,56]) ∨
  (i = 1 ∧ ts = [25,44]) ∨
  (i = 1 ∧ ts = [25,52]) ∨
  (i = 1 ∧ ts = [28,37]) ∨
  (i = 1 ∧ ts = [28,41]) ∨
  (i = 1 ∧ ts = [28,49]) ∨
  (i = 1 ∧ ts = [37,56]) ∨
  (i = 1 ∧ ts = [41,52]) ∨
  (i = 1 ∧ ts = [44,49]) ∨
  (i = 2 ∧ ts = [11,50]) ∨
  (i = 2 ∧ ts = [11,56]) ∨
  (i = 2 ∧ ts = [19,42]) ∨
  (i = 2 ∧ ts = [19,56]) ∨
  (i = 2 ∧ ts = [25,42]) ∨
  (i = 2 ∧ ts = [25,50]) ∨
  (i = 2 ∧ ts = [26,35]) ∨
  (i = 2 ∧ ts = [26,41]) ∨
  (i = 2 ∧ ts = [26,49]) ∨
  (i = 2 ∧ ts = [35,56]) ∨
  (i = 2 ∧ ts = [41,50]) ∨
  (i = 2 ∧ ts = [42,49]) ∨
  (i = 3 ∧ ts = [7,50]) ∨
  (i = 3 ∧ ts = [7,52]) ∨
  (i = 3 ∧ ts = [19,38]) ∨
  (i = 3 ∧ ts = [19,52]) ∨
  (i = 3 ∧ ts = [21,38]) ∨
  (i = 3 ∧ ts = [21,50])

theorem Cnt.LongPairs16.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs16 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long5_7_26_1_13_52
  · exact cover3_00_long5_7_26_1_13_56
  · exact cover3_00_long5_7_26_1_21_44
  · exact cover3_00_long5_7_26_1_21_56
  · exact cover3_00_long5_7_26_1_25_44
  · exact cover3_00_long5_7_26_1_25_52
  · exact cover3_00_long5_7_26_1_28_37
  · exact cover3_00_long5_7_26_1_28_41
  · exact cover3_00_long5_7_26_1_28_49
  · exact cover3_00_long5_7_26_1_37_56
  · exact cover3_00_long5_7_26_1_41_52
  · exact cover3_00_long5_7_26_1_44_49
  · exact cover3_00_long5_7_26_2_11_50
  · exact cover3_00_long5_7_26_2_11_56
  · exact cover3_00_long5_7_26_2_19_42
  · exact cover3_00_long5_7_26_2_19_56
  · exact cover3_00_long5_7_26_2_25_42
  · exact cover3_00_long5_7_26_2_25_50
  · exact cover3_00_long5_7_26_2_26_35
  · exact cover3_00_long5_7_26_2_26_41
  · exact cover3_00_long5_7_26_2_26_49
  · exact cover3_00_long5_7_26_2_35_56
  · exact cover3_00_long5_7_26_2_41_50
  · exact cover3_00_long5_7_26_2_42_49
  · exact cover3_00_long5_7_26_3_7_50
  · exact cover3_00_long5_7_26_3_7_52
  · exact cover3_00_long5_7_26_3_19_38
  · exact cover3_00_long5_7_26_3_19_52
  · exact cover3_00_long5_7_26_3_21_38
  · exact cover3_00_long5_7_26_3_21_50

def Cnt.LongPairs17 (i : Fin 6) (ts : List ℕ) : Prop :=
  (i = 3 ∧ ts = [22,35]) ∨
  (i = 3 ∧ ts = [22,37]) ∨
  (i = 3 ∧ ts = [22,49]) ∨
  (i = 3 ∧ ts = [35,52]) ∨
  (i = 3 ∧ ts = [37,50]) ∨
  (i = 3 ∧ ts = [38,49]) ∨
  (i = 4 ∧ ts = [7,42]) ∨
  (i = 4 ∧ ts = [7,44]) ∨
  (i = 4 ∧ ts = [11,38]) ∨
  (i = 4 ∧ ts = [11,44]) ∨
  (i = 4 ∧ ts = [13,38]) ∨
  (i = 4 ∧ ts = [13,42]) ∨
  (i = 4 ∧ ts = [14,35]) ∨
  (i = 4 ∧ ts = [14,37]) ∨
  (i = 4 ∧ ts = [14,41]) ∨
  (i = 4 ∧ ts = [35,44]) ∨
  (i = 4 ∧ ts = [37,42]) ∨
  (i = 4 ∧ ts = [38,41]) ∨
  (i = 5 ∧ ts = [7,26]) ∨
  (i = 5 ∧ ts = [7,28]) ∨
  (i = 5 ∧ ts = [11,22]) ∨
  (i = 5 ∧ ts = [11,28]) ∨
  (i = 5 ∧ ts = [13,22]) ∨
  (i = 5 ∧ ts = [13,26]) ∨
  (i = 5 ∧ ts = [14,19]) ∨
  (i = 5 ∧ ts = [14,21]) ∨
  (i = 5 ∧ ts = [14,25]) ∨
  (i = 5 ∧ ts = [19,28]) ∨
  (i = 5 ∧ ts = [21,26]) ∨
  (i = 5 ∧ ts = [22,25])

theorem Cnt.LongPairs17.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs17 i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover3_00_long5_7_26_3_22_35
  · exact cover3_00_long5_7_26_3_22_37
  · exact cover3_00_long5_7_26_3_22_49
  · exact cover3_00_long5_7_26_3_35_52
  · exact cover3_00_long5_7_26_3_37_50
  · exact cover3_00_long5_7_26_3_38_49
  · exact cover3_00_long5_7_26_4_7_42
  · exact cover3_00_long5_7_26_4_7_44
  · exact cover3_00_long5_7_26_4_11_38
  · exact cover3_00_long5_7_26_4_11_44
  · exact cover3_00_long5_7_26_4_13_38
  · exact cover3_00_long5_7_26_4_13_42
  · exact cover3_00_long5_7_26_4_14_35
  · exact cover3_00_long5_7_26_4_14_37
  · exact cover3_00_long5_7_26_4_14_41
  · exact cover3_00_long5_7_26_4_35_44
  · exact cover3_00_long5_7_26_4_37_42
  · exact cover3_00_long5_7_26_4_38_41
  · exact cover3_00_long5_7_26_5_7_26
  · exact cover3_00_long5_7_26_5_7_28
  · exact cover3_00_long5_7_26_5_11_22
  · exact cover3_00_long5_7_26_5_11_28
  · exact cover3_00_long5_7_26_5_13_22
  · exact cover3_00_long5_7_26_5_13_26
  · exact cover3_00_long5_7_26_5_14_19
  · exact cover3_00_long5_7_26_5_14_21
  · exact cover3_00_long5_7_26_5_14_25
  · exact cover3_00_long5_7_26_5_19_28
  · exact cover3_00_long5_7_26_5_21_26
  · exact cover3_00_long5_7_26_5_22_25

/-- Increasing pairs at 433333 with the specified long mark. -/
def Cnt.LongPairs (i : Fin 6) (ts : List ℕ) : Prop :=
  Cnt.LongPairs0 i ts ∨
  Cnt.LongPairs1 i ts ∨
  Cnt.LongPairs2 i ts ∨
  Cnt.LongPairs3 i ts ∨
  Cnt.LongPairs4 i ts ∨
  Cnt.LongPairs5 i ts ∨
  Cnt.LongPairs6 i ts ∨
  Cnt.LongPairs7 i ts ∨
  Cnt.LongPairs8 i ts ∨
  Cnt.LongPairs9 i ts ∨
  Cnt.LongPairs10 i ts ∨
  Cnt.LongPairs11 i ts ∨
  Cnt.LongPairs12 i ts ∨
  Cnt.LongPairs13 i ts ∨
  Cnt.LongPairs14 i ts ∨
  Cnt.LongPairs15 i ts ∨
  Cnt.LongPairs16 i ts ∨
  Cnt.LongPairs17 i ts

theorem Cnt.LongPairs.group {i : Fin 6} {ts : List ℕ} (h : Cnt.LongPairs i ts) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> exact h.group

/-- Omit the newly covered orbits at both private-size vectors. -/
theorem Cnt.remaining_of_long_pairs
    (h : ∀ v ∈ Vec.sorted 19, ∀ i ts, Cnt.ExcessTwo ts → ts.Pairwise (· ≤ ·) →
      ¬ Cnt.Checked37 v ts → ¬ (v = [4,4,3,3,3,2] ∧ Cnt.ThreeOrbits ts) →
      ¬ (v = [4,3,3,3,3,3] ∧ Cnt.LongPairs i ts) →
      Cnt.Group 262 7 (Cnt.seven i) v ts) : Cnt.Remaining37 := by
  apply Cnt.OrderedRemaining37.remaining
  intro v hv i ts he hp hn
  by_cases hc : v = [4,4,3,3,3,2] ∧ Cnt.ThreeOrbits ts
  · obtain ⟨rfl, ht⟩ := hc
    exact ht.group i
  by_cases hl : v = [4,3,3,3,3,3] ∧ Cnt.LongPairs i ts
  · obtain ⟨rfl, ht⟩ := hl
    exact ht.group
  exact h v hv i ts he hp hn hc hl

end Erdos151
