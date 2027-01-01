import MathProofs.Erdos151.RamseySevenMiddle
import MathProofs.Erdos151.RamseyCover131T3V00Final0Pair14And50
import MathProofs.Erdos151.RamseyCover131T3V00Final0Pair7And11
import MathProofs.Erdos151.RamseyCover131T3V00Final0Pair7And25
import MathProofs.Erdos151.RamseyCover131T3V00Final0Pair7And26
import MathProofs.Erdos151.RamseyCover131T3V00Final0Pair7And56
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair13And49
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair13And50
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair14And22
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair14And50
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair14And52
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair7And11
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair7And14
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair7And25
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair7And26
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair7And28
import MathProofs.Erdos151.RamseyCover131T3V00Final1Pair7And56

namespace Erdos151

theorem Cnt.TopPairs.group333 (hcase : Cnt.ContactCases) {ts : List ℕ} (h : Cnt.TopPairs ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_00_final0_7_11_0_11_19 hcase
    · exact cover3_00_final1_7_11_1_11_19 hcase
    · exact cover3_00_long4_7_11_2_11_19
    · exact cover3_00_long2_7_11_3_11_19
    · exact cover3_00_long2_7_11_4_11_19
    · exact cover3_00_long4_7_11_5_11_19
  · fin_cases i
    · exact cover3_00_final0_7_11_0_11_25 hcase
    · exact cover3_00_long2_7_11_1_11_25
    · exact cover3_00_long4_7_11_2_11_25
    · exact cover3_00_final1_7_11_3_11_25 hcase
    · exact cover3_00_long2_7_11_4_11_25
    · exact cover3_00_long4_7_11_5_11_25
  · fin_cases i
    · exact cover3_00_long0_7_14_0_11_26
    · exact cover3_00_final1_7_14_1_11_26 hcase
    · exact cover3_00_long4_7_14_2_11_26
    · exact cover3_00_final1_7_14_3_11_26 hcase
    · exact cover3_00_long3_7_14_4_11_26
    · exact cover3_00_long4_7_14_5_11_26
  · fin_cases i
    · exact cover3_00_final0_7_25_0_11_49 hcase
    · exact cover3_00_final1_7_25_1_11_49 hcase
    · exact cover3_00_final1_13_49_2_11_49 hcase
    · exact cover3_00_final1_7_25_3_11_49 hcase
    · exact cover3_00_final1_7_25_4_11_49 hcase
    · exact cover3_00_final1_7_25_5_11_49 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_11_50 hcase
    · exact cover3_00_final1_7_26_1_11_50 hcase
    · exact cover3_00_long5_7_26_2_11_50
    · exact cover3_00_final1_7_28_3_11_50 hcase
    · exact cover3_00_long3_7_26_4_11_50
    · exact cover3_00_long3_7_26_5_11_50
  · fin_cases i
    · exact cover3_00_final0_7_26_0_11_56 hcase
    · exact cover3_00_final1_7_28_1_11_56 hcase
    · exact cover3_00_long5_7_26_2_11_56
    · exact cover3_00_final1_7_26_3_11_56 hcase
    · exact cover3_00_long3_7_26_4_11_56
    · exact cover3_00_long3_7_26_5_11_56
  · fin_cases i
    · exact cover3_00_final0_7_11_0_13_21 hcase
    · exact cover3_00_long4_7_11_1_13_21
    · exact cover3_00_final1_7_11_2_13_21 hcase
    · exact cover3_00_long2_7_11_3_13_21
    · exact cover3_00_long2_7_11_4_13_21
    · exact cover3_00_long4_7_11_5_13_21
  · fin_cases i
    · exact cover3_00_final0_7_11_0_13_25 hcase
    · exact cover3_00_long4_7_11_1_13_25
    · exact cover3_00_long2_7_11_2_13_25
    · exact cover3_00_final1_7_11_3_13_25 hcase
    · exact cover3_00_long2_7_11_4_13_25
    · exact cover3_00_long4_7_11_5_13_25
  · fin_cases i
    · exact cover3_00_long0_7_14_0_13_28
    · exact cover3_00_long4_7_14_1_13_28
    · exact cover3_00_final1_7_14_2_13_28 hcase
    · exact cover3_00_final1_7_14_3_13_28 hcase
    · exact cover3_00_long3_7_14_4_13_28
    · exact cover3_00_long4_7_14_5_13_28
  · fin_cases i
    · exact cover3_00_final0_7_25_0_13_49 hcase
    · exact cover3_00_final1_13_49_1_13_49 hcase
    · exact cover3_00_final1_7_25_2_13_49 hcase
    · exact cover3_00_final1_7_25_3_13_49 hcase
    · exact cover3_00_final1_7_25_4_13_49 hcase
    · exact cover3_00_final1_7_25_5_13_49 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_13_52 hcase
    · exact cover3_00_long5_7_26_1_13_52
    · exact cover3_00_final1_7_26_2_13_52 hcase
    · exact cover3_00_final1_7_28_3_13_52 hcase
    · exact cover3_00_long3_7_26_4_13_52
    · exact cover3_00_long3_7_26_5_13_52
  · fin_cases i
    · exact cover3_00_final0_7_26_0_13_56 hcase
    · exact cover3_00_long5_7_26_1_13_56
    · exact cover3_00_final1_7_28_2_13_56 hcase
    · exact cover3_00_final1_7_26_3_13_56 hcase
    · exact cover3_00_long3_7_26_4_13_56
    · exact cover3_00_long3_7_26_5_13_56
  · fin_cases i
    · exact cover3_00_long0_14_22_0_14_22
    · exact cover3_00_final1_14_22_1_14_22 hcase
    · exact cover3_00_final1_14_22_2_14_22 hcase
    · exact cover3_00_long3_14_22_3_14_22
    · exact cover3_00_long3_14_22_4_14_22
    · exact cover3_00_long5_14_22_5_14_22
  · fin_cases i
    · exact cover3_00_long0_14_22_0_14_26
    · exact cover3_00_final1_14_22_1_14_26 hcase
    · exact cover3_00_long3_14_22_2_14_26
    · exact cover3_00_final1_14_22_3_14_26 hcase
    · exact cover3_00_long3_14_22_4_14_26
    · exact cover3_00_long5_14_22_5_14_26
  · fin_cases i
    · exact cover3_00_long0_14_22_0_14_28
    · exact cover3_00_long3_14_22_1_14_28
    · exact cover3_00_final1_14_22_2_14_28 hcase
    · exact cover3_00_final1_14_22_3_14_28 hcase
    · exact cover3_00_long3_14_22_4_14_28
    · exact cover3_00_long5_14_22_5_14_28
  · fin_cases i
    · exact cover3_00_final0_14_50_0_14_50 hcase
    · exact cover3_00_final1_14_50_1_14_50 hcase
    · exact cover3_00_final1_14_52_2_14_50 hcase
    · exact cover3_00_final1_14_52_3_14_50 hcase
    · exact cover3_00_final1_14_52_4_14_50 hcase
    · exact cover3_00_final1_14_52_5_14_50 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_14_52 hcase
    · exact cover3_00_final1_14_52_1_14_52 hcase
    · exact cover3_00_final1_14_50_2_14_52 hcase
    · exact cover3_00_final1_14_52_3_14_52 hcase
    · exact cover3_00_final1_14_52_4_14_52 hcase
    · exact cover3_00_final1_14_52_5_14_52 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_14_56 hcase
    · exact cover3_00_final1_14_52_1_14_56 hcase
    · exact cover3_00_final1_14_52_2_14_56 hcase
    · exact cover3_00_final1_14_50_3_14_56 hcase
    · exact cover3_00_final1_14_52_4_14_56 hcase
    · exact cover3_00_final1_14_52_5_14_56 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_11_52 hcase
    · exact cover3_00_final1_7_56_1_11_52 hcase
    · exact cover3_00_final1_13_50_2_11_52 hcase
    · exact cover3_00_final1_7_56_3_11_52 hcase
    · exact cover3_00_final1_13_50_4_11_52 hcase
    · exact cover3_00_final1_13_50_5_11_52 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_13_50 hcase
    · exact cover3_00_final1_13_50_1_13_50 hcase
    · exact cover3_00_final1_7_56_2_13_50 hcase
    · exact cover3_00_final1_7_56_3_13_50 hcase
    · exact cover3_00_final1_13_50_4_13_50 hcase
    · exact cover3_00_final1_13_50_5_13_50 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_14_49 hcase
    · exact cover3_00_final1_13_50_1_14_49 hcase
    · exact cover3_00_final1_13_50_2_14_49 hcase
    · exact cover3_00_final1_13_50_3_14_49 hcase
    · exact cover3_00_final1_7_56_4_14_49 hcase
    · exact cover3_00_final1_7_56_5_14_49 hcase
  · fin_cases i
    · exact cover3_00_final0_7_11_0_11_13 hcase
    · exact cover3_00_long2_7_11_1_11_13
    · exact cover3_00_long2_7_11_2_11_13
    · exact cover3_00_final1_7_11_3_11_13 hcase
    · exact cover3_00_long4_7_11_4_11_13
    · exact cover3_00_long4_7_11_5_11_13
  · fin_cases i
    · exact cover3_00_long0_7_14_0_11_14
    · exact cover3_00_final1_7_14_1_11_14 hcase
    · exact cover3_00_long3_7_14_2_11_14
    · exact cover3_00_final1_7_14_3_11_14 hcase
    · exact cover3_00_long4_7_14_4_11_14
    · exact cover3_00_long4_7_14_5_11_14
  · fin_cases i
    · exact cover3_00_long0_7_14_0_13_14
    · exact cover3_00_long3_7_14_1_13_14
    · exact cover3_00_final1_7_14_2_13_14 hcase
    · exact cover3_00_final1_7_14_3_13_14 hcase
    · exact cover3_00_long4_7_14_4_13_14
    · exact cover3_00_long4_7_14_5_13_14
  · fin_cases i
    · exact cover3_00_final0_7_11_0_11_35 hcase
    · exact cover3_00_final1_7_11_1_11_35 hcase
    · exact cover3_00_long4_7_11_2_11_35
    · exact cover3_00_long2_7_11_3_11_35
    · exact cover3_00_long4_7_11_4_11_35
    · exact cover3_00_long2_7_11_5_11_35
  · fin_cases i
    · exact cover3_00_final0_7_11_0_11_41 hcase
    · exact cover3_00_long2_7_11_1_11_41
    · exact cover3_00_long4_7_11_2_11_41
    · exact cover3_00_final1_7_11_3_11_41 hcase
    · exact cover3_00_long4_7_11_4_11_41
    · exact cover3_00_long2_7_11_5_11_41
  · fin_cases i
    · exact cover3_00_long0_7_14_0_11_42
    · exact cover3_00_final1_7_14_1_11_42 hcase
    · exact cover3_00_long4_7_14_2_11_42
    · exact cover3_00_final1_7_14_3_11_42 hcase
    · exact cover3_00_long4_7_14_4_11_42
    · exact cover3_00_long3_7_14_5_11_42
  · fin_cases i
    · exact cover3_00_final0_7_11_0_13_37 hcase
    · exact cover3_00_long4_7_11_1_13_37
    · exact cover3_00_final1_7_11_2_13_37 hcase
    · exact cover3_00_long2_7_11_3_13_37
    · exact cover3_00_long4_7_11_4_13_37
    · exact cover3_00_long2_7_11_5_13_37
  · fin_cases i
    · exact cover3_00_final0_7_11_0_13_41 hcase
    · exact cover3_00_long4_7_11_1_13_41
    · exact cover3_00_long2_7_11_2_13_41
    · exact cover3_00_final1_7_11_3_13_41 hcase
    · exact cover3_00_long4_7_11_4_13_41
    · exact cover3_00_long2_7_11_5_13_41
  · fin_cases i
    · exact cover3_00_long0_7_14_0_13_44
    · exact cover3_00_long4_7_14_1_13_44
    · exact cover3_00_final1_7_14_2_13_44 hcase
    · exact cover3_00_final1_7_14_3_13_44 hcase
    · exact cover3_00_long4_7_14_4_13_44
    · exact cover3_00_long3_7_14_5_13_44
  · fin_cases i
    · exact cover3_00_long0_14_22_0_14_38
    · exact cover3_00_final1_14_22_1_14_38 hcase
    · exact cover3_00_final1_14_22_2_14_38 hcase
    · exact cover3_00_long3_14_22_3_14_38
    · exact cover3_00_long5_14_22_4_14_38
    · exact cover3_00_long3_14_22_5_14_38
  · fin_cases i
    · exact cover3_00_long0_14_22_0_14_42
    · exact cover3_00_final1_14_22_1_14_42 hcase
    · exact cover3_00_long3_14_22_2_14_42
    · exact cover3_00_final1_14_22_3_14_42 hcase
    · exact cover3_00_long5_14_22_4_14_42
    · exact cover3_00_long3_14_22_5_14_42
  · fin_cases i
    · exact cover3_00_long0_14_22_0_14_44
    · exact cover3_00_long3_14_22_1_14_44
    · exact cover3_00_final1_14_22_2_14_44 hcase
    · exact cover3_00_final1_14_22_3_14_44 hcase
    · exact cover3_00_long5_14_22_4_14_44
    · exact cover3_00_long3_14_22_5_14_44
  · fin_cases i
    · exact cover3_00_final0_7_25_0_11_37 hcase
    · exact cover3_00_final1_7_25_1_11_37 hcase
    · exact cover3_00_final1_7_25_2_11_37 hcase
    · exact cover3_00_final1_7_25_3_11_37 hcase
    · exact cover3_00_final1_13_49_4_11_37 hcase
    · exact cover3_00_final1_7_25_5_11_37 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_11_38 hcase
    · exact cover3_00_final1_7_26_1_11_38 hcase
    · exact cover3_00_long3_7_26_2_11_38
    · exact cover3_00_final1_7_28_3_11_38 hcase
    · exact cover3_00_long5_7_26_4_11_38
    · exact cover3_00_long3_7_26_5_11_38
  · fin_cases i
    · exact cover3_00_final0_7_26_0_11_44 hcase
    · exact cover3_00_final1_7_28_1_11_44 hcase
    · exact cover3_00_long3_7_26_2_11_44
    · exact cover3_00_final1_7_26_3_11_44 hcase
    · exact cover3_00_long5_7_26_4_11_44
    · exact cover3_00_long3_7_26_5_11_44
  · fin_cases i
    · exact cover3_00_final0_7_25_0_13_35 hcase
    · exact cover3_00_final1_7_25_1_13_35 hcase
    · exact cover3_00_final1_7_25_2_13_35 hcase
    · exact cover3_00_final1_7_25_3_13_35 hcase
    · exact cover3_00_final1_13_49_4_13_35 hcase
    · exact cover3_00_final1_7_25_5_13_35 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_13_38 hcase
    · exact cover3_00_long3_7_26_1_13_38
    · exact cover3_00_final1_7_26_2_13_38 hcase
    · exact cover3_00_final1_7_28_3_13_38 hcase
    · exact cover3_00_long5_7_26_4_13_38
    · exact cover3_00_long3_7_26_5_13_38
  · fin_cases i
    · exact cover3_00_final0_7_26_0_13_42 hcase
    · exact cover3_00_long3_7_26_1_13_42
    · exact cover3_00_final1_7_28_2_13_42 hcase
    · exact cover3_00_final1_7_26_3_13_42 hcase
    · exact cover3_00_long5_7_26_4_13_42
    · exact cover3_00_long3_7_26_5_13_42
  · fin_cases i
    · exact cover3_00_final0_7_26_0_14_35 hcase
    · exact cover3_00_final1_7_26_1_14_35 hcase
    · exact cover3_00_long3_7_26_2_14_35
    · exact cover3_00_long3_7_26_3_14_35
    · exact cover3_00_long5_7_26_4_14_35
    · exact cover3_00_final1_7_28_5_14_35 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_14_37 hcase
    · exact cover3_00_long3_7_26_1_14_37
    · exact cover3_00_final1_7_26_2_14_37 hcase
    · exact cover3_00_long3_7_26_3_14_37
    · exact cover3_00_long5_7_26_4_14_37
    · exact cover3_00_final1_7_28_5_14_37 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_14_41 hcase
    · exact cover3_00_long3_7_26_1_14_41
    · exact cover3_00_long3_7_26_2_14_41
    · exact cover3_00_final1_7_26_3_14_41 hcase
    · exact cover3_00_long5_7_26_4_14_41
    · exact cover3_00_final1_7_28_5_14_41 hcase
  · fin_cases i
    · exact cover3_00_final0_7_25_0_11_21 hcase
    · exact cover3_00_final1_7_25_1_11_21 hcase
    · exact cover3_00_final1_7_25_2_11_21 hcase
    · exact cover3_00_final1_7_25_3_11_21 hcase
    · exact cover3_00_final1_7_25_4_11_21 hcase
    · exact cover3_00_final1_13_49_5_11_21 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_11_22 hcase
    · exact cover3_00_final1_7_26_1_11_22 hcase
    · exact cover3_00_long3_7_26_2_11_22
    · exact cover3_00_final1_7_28_3_11_22 hcase
    · exact cover3_00_long3_7_26_4_11_22
    · exact cover3_00_long5_7_26_5_11_22
  · fin_cases i
    · exact cover3_00_final0_7_26_0_11_28 hcase
    · exact cover3_00_final1_7_28_1_11_28 hcase
    · exact cover3_00_long3_7_26_2_11_28
    · exact cover3_00_final1_7_26_3_11_28 hcase
    · exact cover3_00_long3_7_26_4_11_28
    · exact cover3_00_long5_7_26_5_11_28
  · fin_cases i
    · exact cover3_00_final0_7_25_0_13_19 hcase
    · exact cover3_00_final1_7_25_1_13_19 hcase
    · exact cover3_00_final1_7_25_2_13_19 hcase
    · exact cover3_00_final1_7_25_3_13_19 hcase
    · exact cover3_00_final1_7_25_4_13_19 hcase
    · exact cover3_00_final1_13_49_5_13_19 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_13_22 hcase
    · exact cover3_00_long3_7_26_1_13_22
    · exact cover3_00_final1_7_26_2_13_22 hcase
    · exact cover3_00_final1_7_28_3_13_22 hcase
    · exact cover3_00_long3_7_26_4_13_22
    · exact cover3_00_long5_7_26_5_13_22
  · fin_cases i
    · exact cover3_00_final0_7_26_0_13_26 hcase
    · exact cover3_00_long3_7_26_1_13_26
    · exact cover3_00_final1_7_28_2_13_26 hcase
    · exact cover3_00_final1_7_26_3_13_26 hcase
    · exact cover3_00_long3_7_26_4_13_26
    · exact cover3_00_long5_7_26_5_13_26
  · fin_cases i
    · exact cover3_00_final0_7_26_0_14_19 hcase
    · exact cover3_00_final1_7_26_1_14_19 hcase
    · exact cover3_00_long3_7_26_2_14_19
    · exact cover3_00_long3_7_26_3_14_19
    · exact cover3_00_final1_7_28_4_14_19 hcase
    · exact cover3_00_long5_7_26_5_14_19
  · fin_cases i
    · exact cover3_00_final0_7_26_0_14_21 hcase
    · exact cover3_00_long3_7_26_1_14_21
    · exact cover3_00_final1_7_26_2_14_21 hcase
    · exact cover3_00_long3_7_26_3_14_21
    · exact cover3_00_final1_7_28_4_14_21 hcase
    · exact cover3_00_long5_7_26_5_14_21
  · fin_cases i
    · exact cover3_00_final0_7_26_0_14_25 hcase
    · exact cover3_00_long3_7_26_1_14_25
    · exact cover3_00_long3_7_26_2_14_25
    · exact cover3_00_final1_7_26_3_14_25 hcase
    · exact cover3_00_final1_7_28_4_14_25 hcase
    · exact cover3_00_long5_7_26_5_14_25

theorem Cnt.LowerPairs0.group333 (hcase : Cnt.ContactCases) {ts : List ℕ} (h : Cnt.LowerPairs0 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_00_final0_7_11_0_19_21 hcase
    · exact cover3_00_long2_7_11_1_19_21
    · exact cover3_00_long2_7_11_2_19_21
    · exact cover3_00_long4_7_11_3_19_21
    · exact cover3_00_final1_7_11_4_19_21 hcase
    · exact cover3_00_long4_7_11_5_19_21
  · fin_cases i
    · exact cover3_00_long0_7_14_0_19_22
    · exact cover3_00_final1_7_14_1_19_22 hcase
    · exact cover3_00_long3_7_14_2_19_22
    · exact cover3_00_long4_7_14_3_19_22
    · exact cover3_00_final1_7_14_4_19_22 hcase
    · exact cover3_00_long4_7_14_5_19_22
  · fin_cases i
    · exact cover3_00_final0_7_11_0_19_25 hcase
    · exact cover3_00_long2_7_11_1_19_25
    · exact cover3_00_long4_7_11_2_19_25
    · exact cover3_00_long2_7_11_3_19_25
    · exact cover3_00_final1_7_11_4_19_25 hcase
    · exact cover3_00_long4_7_11_5_19_25
  · fin_cases i
    · exact cover3_00_long0_7_14_0_19_26
    · exact cover3_00_final1_7_14_1_19_26 hcase
    · exact cover3_00_long4_7_14_2_19_26
    · exact cover3_00_long3_7_14_3_19_26
    · exact cover3_00_final1_7_14_4_19_26 hcase
    · exact cover3_00_long4_7_14_5_19_26
  · fin_cases i
    · exact cover3_00_long0_7_14_0_21_22
    · exact cover3_00_long3_7_14_1_21_22
    · exact cover3_00_final1_7_14_2_21_22 hcase
    · exact cover3_00_long4_7_14_3_21_22
    · exact cover3_00_final1_7_14_4_21_22 hcase
    · exact cover3_00_long4_7_14_5_21_22
  · fin_cases i
    · exact cover3_00_final0_7_11_0_21_25 hcase
    · exact cover3_00_long4_7_11_1_21_25
    · exact cover3_00_long2_7_11_2_21_25
    · exact cover3_00_long2_7_11_3_21_25
    · exact cover3_00_final1_7_11_4_21_25 hcase
    · exact cover3_00_long4_7_11_5_21_25
  · fin_cases i
    · exact cover3_00_long0_7_14_0_21_28
    · exact cover3_00_long4_7_14_1_21_28
    · exact cover3_00_final1_7_14_2_21_28 hcase
    · exact cover3_00_long3_7_14_3_21_28
    · exact cover3_00_final1_7_14_4_21_28 hcase
    · exact cover3_00_long4_7_14_5_21_28
  · fin_cases i
    · exact cover3_00_long0_14_22_0_22_26
    · exact cover3_00_final1_14_22_1_22_26 hcase
    · exact cover3_00_long3_14_22_2_22_26
    · exact cover3_00_long3_14_22_3_22_26
    · exact cover3_00_final1_14_22_4_22_26 hcase
    · exact cover3_00_long5_14_22_5_22_26
  · fin_cases i
    · exact cover3_00_long0_14_22_0_22_28
    · exact cover3_00_long3_14_22_1_22_28
    · exact cover3_00_final1_14_22_2_22_28 hcase
    · exact cover3_00_long3_14_22_3_22_28
    · exact cover3_00_final1_14_22_4_22_28 hcase
    · exact cover3_00_long5_14_22_5_22_28
  · fin_cases i
    · exact cover3_00_long0_7_14_0_25_26
    · exact cover3_00_long3_7_14_1_25_26
    · exact cover3_00_long4_7_14_2_25_26
    · exact cover3_00_final1_7_14_3_25_26 hcase
    · exact cover3_00_final1_7_14_4_25_26 hcase
    · exact cover3_00_long4_7_14_5_25_26
  · fin_cases i
    · exact cover3_00_long0_7_14_0_25_28
    · exact cover3_00_long4_7_14_1_25_28
    · exact cover3_00_long3_7_14_2_25_28
    · exact cover3_00_final1_7_14_3_25_28 hcase
    · exact cover3_00_final1_7_14_4_25_28 hcase
    · exact cover3_00_long4_7_14_5_25_28
  · fin_cases i
    · exact cover3_00_long0_14_22_0_26_28
    · exact cover3_00_long3_14_22_1_26_28
    · exact cover3_00_long3_14_22_2_26_28
    · exact cover3_00_final1_14_22_3_26_28 hcase
    · exact cover3_00_final1_14_22_4_26_28 hcase
    · exact cover3_00_long5_14_22_5_26_28
  · fin_cases i
    · exact cover3_00_final0_7_26_0_19_28 hcase
    · exact cover3_00_final1_7_28_1_19_28 hcase
    · exact cover3_00_long3_7_26_2_19_28
    · exact cover3_00_long3_7_26_3_19_28
    · exact cover3_00_final1_7_26_4_19_28 hcase
    · exact cover3_00_long5_7_26_5_19_28
  · fin_cases i
    · exact cover3_00_final0_7_26_0_21_26 hcase
    · exact cover3_00_long3_7_26_1_21_26
    · exact cover3_00_final1_7_28_2_21_26 hcase
    · exact cover3_00_long3_7_26_3_21_26
    · exact cover3_00_final1_7_26_4_21_26 hcase
    · exact cover3_00_long5_7_26_5_21_26
  · fin_cases i
    · exact cover3_00_final0_7_26_0_22_25 hcase
    · exact cover3_00_long3_7_26_1_22_25
    · exact cover3_00_long3_7_26_2_22_25
    · exact cover3_00_final1_7_28_3_22_25 hcase
    · exact cover3_00_final1_7_26_4_22_25 hcase
    · exact cover3_00_long5_7_26_5_22_25
  · fin_cases i
    · exact cover3_00_final0_7_11_0_19_35 hcase
    · exact cover3_00_final1_7_11_1_19_35 hcase
    · exact cover3_00_long4_7_11_2_19_35
    · exact cover3_00_long4_7_11_3_19_35
    · exact cover3_00_long2_7_11_4_19_35
    · exact cover3_00_long2_7_11_5_19_35
  · fin_cases i
    · exact cover3_00_final0_7_11_0_21_37 hcase
    · exact cover3_00_long4_7_11_1_21_37
    · exact cover3_00_final1_7_11_2_21_37 hcase
    · exact cover3_00_long4_7_11_3_21_37
    · exact cover3_00_long2_7_11_4_21_37
    · exact cover3_00_long2_7_11_5_21_37
  · fin_cases i
    · exact cover3_00_long0_14_22_0_22_38
    · exact cover3_00_final1_14_22_1_22_38 hcase
    · exact cover3_00_final1_14_22_2_22_38 hcase
    · exact cover3_00_long5_14_22_3_22_38
    · exact cover3_00_long3_14_22_4_22_38
    · exact cover3_00_long3_14_22_5_22_38
  · fin_cases i
    · exact cover3_00_final0_7_11_0_25_41 hcase
    · exact cover3_00_long4_7_11_1_25_41
    · exact cover3_00_long4_7_11_2_25_41
    · exact cover3_00_final1_7_11_3_25_41 hcase
    · exact cover3_00_long2_7_11_4_25_41
    · exact cover3_00_long2_7_11_5_25_41
  · fin_cases i
    · exact cover3_00_long0_14_22_0_26_42
    · exact cover3_00_final1_14_22_1_26_42 hcase
    · exact cover3_00_long5_14_22_2_26_42
    · exact cover3_00_final1_14_22_3_26_42 hcase
    · exact cover3_00_long3_14_22_4_26_42
    · exact cover3_00_long3_14_22_5_26_42
  · fin_cases i
    · exact cover3_00_long0_14_22_0_28_44
    · exact cover3_00_long5_14_22_1_28_44
    · exact cover3_00_final1_14_22_2_28_44 hcase
    · exact cover3_00_final1_14_22_3_28_44 hcase
    · exact cover3_00_long3_14_22_4_28_44
    · exact cover3_00_long3_14_22_5_28_44
  · fin_cases i
    · exact cover3_00_final0_7_25_0_19_37 hcase
    · exact cover3_00_final1_7_25_1_19_37 hcase
    · exact cover3_00_final1_7_25_2_19_37 hcase
    · exact cover3_00_final1_13_49_3_19_37 hcase
    · exact cover3_00_final1_7_25_4_19_37 hcase
    · exact cover3_00_final1_7_25_5_19_37 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_19_38 hcase
    · exact cover3_00_final1_7_26_1_19_38 hcase
    · exact cover3_00_long3_7_26_2_19_38
    · exact cover3_00_long5_7_26_3_19_38
    · exact cover3_00_final1_7_28_4_19_38 hcase
    · exact cover3_00_long3_7_26_5_19_38
  · fin_cases i
    · exact cover3_00_final0_7_25_0_19_41 hcase
    · exact cover3_00_final1_7_25_1_19_41 hcase
    · exact cover3_00_final1_13_49_2_19_41 hcase
    · exact cover3_00_final1_7_25_3_19_41 hcase
    · exact cover3_00_final1_7_25_4_19_41 hcase
    · exact cover3_00_final1_7_25_5_19_41 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_19_42 hcase
    · exact cover3_00_final1_7_26_1_19_42 hcase
    · exact cover3_00_long5_7_26_2_19_42
    · exact cover3_00_long3_7_26_3_19_42
    · exact cover3_00_final1_7_28_4_19_42 hcase
    · exact cover3_00_long3_7_26_5_19_42
  · fin_cases i
    · exact cover3_00_final0_7_25_0_21_35 hcase
    · exact cover3_00_final1_7_25_1_21_35 hcase
    · exact cover3_00_final1_7_25_2_21_35 hcase
    · exact cover3_00_final1_13_49_3_21_35 hcase
    · exact cover3_00_final1_7_25_4_21_35 hcase
    · exact cover3_00_final1_7_25_5_21_35 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_21_38 hcase
    · exact cover3_00_long3_7_26_1_21_38
    · exact cover3_00_final1_7_26_2_21_38 hcase
    · exact cover3_00_long5_7_26_3_21_38
    · exact cover3_00_final1_7_28_4_21_38 hcase
    · exact cover3_00_long3_7_26_5_21_38
  · fin_cases i
    · exact cover3_00_final0_7_25_0_21_41 hcase
    · exact cover3_00_final1_13_49_1_21_41 hcase
    · exact cover3_00_final1_7_25_2_21_41 hcase
    · exact cover3_00_final1_7_25_3_21_41 hcase
    · exact cover3_00_final1_7_25_4_21_41 hcase
    · exact cover3_00_final1_7_25_5_21_41 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_21_44 hcase
    · exact cover3_00_long5_7_26_1_21_44
    · exact cover3_00_final1_7_26_2_21_44 hcase
    · exact cover3_00_long3_7_26_3_21_44
    · exact cover3_00_final1_7_28_4_21_44 hcase
    · exact cover3_00_long3_7_26_5_21_44
  · fin_cases i
    · exact cover3_00_final0_7_26_0_22_35 hcase
    · exact cover3_00_final1_7_26_1_22_35 hcase
    · exact cover3_00_long3_7_26_2_22_35
    · exact cover3_00_long5_7_26_3_22_35
    · exact cover3_00_long3_7_26_4_22_35
    · exact cover3_00_final1_7_28_5_22_35 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_22_37 hcase
    · exact cover3_00_long3_7_26_1_22_37
    · exact cover3_00_final1_7_26_2_22_37 hcase
    · exact cover3_00_long5_7_26_3_22_37
    · exact cover3_00_long3_7_26_4_22_37
    · exact cover3_00_final1_7_28_5_22_37 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_22_42 hcase
    · exact cover3_00_final1_14_50_1_22_42 hcase
    · exact cover3_00_final1_14_52_2_22_42 hcase
    · exact cover3_00_final1_14_52_3_22_42 hcase
    · exact cover3_00_final1_14_52_4_22_42 hcase
    · exact cover3_00_final1_14_52_5_22_42 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_22_44 hcase
    · exact cover3_00_final1_14_52_1_22_44 hcase
    · exact cover3_00_final1_14_50_2_22_44 hcase
    · exact cover3_00_final1_14_52_3_22_44 hcase
    · exact cover3_00_final1_14_52_4_22_44 hcase
    · exact cover3_00_final1_14_52_5_22_44 hcase
  · fin_cases i
    · exact cover3_00_final0_7_25_0_25_35 hcase
    · exact cover3_00_final1_7_25_1_25_35 hcase
    · exact cover3_00_final1_13_49_2_25_35 hcase
    · exact cover3_00_final1_7_25_3_25_35 hcase
    · exact cover3_00_final1_7_25_4_25_35 hcase
    · exact cover3_00_final1_7_25_5_25_35 hcase
  · fin_cases i
    · exact cover3_00_final0_7_25_0_25_37 hcase
    · exact cover3_00_final1_13_49_1_25_37 hcase
    · exact cover3_00_final1_7_25_2_25_37 hcase
    · exact cover3_00_final1_7_25_3_25_37 hcase
    · exact cover3_00_final1_7_25_4_25_37 hcase
    · exact cover3_00_final1_7_25_5_25_37 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_25_42 hcase
    · exact cover3_00_long3_7_26_1_25_42
    · exact cover3_00_long5_7_26_2_25_42
    · exact cover3_00_final1_7_26_3_25_42 hcase
    · exact cover3_00_final1_7_28_4_25_42 hcase
    · exact cover3_00_long3_7_26_5_25_42
  · fin_cases i
    · exact cover3_00_final0_7_26_0_25_44 hcase
    · exact cover3_00_long5_7_26_1_25_44
    · exact cover3_00_long3_7_26_2_25_44
    · exact cover3_00_final1_7_26_3_25_44 hcase
    · exact cover3_00_final1_7_28_4_25_44 hcase
    · exact cover3_00_long3_7_26_5_25_44
  · fin_cases i
    · exact cover3_00_final0_7_26_0_26_35 hcase
    · exact cover3_00_final1_7_26_1_26_35 hcase
    · exact cover3_00_long5_7_26_2_26_35
    · exact cover3_00_long3_7_26_3_26_35
    · exact cover3_00_long3_7_26_4_26_35
    · exact cover3_00_final1_7_28_5_26_35 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_26_38 hcase
    · exact cover3_00_final1_14_50_1_26_38 hcase
    · exact cover3_00_final1_14_52_2_26_38 hcase
    · exact cover3_00_final1_14_52_3_26_38 hcase
    · exact cover3_00_final1_14_52_4_26_38 hcase
    · exact cover3_00_final1_14_52_5_26_38 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_26_41 hcase
    · exact cover3_00_long3_7_26_1_26_41
    · exact cover3_00_long5_7_26_2_26_41
    · exact cover3_00_final1_7_26_3_26_41 hcase
    · exact cover3_00_long3_7_26_4_26_41
    · exact cover3_00_final1_7_28_5_26_41 hcase

theorem Cnt.LowerPairs1.group333 (hcase : Cnt.ContactCases) {ts : List ℕ} (h : Cnt.LowerPairs1 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_00_final0_14_50_0_26_44 hcase
    · exact cover3_00_final1_14_52_1_26_44 hcase
    · exact cover3_00_final1_14_52_2_26_44 hcase
    · exact cover3_00_final1_14_50_3_26_44 hcase
    · exact cover3_00_final1_14_52_4_26_44 hcase
    · exact cover3_00_final1_14_52_5_26_44 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_28_37 hcase
    · exact cover3_00_long5_7_26_1_28_37
    · exact cover3_00_final1_7_26_2_28_37 hcase
    · exact cover3_00_long3_7_26_3_28_37
    · exact cover3_00_long3_7_26_4_28_37
    · exact cover3_00_final1_7_28_5_28_37 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_28_38 hcase
    · exact cover3_00_final1_14_52_1_28_38 hcase
    · exact cover3_00_final1_14_50_2_28_38 hcase
    · exact cover3_00_final1_14_52_3_28_38 hcase
    · exact cover3_00_final1_14_52_4_28_38 hcase
    · exact cover3_00_final1_14_52_5_28_38 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_28_41 hcase
    · exact cover3_00_long5_7_26_1_28_41
    · exact cover3_00_long3_7_26_2_28_41
    · exact cover3_00_final1_7_26_3_28_41 hcase
    · exact cover3_00_long3_7_26_4_28_41
    · exact cover3_00_final1_7_28_5_28_41 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_28_42 hcase
    · exact cover3_00_final1_14_52_1_28_42 hcase
    · exact cover3_00_final1_14_52_2_28_42 hcase
    · exact cover3_00_final1_14_50_3_28_42 hcase
    · exact cover3_00_final1_14_52_4_28_42 hcase
    · exact cover3_00_final1_14_52_5_28_42 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_19_44 hcase
    · exact cover3_00_final1_7_56_1_19_44 hcase
    · exact cover3_00_final1_13_50_2_19_44 hcase
    · exact cover3_00_final1_13_50_3_19_44 hcase
    · exact cover3_00_final1_7_56_4_19_44 hcase
    · exact cover3_00_final1_13_50_5_19_44 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_21_42 hcase
    · exact cover3_00_final1_13_50_1_21_42 hcase
    · exact cover3_00_final1_7_56_2_21_42 hcase
    · exact cover3_00_final1_13_50_3_21_42 hcase
    · exact cover3_00_final1_7_56_4_21_42 hcase
    · exact cover3_00_final1_13_50_5_21_42 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_22_41 hcase
    · exact cover3_00_final1_13_50_1_22_41 hcase
    · exact cover3_00_final1_13_50_2_22_41 hcase
    · exact cover3_00_final1_7_56_3_22_41 hcase
    · exact cover3_00_final1_13_50_4_22_41 hcase
    · exact cover3_00_final1_7_56_5_22_41 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_25_38 hcase
    · exact cover3_00_final1_13_50_1_25_38 hcase
    · exact cover3_00_final1_13_50_2_25_38 hcase
    · exact cover3_00_final1_7_56_3_25_38 hcase
    · exact cover3_00_final1_7_56_4_25_38 hcase
    · exact cover3_00_final1_13_50_5_25_38 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_26_37 hcase
    · exact cover3_00_final1_13_50_1_26_37 hcase
    · exact cover3_00_final1_7_56_2_26_37 hcase
    · exact cover3_00_final1_13_50_3_26_37 hcase
    · exact cover3_00_final1_13_50_4_26_37 hcase
    · exact cover3_00_final1_7_56_5_26_37 hcase
  · fin_cases i
    · exact cover3_00_final0_7_56_0_28_35 hcase
    · exact cover3_00_final1_7_56_1_28_35 hcase
    · exact cover3_00_final1_13_50_2_28_35 hcase
    · exact cover3_00_final1_13_50_3_28_35 hcase
    · exact cover3_00_final1_13_50_4_28_35 hcase
    · exact cover3_00_final1_7_56_5_28_35 hcase
  · fin_cases i
    · exact cover3_00_final0_7_11_0_19_49 hcase
    · exact cover3_00_long2_7_11_1_19_49
    · exact cover3_00_long4_7_11_2_19_49
    · exact cover3_00_long4_7_11_3_19_49
    · exact cover3_00_final1_7_11_4_19_49 hcase
    · exact cover3_00_long2_7_11_5_19_49
  · fin_cases i
    · exact cover3_00_long0_7_14_0_19_50
    · exact cover3_00_final1_7_14_1_19_50 hcase
    · exact cover3_00_long4_7_14_2_19_50
    · exact cover3_00_long4_7_14_3_19_50
    · exact cover3_00_final1_7_14_4_19_50 hcase
    · exact cover3_00_long3_7_14_5_19_50
  · fin_cases i
    · exact cover3_00_final0_7_11_0_21_49 hcase
    · exact cover3_00_long4_7_11_1_21_49
    · exact cover3_00_long2_7_11_2_21_49
    · exact cover3_00_long4_7_11_3_21_49
    · exact cover3_00_final1_7_11_4_21_49 hcase
    · exact cover3_00_long2_7_11_5_21_49
  · fin_cases i
    · exact cover3_00_long0_7_14_0_21_52
    · exact cover3_00_long4_7_14_1_21_52
    · exact cover3_00_final1_7_14_2_21_52 hcase
    · exact cover3_00_long4_7_14_3_21_52
    · exact cover3_00_final1_7_14_4_21_52 hcase
    · exact cover3_00_long3_7_14_5_21_52
  · fin_cases i
    · exact cover3_00_long0_14_22_0_22_50
    · exact cover3_00_final1_14_22_1_22_50 hcase
    · exact cover3_00_long3_14_22_2_22_50
    · exact cover3_00_long5_14_22_3_22_50
    · exact cover3_00_final1_14_22_4_22_50 hcase
    · exact cover3_00_long3_14_22_5_22_50
  · fin_cases i
    · exact cover3_00_long0_14_22_0_22_52
    · exact cover3_00_long3_14_22_1_22_52
    · exact cover3_00_final1_14_22_2_22_52 hcase
    · exact cover3_00_long5_14_22_3_22_52
    · exact cover3_00_final1_14_22_4_22_52 hcase
    · exact cover3_00_long3_14_22_5_22_52
  · fin_cases i
    · exact cover3_00_final0_7_11_0_25_49 hcase
    · exact cover3_00_long4_7_11_1_25_49
    · exact cover3_00_long4_7_11_2_25_49
    · exact cover3_00_long2_7_11_3_25_49
    · exact cover3_00_final1_7_11_4_25_49 hcase
    · exact cover3_00_long2_7_11_5_25_49
  · fin_cases i
    · exact cover3_00_long0_7_14_0_25_56
    · exact cover3_00_long4_7_14_1_25_56
    · exact cover3_00_long4_7_14_2_25_56
    · exact cover3_00_final1_7_14_3_25_56 hcase
    · exact cover3_00_final1_7_14_4_25_56 hcase
    · exact cover3_00_long3_7_14_5_25_56
  · fin_cases i
    · exact cover3_00_long0_14_22_0_26_50
    · exact cover3_00_final1_14_22_1_26_50 hcase
    · exact cover3_00_long5_14_22_2_26_50
    · exact cover3_00_long3_14_22_3_26_50
    · exact cover3_00_final1_14_22_4_26_50 hcase
    · exact cover3_00_long3_14_22_5_26_50
  · fin_cases i
    · exact cover3_00_long0_14_22_0_26_56
    · exact cover3_00_long3_14_22_1_26_56
    · exact cover3_00_long5_14_22_2_26_56
    · exact cover3_00_final1_14_22_3_26_56 hcase
    · exact cover3_00_final1_14_22_4_26_56 hcase
    · exact cover3_00_long3_14_22_5_26_56
  · fin_cases i
    · exact cover3_00_long0_14_22_0_28_52
    · exact cover3_00_long5_14_22_1_28_52
    · exact cover3_00_final1_14_22_2_28_52 hcase
    · exact cover3_00_long3_14_22_3_28_52
    · exact cover3_00_final1_14_22_4_28_52 hcase
    · exact cover3_00_long3_14_22_5_28_52
  · fin_cases i
    · exact cover3_00_long0_14_22_0_28_56
    · exact cover3_00_long5_14_22_1_28_56
    · exact cover3_00_long3_14_22_2_28_56
    · exact cover3_00_final1_14_22_3_28_56 hcase
    · exact cover3_00_final1_14_22_4_28_56 hcase
    · exact cover3_00_long3_14_22_5_28_56
  · fin_cases i
    · exact cover3_00_final0_7_26_0_19_52 hcase
    · exact cover3_00_final1_7_28_1_19_52 hcase
    · exact cover3_00_long3_7_26_2_19_52
    · exact cover3_00_long5_7_26_3_19_52
    · exact cover3_00_final1_7_26_4_19_52 hcase
    · exact cover3_00_long3_7_26_5_19_52
  · fin_cases i
    · exact cover3_00_final0_7_26_0_19_56 hcase
    · exact cover3_00_final1_7_28_1_19_56 hcase
    · exact cover3_00_long5_7_26_2_19_56
    · exact cover3_00_long3_7_26_3_19_56
    · exact cover3_00_final1_7_26_4_19_56 hcase
    · exact cover3_00_long3_7_26_5_19_56
  · fin_cases i
    · exact cover3_00_final0_7_26_0_21_50 hcase
    · exact cover3_00_long3_7_26_1_21_50
    · exact cover3_00_final1_7_28_2_21_50 hcase
    · exact cover3_00_long5_7_26_3_21_50
    · exact cover3_00_final1_7_26_4_21_50 hcase
    · exact cover3_00_long3_7_26_5_21_50
  · fin_cases i
    · exact cover3_00_final0_7_26_0_21_56 hcase
    · exact cover3_00_long5_7_26_1_21_56
    · exact cover3_00_final1_7_28_2_21_56 hcase
    · exact cover3_00_long3_7_26_3_21_56
    · exact cover3_00_final1_7_26_4_21_56 hcase
    · exact cover3_00_long3_7_26_5_21_56
  · fin_cases i
    · exact cover3_00_final0_7_26_0_22_49 hcase
    · exact cover3_00_long3_7_26_1_22_49
    · exact cover3_00_long3_7_26_2_22_49
    · exact cover3_00_long5_7_26_3_22_49
    · exact cover3_00_final1_7_26_4_22_49 hcase
    · exact cover3_00_final1_7_28_5_22_49 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_22_56 hcase
    · exact cover3_00_final1_14_52_1_22_56 hcase
    · exact cover3_00_final1_14_52_2_22_56 hcase
    · exact cover3_00_final1_14_52_3_22_56 hcase
    · exact cover3_00_final1_14_50_4_22_56 hcase
    · exact cover3_00_final1_14_52_5_22_56 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_25_50 hcase
    · exact cover3_00_long3_7_26_1_25_50
    · exact cover3_00_long5_7_26_2_25_50
    · exact cover3_00_final1_7_28_3_25_50 hcase
    · exact cover3_00_final1_7_26_4_25_50 hcase
    · exact cover3_00_long3_7_26_5_25_50
  · fin_cases i
    · exact cover3_00_final0_7_26_0_25_52 hcase
    · exact cover3_00_long5_7_26_1_25_52
    · exact cover3_00_long3_7_26_2_25_52
    · exact cover3_00_final1_7_28_3_25_52 hcase
    · exact cover3_00_final1_7_26_4_25_52 hcase
    · exact cover3_00_long3_7_26_5_25_52
  · fin_cases i
    · exact cover3_00_final0_7_26_0_26_49 hcase
    · exact cover3_00_long3_7_26_1_26_49
    · exact cover3_00_long5_7_26_2_26_49
    · exact cover3_00_long3_7_26_3_26_49
    · exact cover3_00_final1_7_26_4_26_49 hcase
    · exact cover3_00_final1_7_28_5_26_49 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_26_52 hcase
    · exact cover3_00_final1_14_52_1_26_52 hcase
    · exact cover3_00_final1_14_52_2_26_52 hcase
    · exact cover3_00_final1_14_52_3_26_52 hcase
    · exact cover3_00_final1_14_50_4_26_52 hcase
    · exact cover3_00_final1_14_52_5_26_52 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_28_49 hcase
    · exact cover3_00_long5_7_26_1_28_49
    · exact cover3_00_long3_7_26_2_28_49
    · exact cover3_00_long3_7_26_3_28_49
    · exact cover3_00_final1_7_26_4_28_49 hcase
    · exact cover3_00_final1_7_28_5_28_49 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_28_50 hcase
    · exact cover3_00_final1_14_52_1_28_50 hcase
    · exact cover3_00_final1_14_52_2_28_50 hcase
    · exact cover3_00_final1_14_52_3_28_50 hcase
    · exact cover3_00_final1_14_50_4_28_50 hcase
    · exact cover3_00_final1_14_52_5_28_50 hcase
  · fin_cases i
    · exact cover3_00_final0_7_11_0_35_37 hcase
    · exact cover3_00_long2_7_11_1_35_37
    · exact cover3_00_long2_7_11_2_35_37
    · exact cover3_00_long4_7_11_3_35_37
    · exact cover3_00_long4_7_11_4_35_37
    · exact cover3_00_final1_7_11_5_35_37 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_35_38
    · exact cover3_00_final1_7_14_1_35_38 hcase
    · exact cover3_00_long3_7_14_2_35_38
    · exact cover3_00_long4_7_14_3_35_38
    · exact cover3_00_long4_7_14_4_35_38
    · exact cover3_00_final1_7_14_5_35_38 hcase
  · fin_cases i
    · exact cover3_00_final0_7_11_0_35_41 hcase
    · exact cover3_00_long2_7_11_1_35_41
    · exact cover3_00_long4_7_11_2_35_41
    · exact cover3_00_long2_7_11_3_35_41
    · exact cover3_00_long4_7_11_4_35_41
    · exact cover3_00_final1_7_11_5_35_41 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_35_42
    · exact cover3_00_final1_7_14_1_35_42 hcase
    · exact cover3_00_long4_7_14_2_35_42
    · exact cover3_00_long3_7_14_3_35_42
    · exact cover3_00_long4_7_14_4_35_42
    · exact cover3_00_final1_7_14_5_35_42 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_37_38
    · exact cover3_00_long3_7_14_1_37_38
    · exact cover3_00_final1_7_14_2_37_38 hcase
    · exact cover3_00_long4_7_14_3_37_38
    · exact cover3_00_long4_7_14_4_37_38
    · exact cover3_00_final1_7_14_5_37_38 hcase

theorem Cnt.LowerPairs2.group333 (hcase : Cnt.ContactCases) {ts : List ℕ} (h : Cnt.LowerPairs2 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_00_final0_7_11_0_37_41 hcase
    · exact cover3_00_long4_7_11_1_37_41
    · exact cover3_00_long2_7_11_2_37_41
    · exact cover3_00_long2_7_11_3_37_41
    · exact cover3_00_long4_7_11_4_37_41
    · exact cover3_00_final1_7_11_5_37_41 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_37_44
    · exact cover3_00_long4_7_14_1_37_44
    · exact cover3_00_final1_7_14_2_37_44 hcase
    · exact cover3_00_long3_7_14_3_37_44
    · exact cover3_00_long4_7_14_4_37_44
    · exact cover3_00_final1_7_14_5_37_44 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_38_42
    · exact cover3_00_final1_14_22_1_38_42 hcase
    · exact cover3_00_long3_14_22_2_38_42
    · exact cover3_00_long3_14_22_3_38_42
    · exact cover3_00_long5_14_22_4_38_42
    · exact cover3_00_final1_14_22_5_38_42 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_38_44
    · exact cover3_00_long3_14_22_1_38_44
    · exact cover3_00_final1_14_22_2_38_44 hcase
    · exact cover3_00_long3_14_22_3_38_44
    · exact cover3_00_long5_14_22_4_38_44
    · exact cover3_00_final1_14_22_5_38_44 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_41_42
    · exact cover3_00_long3_7_14_1_41_42
    · exact cover3_00_long4_7_14_2_41_42
    · exact cover3_00_final1_7_14_3_41_42 hcase
    · exact cover3_00_long4_7_14_4_41_42
    · exact cover3_00_final1_7_14_5_41_42 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_41_44
    · exact cover3_00_long4_7_14_1_41_44
    · exact cover3_00_long3_7_14_2_41_44
    · exact cover3_00_final1_7_14_3_41_44 hcase
    · exact cover3_00_long4_7_14_4_41_44
    · exact cover3_00_final1_7_14_5_41_44 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_42_44
    · exact cover3_00_long3_14_22_1_42_44
    · exact cover3_00_long3_14_22_2_42_44
    · exact cover3_00_final1_14_22_3_42_44 hcase
    · exact cover3_00_long5_14_22_4_42_44
    · exact cover3_00_final1_14_22_5_42_44 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_35_44 hcase
    · exact cover3_00_final1_7_28_1_35_44 hcase
    · exact cover3_00_long3_7_26_2_35_44
    · exact cover3_00_long3_7_26_3_35_44
    · exact cover3_00_long5_7_26_4_35_44
    · exact cover3_00_final1_7_26_5_35_44 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_37_42 hcase
    · exact cover3_00_long3_7_26_1_37_42
    · exact cover3_00_final1_7_28_2_37_42 hcase
    · exact cover3_00_long3_7_26_3_37_42
    · exact cover3_00_long5_7_26_4_37_42
    · exact cover3_00_final1_7_26_5_37_42 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_38_41 hcase
    · exact cover3_00_long3_7_26_1_38_41
    · exact cover3_00_long3_7_26_2_38_41
    · exact cover3_00_final1_7_28_3_38_41 hcase
    · exact cover3_00_long5_7_26_4_38_41
    · exact cover3_00_final1_7_26_5_38_41 hcase
  · fin_cases i
    · exact cover3_00_final0_7_11_0_35_49 hcase
    · exact cover3_00_long2_7_11_1_35_49
    · exact cover3_00_long4_7_11_2_35_49
    · exact cover3_00_long4_7_11_3_35_49
    · exact cover3_00_long2_7_11_4_35_49
    · exact cover3_00_final1_7_11_5_35_49 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_35_50
    · exact cover3_00_final1_7_14_1_35_50 hcase
    · exact cover3_00_long4_7_14_2_35_50
    · exact cover3_00_long4_7_14_3_35_50
    · exact cover3_00_long3_7_14_4_35_50
    · exact cover3_00_final1_7_14_5_35_50 hcase
  · fin_cases i
    · exact cover3_00_final0_7_11_0_37_49 hcase
    · exact cover3_00_long4_7_11_1_37_49
    · exact cover3_00_long2_7_11_2_37_49
    · exact cover3_00_long4_7_11_3_37_49
    · exact cover3_00_long2_7_11_4_37_49
    · exact cover3_00_final1_7_11_5_37_49 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_37_52
    · exact cover3_00_long4_7_14_1_37_52
    · exact cover3_00_final1_7_14_2_37_52 hcase
    · exact cover3_00_long4_7_14_3_37_52
    · exact cover3_00_long3_7_14_4_37_52
    · exact cover3_00_final1_7_14_5_37_52 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_38_50
    · exact cover3_00_final1_14_22_1_38_50 hcase
    · exact cover3_00_long3_14_22_2_38_50
    · exact cover3_00_long5_14_22_3_38_50
    · exact cover3_00_long3_14_22_4_38_50
    · exact cover3_00_final1_14_22_5_38_50 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_38_52
    · exact cover3_00_long3_14_22_1_38_52
    · exact cover3_00_final1_14_22_2_38_52 hcase
    · exact cover3_00_long5_14_22_3_38_52
    · exact cover3_00_long3_14_22_4_38_52
    · exact cover3_00_final1_14_22_5_38_52 hcase
  · fin_cases i
    · exact cover3_00_final0_7_11_0_41_49 hcase
    · exact cover3_00_long4_7_11_1_41_49
    · exact cover3_00_long4_7_11_2_41_49
    · exact cover3_00_long2_7_11_3_41_49
    · exact cover3_00_long2_7_11_4_41_49
    · exact cover3_00_final1_7_11_5_41_49 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_41_56
    · exact cover3_00_long4_7_14_1_41_56
    · exact cover3_00_long4_7_14_2_41_56
    · exact cover3_00_final1_7_14_3_41_56 hcase
    · exact cover3_00_long3_7_14_4_41_56
    · exact cover3_00_final1_7_14_5_41_56 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_42_50
    · exact cover3_00_final1_14_22_1_42_50 hcase
    · exact cover3_00_long5_14_22_2_42_50
    · exact cover3_00_long3_14_22_3_42_50
    · exact cover3_00_long3_14_22_4_42_50
    · exact cover3_00_final1_14_22_5_42_50 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_42_56
    · exact cover3_00_long3_14_22_1_42_56
    · exact cover3_00_long5_14_22_2_42_56
    · exact cover3_00_final1_14_22_3_42_56 hcase
    · exact cover3_00_long3_14_22_4_42_56
    · exact cover3_00_final1_14_22_5_42_56 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_44_52
    · exact cover3_00_long5_14_22_1_44_52
    · exact cover3_00_final1_14_22_2_44_52 hcase
    · exact cover3_00_long3_14_22_3_44_52
    · exact cover3_00_long3_14_22_4_44_52
    · exact cover3_00_final1_14_22_5_44_52 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_44_56
    · exact cover3_00_long5_14_22_1_44_56
    · exact cover3_00_long3_14_22_2_44_56
    · exact cover3_00_final1_14_22_3_44_56 hcase
    · exact cover3_00_long3_14_22_4_44_56
    · exact cover3_00_final1_14_22_5_44_56 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_35_52 hcase
    · exact cover3_00_final1_7_28_1_35_52 hcase
    · exact cover3_00_long3_7_26_2_35_52
    · exact cover3_00_long5_7_26_3_35_52
    · exact cover3_00_long3_7_26_4_35_52
    · exact cover3_00_final1_7_26_5_35_52 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_35_56 hcase
    · exact cover3_00_final1_7_28_1_35_56 hcase
    · exact cover3_00_long5_7_26_2_35_56
    · exact cover3_00_long3_7_26_3_35_56
    · exact cover3_00_long3_7_26_4_35_56
    · exact cover3_00_final1_7_26_5_35_56 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_37_50 hcase
    · exact cover3_00_long3_7_26_1_37_50
    · exact cover3_00_final1_7_28_2_37_50 hcase
    · exact cover3_00_long5_7_26_3_37_50
    · exact cover3_00_long3_7_26_4_37_50
    · exact cover3_00_final1_7_26_5_37_50 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_37_56 hcase
    · exact cover3_00_long5_7_26_1_37_56
    · exact cover3_00_final1_7_28_2_37_56 hcase
    · exact cover3_00_long3_7_26_3_37_56
    · exact cover3_00_long3_7_26_4_37_56
    · exact cover3_00_final1_7_26_5_37_56 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_38_49 hcase
    · exact cover3_00_long3_7_26_1_38_49
    · exact cover3_00_long3_7_26_2_38_49
    · exact cover3_00_long5_7_26_3_38_49
    · exact cover3_00_final1_7_28_4_38_49 hcase
    · exact cover3_00_final1_7_26_5_38_49 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_38_56 hcase
    · exact cover3_00_final1_14_52_1_38_56 hcase
    · exact cover3_00_final1_14_52_2_38_56 hcase
    · exact cover3_00_final1_14_52_3_38_56 hcase
    · exact cover3_00_final1_14_52_4_38_56 hcase
    · exact cover3_00_final1_14_50_5_38_56 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_41_50 hcase
    · exact cover3_00_long3_7_26_1_41_50
    · exact cover3_00_long5_7_26_2_41_50
    · exact cover3_00_final1_7_28_3_41_50 hcase
    · exact cover3_00_long3_7_26_4_41_50
    · exact cover3_00_final1_7_26_5_41_50 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_41_52 hcase
    · exact cover3_00_long5_7_26_1_41_52
    · exact cover3_00_long3_7_26_2_41_52
    · exact cover3_00_final1_7_28_3_41_52 hcase
    · exact cover3_00_long3_7_26_4_41_52
    · exact cover3_00_final1_7_26_5_41_52 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_42_49 hcase
    · exact cover3_00_long3_7_26_1_42_49
    · exact cover3_00_long5_7_26_2_42_49
    · exact cover3_00_long3_7_26_3_42_49
    · exact cover3_00_final1_7_28_4_42_49 hcase
    · exact cover3_00_final1_7_26_5_42_49 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_42_52 hcase
    · exact cover3_00_final1_14_52_1_42_52 hcase
    · exact cover3_00_final1_14_52_2_42_52 hcase
    · exact cover3_00_final1_14_52_3_42_52 hcase
    · exact cover3_00_final1_14_52_4_42_52 hcase
    · exact cover3_00_final1_14_50_5_42_52 hcase
  · fin_cases i
    · exact cover3_00_final0_7_26_0_44_49 hcase
    · exact cover3_00_long5_7_26_1_44_49
    · exact cover3_00_long3_7_26_2_44_49
    · exact cover3_00_long3_7_26_3_44_49
    · exact cover3_00_final1_7_28_4_44_49 hcase
    · exact cover3_00_final1_7_26_5_44_49 hcase
  · fin_cases i
    · exact cover3_00_final0_14_50_0_44_50 hcase
    · exact cover3_00_final1_14_52_1_44_50 hcase
    · exact cover3_00_final1_14_52_2_44_50 hcase
    · exact cover3_00_final1_14_52_3_44_50 hcase
    · exact cover3_00_final1_14_52_4_44_50 hcase
    · exact cover3_00_final1_14_50_5_44_50 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_49_50
    · exact cover3_00_long3_7_14_1_49_50
    · exact cover3_00_long4_7_14_2_49_50
    · exact cover3_00_long4_7_14_3_49_50
    · exact cover3_00_final1_7_14_4_49_50 hcase
    · exact cover3_00_final1_7_14_5_49_50 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_49_52
    · exact cover3_00_long4_7_14_1_49_52
    · exact cover3_00_long3_7_14_2_49_52
    · exact cover3_00_long4_7_14_3_49_52
    · exact cover3_00_final1_7_14_4_49_52 hcase
    · exact cover3_00_final1_7_14_5_49_52 hcase
  · fin_cases i
    · exact cover3_00_long0_7_14_0_49_56
    · exact cover3_00_long4_7_14_1_49_56
    · exact cover3_00_long4_7_14_2_49_56
    · exact cover3_00_long3_7_14_3_49_56
    · exact cover3_00_final1_7_14_4_49_56 hcase
    · exact cover3_00_final1_7_14_5_49_56 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_50_52
    · exact cover3_00_long3_14_22_1_50_52
    · exact cover3_00_long3_14_22_2_50_52
    · exact cover3_00_long5_14_22_3_50_52
    · exact cover3_00_final1_14_22_4_50_52 hcase
    · exact cover3_00_final1_14_22_5_50_52 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_50_56
    · exact cover3_00_long3_14_22_1_50_56
    · exact cover3_00_long5_14_22_2_50_56
    · exact cover3_00_long3_14_22_3_50_56
    · exact cover3_00_final1_14_22_4_50_56 hcase
    · exact cover3_00_final1_14_22_5_50_56 hcase
  · fin_cases i
    · exact cover3_00_long0_14_22_0_52_56
    · exact cover3_00_long5_14_22_1_52_56
    · exact cover3_00_long3_14_22_2_52_56
    · exact cover3_00_long3_14_22_3_52_56
    · exact cover3_00_final1_14_22_4_52_56 hcase
    · exact cover3_00_final1_14_22_5_52_56 hcase

theorem Cnt.Distinct37.group333 (hcase : Cnt.ContactCases) {ts : List ℕ}
    (h : Cnt.Distinct37 ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] ts := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases i
    · exact cover3_00_final0_7_11_0_7_11 hcase
    · exact cover3_00_final1_7_11_1_7_11 hcase
    · exact cover3_00_long2_7_11_2_7_11
    · exact cover3_00_long2_7_11_3_7_11
    · exact cover3_00_long4_7_11_4_7_11
    · exact cover3_00_long4_7_11_5_7_11
  · fin_cases i
    · exact (cover3_00_final0_7_11_0_7_11 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_11_1_7_11 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_2_7_11).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_3_7_11).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_4_7_11).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_5_7_11).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_11_0_7_13 hcase
    · exact cover3_00_long2_7_11_1_7_13
    · exact cover3_00_final1_7_11_2_7_13 hcase
    · exact cover3_00_long2_7_11_3_7_13
    · exact cover3_00_long4_7_11_4_7_13
    · exact cover3_00_long4_7_11_5_7_13
  · fin_cases i
    · exact (cover3_00_final0_7_11_0_7_13 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_1_7_13).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_11_2_7_13 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_3_7_13).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_4_7_13).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_5_7_13).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_long0_7_14_0_7_14
    · exact cover3_00_final1_7_14_1_7_14 hcase
    · exact cover3_00_final1_7_14_2_7_14 hcase
    · exact cover3_00_long3_7_14_3_7_14
    · exact cover3_00_long4_7_14_4_7_14
    · exact cover3_00_long4_7_14_5_7_14
  · fin_cases i
    · exact (cover3_00_long0_7_14_0_7_14).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_14_1_7_14 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_14_2_7_14 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_14_3_7_14).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_14_4_7_14).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_14_5_7_14).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_11_0_7_19 hcase
    · exact cover3_00_final1_7_11_1_7_19 hcase
    · exact cover3_00_long2_7_11_2_7_19
    · exact cover3_00_long4_7_11_3_7_19
    · exact cover3_00_long2_7_11_4_7_19
    · exact cover3_00_long4_7_11_5_7_19
  · fin_cases i
    · exact (cover3_00_final0_7_11_0_7_19 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_11_1_7_19 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_2_7_19).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_3_7_19).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_4_7_19).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_5_7_19).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_11_0_7_21 hcase
    · exact cover3_00_long2_7_11_1_7_21
    · exact cover3_00_final1_7_11_2_7_21 hcase
    · exact cover3_00_long4_7_11_3_7_21
    · exact cover3_00_long2_7_11_4_7_21
    · exact cover3_00_long4_7_11_5_7_21
  · fin_cases i
    · exact (cover3_00_final0_7_11_0_7_21 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_1_7_21).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_11_2_7_21 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_3_7_21).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_4_7_21).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_5_7_21).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_long0_7_14_0_7_22
    · exact cover3_00_final1_7_14_1_7_22 hcase
    · exact cover3_00_final1_7_14_2_7_22 hcase
    · exact cover3_00_long4_7_14_3_7_22
    · exact cover3_00_long3_7_14_4_7_22
    · exact cover3_00_long4_7_14_5_7_22
  · fin_cases i
    · exact (cover3_00_long0_7_14_0_7_22).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_14_1_7_22 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_14_2_7_22 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_14_3_7_22).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_14_4_7_22).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_14_5_7_22).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_25_0_7_25 hcase
    · exact cover3_00_final1_7_25_1_7_25 hcase
    · exact cover3_00_final1_7_25_2_7_25 hcase
    · exact cover3_00_final1_7_25_3_7_25 hcase
    · exact cover3_00_final1_7_25_4_7_25 hcase
    · exact cover3_00_final1_13_49_5_7_25 hcase
  · fin_cases i
    · exact (cover3_00_final0_7_25_0_7_25 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_1_7_25 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_2_7_25 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_3_7_25 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_4_7_25 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_13_49_5_7_25 hcase).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_26_0_7_26 hcase
    · exact cover3_00_final1_7_26_1_7_26 hcase
    · exact cover3_00_final1_7_28_2_7_26 hcase
    · exact cover3_00_long3_7_26_3_7_26
    · exact cover3_00_long3_7_26_4_7_26
    · exact cover3_00_long5_7_26_5_7_26
  · fin_cases i
    · exact (cover3_00_final0_7_26_0_7_26 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_26_1_7_26 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_28_2_7_26 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_3_7_26).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_4_7_26).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long5_7_26_5_7_26).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_26_0_7_28 hcase
    · exact cover3_00_final1_7_28_1_7_28 hcase
    · exact cover3_00_final1_7_26_2_7_28 hcase
    · exact cover3_00_long3_7_26_3_7_28
    · exact cover3_00_long3_7_26_4_7_28
    · exact cover3_00_long5_7_26_5_7_28
  · fin_cases i
    · exact (cover3_00_final0_7_26_0_7_28 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_28_1_7_28 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_26_2_7_28 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_3_7_28).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_4_7_28).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long5_7_26_5_7_28).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_11_0_7_35 hcase
    · exact cover3_00_final1_7_11_1_7_35 hcase
    · exact cover3_00_long2_7_11_2_7_35
    · exact cover3_00_long4_7_11_3_7_35
    · exact cover3_00_long4_7_11_4_7_35
    · exact cover3_00_long2_7_11_5_7_35
  · fin_cases i
    · exact (cover3_00_final0_7_11_0_7_35 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_11_1_7_35 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_2_7_35).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_3_7_35).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_4_7_35).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_5_7_35).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_11_0_7_37 hcase
    · exact cover3_00_long2_7_11_1_7_37
    · exact cover3_00_final1_7_11_2_7_37 hcase
    · exact cover3_00_long4_7_11_3_7_37
    · exact cover3_00_long4_7_11_4_7_37
    · exact cover3_00_long2_7_11_5_7_37
  · fin_cases i
    · exact (cover3_00_final0_7_11_0_7_37 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_1_7_37).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_11_2_7_37 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_3_7_37).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_11_4_7_37).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long2_7_11_5_7_37).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_long0_7_14_0_7_38
    · exact cover3_00_final1_7_14_1_7_38 hcase
    · exact cover3_00_final1_7_14_2_7_38 hcase
    · exact cover3_00_long4_7_14_3_7_38
    · exact cover3_00_long4_7_14_4_7_38
    · exact cover3_00_long3_7_14_5_7_38
  · fin_cases i
    · exact (cover3_00_long0_7_14_0_7_38).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_14_1_7_38 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_14_2_7_38 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_14_3_7_38).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long4_7_14_4_7_38).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_14_5_7_38).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_25_0_7_41 hcase
    · exact cover3_00_final1_7_25_1_7_41 hcase
    · exact cover3_00_final1_7_25_2_7_41 hcase
    · exact cover3_00_final1_7_25_3_7_41 hcase
    · exact cover3_00_final1_13_49_4_7_41 hcase
    · exact cover3_00_final1_7_25_5_7_41 hcase
  · fin_cases i
    · exact (cover3_00_final0_7_25_0_7_41 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_1_7_41 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_2_7_41 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_3_7_41 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_13_49_4_7_41 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_5_7_41 hcase).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_26_0_7_42 hcase
    · exact cover3_00_final1_7_26_1_7_42 hcase
    · exact cover3_00_final1_7_28_2_7_42 hcase
    · exact cover3_00_long3_7_26_3_7_42
    · exact cover3_00_long5_7_26_4_7_42
    · exact cover3_00_long3_7_26_5_7_42
  · fin_cases i
    · exact (cover3_00_final0_7_26_0_7_42 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_26_1_7_42 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_28_2_7_42 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_3_7_42).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long5_7_26_4_7_42).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_5_7_42).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_26_0_7_44 hcase
    · exact cover3_00_final1_7_28_1_7_44 hcase
    · exact cover3_00_final1_7_26_2_7_44 hcase
    · exact cover3_00_long3_7_26_3_7_44
    · exact cover3_00_long5_7_26_4_7_44
    · exact cover3_00_long3_7_26_5_7_44
  · fin_cases i
    · exact (cover3_00_final0_7_26_0_7_44 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_28_1_7_44 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_26_2_7_44 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_3_7_44).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long5_7_26_4_7_44).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_5_7_44).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_25_0_7_49 hcase
    · exact cover3_00_final1_7_25_1_7_49 hcase
    · exact cover3_00_final1_7_25_2_7_49 hcase
    · exact cover3_00_final1_13_49_3_7_49 hcase
    · exact cover3_00_final1_7_25_4_7_49 hcase
    · exact cover3_00_final1_7_25_5_7_49 hcase
  · fin_cases i
    · exact (cover3_00_final0_7_25_0_7_49 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_1_7_49 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_2_7_49 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_13_49_3_7_49 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_4_7_49 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_25_5_7_49 hcase).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_26_0_7_50 hcase
    · exact cover3_00_final1_7_26_1_7_50 hcase
    · exact cover3_00_final1_7_28_2_7_50 hcase
    · exact cover3_00_long5_7_26_3_7_50
    · exact cover3_00_long3_7_26_4_7_50
    · exact cover3_00_long3_7_26_5_7_50
  · fin_cases i
    · exact (cover3_00_final0_7_26_0_7_50 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_26_1_7_50 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_28_2_7_50 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long5_7_26_3_7_50).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_4_7_50).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_5_7_50).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_26_0_7_52 hcase
    · exact cover3_00_final1_7_28_1_7_52 hcase
    · exact cover3_00_final1_7_26_2_7_52 hcase
    · exact cover3_00_long5_7_26_3_7_52
    · exact cover3_00_long3_7_26_4_7_52
    · exact cover3_00_long3_7_26_5_7_52
  · fin_cases i
    · exact (cover3_00_final0_7_26_0_7_52 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_28_1_7_52 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_26_2_7_52 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long5_7_26_3_7_52).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_4_7_52).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_long3_7_26_5_7_52).perm (List.Perm.swap _ _ [])
  · fin_cases i
    · exact cover3_00_final0_7_56_0_7_56 hcase
    · exact cover3_00_final1_7_56_1_7_56 hcase
    · exact cover3_00_final1_7_56_2_7_56 hcase
    · exact cover3_00_final1_13_50_3_7_56 hcase
    · exact cover3_00_final1_13_50_4_7_56 hcase
    · exact cover3_00_final1_13_50_5_7_56 hcase
  · fin_cases i
    · exact (cover3_00_final0_7_56_0_7_56 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_56_1_7_56 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_7_56_2_7_56 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_13_50_3_7_56 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_13_50_4_7_56 hcase).perm (List.Perm.swap _ _ [])
    · exact (cover3_00_final1_13_50_5_7_56 hcase).perm (List.Perm.swap _ _ [])


/-- All placements are matched. Only the contact cases are inputs. -/
theorem Cnt.ContactCases.last (hcase : Cnt.ContactCases) : Cnt.Last37 := by
  intro i ts he _ _ _
  rcases he with ⟨c, hc, rfl⟩ | ⟨c, d, hc, hd, rfl⟩
  · have quad : ∀ u : Finset (Fin 6), u.card = 4 → Cnt.Quad37 [Finset.mask u] := by
      unfold Cnt.Quad37
      decide +kernel
    exact (quad c hc).group (.inl rfl) i
  have mem : ∀ u : Finset (Fin 6), u.card = 3 → Finset.mask u ∈ Prof.masks.drop 15 := by
    intro u hu
    rw [Prof.masks_eq, ← List.map_drop]
    exact List.mem_map_of_mem (Cnt.mem_triples u hu)
  have ordered : ∀ a ∈ Prof.masks.drop 15, ∀ b ∈ Prof.masks.drop 15, a ≤ b →
      Cnt.Group 262 7 (Cnt.seven i) [4,3,3,3,3,3] [a,b] := by
    intro a ha b hb hab
    rcases Cnt.four_pairs_complete a ha b hb hab with h | h | h
    · exact h.group i
    · exact h.group333 hcase i
    · rcases h with h | h | h | h <;> exact h.group333 hcase i
  rcases le_total (Finset.mask c) (Finset.mask d) with h | h
  · exact ordered _ (mem c hc) _ (mem d hd) h
  · exact (ordered _ (mem d hd) _ (mem c hc) h).perm (List.Perm.swap _ _ [])

theorem bound_from_contact_cases {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (coverage : Cnt.ContactCases) (short : OrientedShort34) (sparse : PartnerTestSeven 119 130)
    (first : PartnerTestSeven 131 131) (second : PartnerTestOpen 132 132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_last_seven G hk n h coverage.last short sparse first second

end Erdos151
