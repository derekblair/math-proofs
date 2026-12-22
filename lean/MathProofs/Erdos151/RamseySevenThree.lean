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

/-- Supply only increasing pairs outside the additional three orbits
and the previously checked cases. -/
theorem Cnt.remaining_of_three_orbits
    (h : ∀ v ∈ Vec.sorted 19, ∀ i ts, Cnt.ExcessTwo ts → ts.Pairwise (· ≤ ·) →
      ¬ Cnt.Checked37 v ts → ¬ (v = [4,4,3,3,3,2] ∧ Cnt.ThreeOrbits ts) →
      Cnt.Group 262 7 (Cnt.seven i) v ts) : Cnt.Remaining37 := by
  apply Cnt.OrderedRemaining37.remaining
  intro v hv i ts he hp hn
  by_cases hc : v = [4,4,3,3,3,2] ∧ Cnt.ThreeOrbits ts
  · obtain ⟨rfl, ht⟩ := hc
    exact ht.group i
  exact h v hv i ts he hp hn hc

end Erdos151
