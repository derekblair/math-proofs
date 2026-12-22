import MathProofs.Erdos151.RamseySevenMatch
import MathProofs.Erdos151.RamseyCover131T3V02
import MathProofs.Erdos151.RamseyCover131T3V05

/-! Subtract the first eighteen groups from the coverage obligation. -/
namespace Erdos151

/-- Mask 7 is the first three marks, mask 15 the first four. -/
def Cnt.Checked37 (v ts : List ℕ) : Prop :=
  (v = [4,4,4,3,2,2] ∧ ts = [7,7]) ∨
  (v = [4,4,4,4,3,0] ∧ (ts = [7,7] ∨ ts = [15]))

theorem Cnt.Checked37.group {v ts : List ℕ} (h : Cnt.Checked37 v ts) (i : Fin 6) :
    Cnt.Group 262 7 (Cnt.seven i) v ts := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · fin_cases i
    · exact cover3_02_0_7_7
    · exact cover3_02_1_7_7
    · exact cover3_02_2_7_7
    · exact cover3_02_3_7_7
    · exact cover3_02_4_7_7
    · exact cover3_02_5_7_7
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
