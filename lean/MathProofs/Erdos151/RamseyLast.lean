import MathProofs.Erdos151.RamseyPacketFirst
import MathProofs.Erdos151.RamseyPacketNext
import MathProofs.Erdos151.RamseyPacketFinal

/-! Assembly of the refutation for the last three-edge representative. -/
namespace Erdos151

theorem packet000 : Closed34 lastGraph34 (lastPick34 (lastPick34 (lastPick34 lastStart34 0 1 7) 0 13 19) 0 5 21) := by
  apply demand34 15 25 1 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet0000
  · exact packet0001
  all_goals exact absurd le (by decide +kernel)

theorem packet001 : Closed34 lastGraph34 (lastPick34 (lastPick34 (lastPick34 lastStart34 0 1 7) 0 13 19) 1 5 21) := by
  apply demand34 15 25 2 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet0010
  · exact packet0011
  · exact packet0012
  all_goals exact absurd le (by decide +kernel)

theorem packet00 : Closed34 lastGraph34 (lastPick34 (lastPick34 lastStart34 0 1 7) 0 13 19) := by
  apply demand34 5 21 1 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet000
  · exact packet001
  all_goals exact absurd le (by decide +kernel)

theorem packet010 : Closed34 lastGraph34 (lastPick34 (lastPick34 (lastPick34 lastStart34 0 1 7) 1 13 19) 0 5 21) := by
  apply demand34 15 25 2 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet0100
  · exact packet0101
  · exact packet0102
  all_goals exact absurd le (by decide +kernel)

theorem packet011 : Closed34 lastGraph34 (lastPick34 (lastPick34 (lastPick34 lastStart34 0 1 7) 1 13 19) 1 5 21) := by
  apply demand34 15 25 2 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet0110
  · exact packet0111
  · exact packet0112
  all_goals exact absurd le (by decide +kernel)

theorem packet012 : Closed34 lastGraph34 (lastPick34 (lastPick34 (lastPick34 lastStart34 0 1 7) 1 13 19) 2 5 21) := by
  apply demand34 15 25 3 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet0120
  · exact packet0121
  · exact packet0122
  · exact packet0123
  all_goals exact absurd le (by decide +kernel)

theorem packet01 : Closed34 lastGraph34 (lastPick34 (lastPick34 lastStart34 0 1 7) 1 13 19) := by
  apply demand34 5 21 2 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet010
  · exact packet011
  · exact packet012
  all_goals exact absurd le (by decide +kernel)

theorem packet0 : Closed34 lastGraph34 (lastPick34 lastStart34 0 1 7) := by
  apply demand34 13 19 1 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet00
  · exact packet01
  all_goals exact absurd le (by decide +kernel)

theorem packet : Closed34 lastGraph34 lastStart34 := by
  apply demand34 1 7 0 (by decide +kernel)
  intro i le
  fin_cases i
  · exact packet0
  all_goals exact absurd le (by decide +kernel)

theorem excludeBranch51 : Excluded34 [(11,16),(2,18),(4,23)] := by
  obtain ⟨t,h⟩ := packet
  apply trial34_sound (high := 0x3fdd75f5d) (t := t)
  unfold trial34
  rw [Bool.and_eq_true]
  exact ⟨by decide +kernel,h⟩

end Erdos151
