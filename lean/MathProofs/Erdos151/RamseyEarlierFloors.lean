import MathProofs.Erdos151.RamseyBudgetFloor
import MathProofs.Erdos151.RamseyEarlier17E24
import MathProofs.Erdos151.RamseyEarlier17E25
import MathProofs.Erdos151.RamseyEarlier18E30
import MathProofs.Erdos151.RamseyEarlier18E31
import MathProofs.Erdos151.RamseyEarlier19E37

/-! Three smaller orders in the four-mark calculation. The empty
family at (17,24) rules out one cut at each of 22 and 23. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts

variable {V : Type} [Fintype V]

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem sixAt17 : Floor V 6 17 25 := by
  intro G S h n
  have low := (edge_bounds 6 (by decide) h).2
  rw [n] at low
  change 48 ≤ mass G S at low
  obtain ⟨_,even⟩ := mass_even G S
  by_contra! small
  obtain ⟨g,i,_⟩ := covered17_24 h n (by omega)
  exact List.not_mem_nil i

theorem sevenAt22 : Floor V 7 22 42 := by
  refine from_cuts (n := 22) (e := 41) 6 60 [(4,24),(4,25)] (by decide)
    (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact via_budget covered17_24 block22_17_24 rfl rfl
  exact via_budget covered17_25 block22_17_25 rfl rfl

theorem sevenAt23 : Floor V 7 23 49 := by
  refine from_cuts (n := 23) (e := 48) 4 80 [(4,30),(4,31),(5,24)] (by decide)
    (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact via_budget covered18_30 block23_18_30 rfl rfl
  · exact via_budget covered18_31 block23_18_31 rfl rfl
  exact via_budget covered17_24 block23_17_24 rfl rfl

theorem sevenAt24 : Floor V 7 24 56 := by
  refine from_cuts (n := 24) (e := 55) 4 92 [(4,37),(5,30)] (by decide)
    (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact via_budget covered19_37 block24_19_37 rfl rfl
  exact via_budget covered18_30 block24_18_30 rfl rfl

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts
