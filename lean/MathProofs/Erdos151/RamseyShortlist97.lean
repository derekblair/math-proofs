import MathProofs.Erdos151.RamseyCover97

/-! On the last four layouts only eight or nine maximal rows
are needed after the price test. Check the restricted search
including repetitions, before using the old forced entries. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97

def shortPairs (g allowed : List ℕ) :=
  within 8 54 (allowed.map fun x => charged g 7 true (x,0))

def keep2 : List ℕ :=
  [2759,35147,148629,536874,1081675,2168888,9175590,12779572,19923993]

set_option maxRecDepth 131072
set_option maxHeartbeats 800000000
set_option Elab.async false

theorem short4 : shortPairs graph4 rows4_0 = [rows4_0] := by decide +kernel

theorem short3 : shortPairs graph3 rows3_0 = [rows3_0] := by decide +kernel

theorem short2 : shortPairs graph2 keep2 = [rejected,rows2_0] := by decide +kernel

theorem short1 : shortPairs graph1 rows1_0 = [rows1_0] := by decide +kernel

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
