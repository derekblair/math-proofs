import MathProofs.Erdos151.RamseyShortlist97

/-! The ten surviving rows on the first layout give precisely four
eight-row lists. This check still permits repetitions. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97

def keep0 : List ℕ :=
  [21810,37063,919596,1059878,1081543,1084454,2629773,4522296,8405587,18940441]

set_option maxRecDepth 131072
set_option maxHeartbeats 800000000

theorem short0 : shortPairs graph0 keep0 = lists0 := by decide +kernel

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
