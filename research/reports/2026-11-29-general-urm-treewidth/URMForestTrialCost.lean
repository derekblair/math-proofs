import URMForestSlots
import URMForestMinimum
import URMForestMatching

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
variable {b v m : ℕ}

/-- Prices use the occurrence count before appending the edge in an
edge trial. Forget and join use the full scan count directly. -/
def edgeCost (b v m : ℕ) :=
  let d := slotDepth b v (m+1)
  slotPrice b v (m+1) + edgeWordsPrice m d + guardPrice b d

def dropCost (b v m : ℕ) := slotPrice b v m + m + 2
def joinCost (b v m : ℕ) := slotPrice b v m + m + b

/-- Use the largest reached dimensions for each summand. There are
at most 6b old edges on a trial that appends one occurrence. -/
def trialLimit (b : ℕ) :=
  slotLimit b + edgeWordsPrice (6*b) (depth b) + guardPrice b (depth b)

theorem edgeCost_le (hv : v ≤ 7*b+1) (hm : m+1 ≤ 6*b+1) :
    edgeCost b v m ≤ trialLimit b := by
  have scan := slot_bound hv hm
  simp only [edgeCost,slotDepth,scale_eq hv hm,trialLimit,edgeWordsPrice]
  omega

theorem dropCost_le (hv : v ≤ 7*b+1) (hm : m ≤ 6*b+1) :
    dropCost b v m ≤ trialLimit b := by
  have scan := slot_bound hv hm
  unfold dropCost trialLimit edgeWordsPrice guardPrice
  omega

theorem joinCost_le (hv : v ≤ 7*b+1) (hm : m ≤ 6*b+1) :
    joinCost b v m ≤ trialLimit b := by
  have scan := slot_bound hv hm
  unfold joinCost trialLimit edgeWordsPrice guardPrice
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeCost_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.dropCost_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.joinCost_le
