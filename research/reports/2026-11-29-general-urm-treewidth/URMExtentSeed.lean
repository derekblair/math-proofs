import URMFrameUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Routing Memory.Frame

/-- Two copies of the edge count. Use one as the repeated
width and the other, extended by one, as the outer counter.
The initial pin occupies n+1+(m+1)(m+2) positions. -/
def initial (ns ms : List Bool) : Memory.Frame.Pair :=
  let a := spread ms ⟨[],[],0⟩
  let s := masks (true::a.first) ⟨a.second,true::ns,a.cost+4⟩
  spread s.second ⟨[],[],discard s.first s.cost⟩

def first (n m : ℕ) := cellBits n m + m

theorem first_eq (n m : ℕ) : first n m = n+1+(m+1)*(2+m) := by
  unfold first cellBits width
  ring

def startCost (n m : ℕ) :=
  7*m+1+4+(m+1)*(7*m+8)+1+3*m+1+7*first n m+1

theorem spread_zero (d p : ℕ) :
    spread (marks d) ⟨[],[],p⟩ = ⟨marks d,marks d,p+7*d+1⟩ := by
  have h := spread_eq d 0 0 p
  rw [zero_add] at h
  exact h

theorem initial_eq (n m : ℕ) :
    initial (marks n) (marks m) = ⟨marks (first n m),marks (first n m),startCost n m⟩ := by
  simp only [initial,spread_zero,zero_add,← marks_succ,masks_eq,discard_eq,startCost,first_eq]

theorem start_le (n m : ℕ) : startCost n m ≤ 16*first n m := by
  have eq : startCost n m + (2*(m*m)+2*m+9*n+11) = 16*first n m := by
    unfold startCost
    rw [first_eq]
    ring
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.first_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.spread_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.initial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.start_le
