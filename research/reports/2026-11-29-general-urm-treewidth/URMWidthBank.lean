import URMWidthSeed
import URMTableProbeCounts
import URMForestNumbered

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
open KeyBits

/-- The only parameters used by the block writers are the fixed
capacity and port widths. Multiplication occurs in the specification. -/
def start (b : ℕ) := load (probeWidth b) (blocks (2+depth b) b [false])
def stride (b : ℕ) := load (probeWidth b) (blocks (depth b) 3 [true,false])

theorem start_eq (b : ℕ) :
    start b = (digits (probeWidth b) (b*(2+depth b)),ticks (probeWidth b) (b*(2+depth b))) := by
  have h := blocks_tag (2+depth b) b 0 []
  rw [zero_add] at h
  change load (probeWidth b) (blocks (2+depth b) b (tag 0 [])) = _
  rw [h,load_eq]

theorem stride_eq (b : ℕ) :
    stride b = (digits (probeWidth b) (1+3*depth b),ticks (probeWidth b) (1+3*depth b)) := by
  change load (probeWidth b) (blocks (depth b) 3 (tag 1 [])) = _
  rw [blocks_tag,load_eq]

def cost (b : ℕ) := (start b).2 + (stride b).2
def budget (b : ℕ) :=
  allowance (probeWidth b) (b*(2+depth b)) + allowance (probeWidth b) (1+3*depth b)

theorem cost_le (b : ℕ) : cost b ≤ budget b := by
  rw [cost,start_eq,stride_eq,budget]
  exact Nat.add_le_add (ticks_le _ _) (ticks_le _ _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.start_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.stride_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.cost_le
