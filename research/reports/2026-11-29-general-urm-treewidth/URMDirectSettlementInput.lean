import URMDirectSettlementChain
import URMDirectSettlementTree
import URMDirectInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker.Producer CodeGen.Roster

/-- Include every settlement from the split input through the root,
with the same slot clocks and parameter as the producer. -/
def settlement (t B N q m : ℕ) (x : InputTape t) :=
  let y := Slots.splitInput x.val
  let h := clocks x
  let o := readOutline t (Nat.log 2 q) N (slotInput t N q y.1.source.live).1
  settleTree ⟨y.1.param,h.1⟩ (Nat.log 2 m+1+B) m o.value ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ [] 0

theorem settlement_le (t B N q m : ℕ) (x : InputTape t) :
    settlement t B N q m x ≤ (run t B N q m x).1.work := by
  let y := Slots.splitInput x.val
  let h := clocks x
  let o := readOutline t (Nat.log 2 q) N (slotInput t N q y.1.source.live).1
  exact settleTree_le (b := t+1) ⟨y.1.param,h.1⟩ (Nat.log 2 m+1+B) m o.value
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settlement_le
