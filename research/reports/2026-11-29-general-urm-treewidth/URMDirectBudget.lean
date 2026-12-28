import URMDirectInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker.Producer CodeGen.Roster
open Sequential.Serial.Memory
variable {b : ℕ}

theorem extra_le (m : ℕ) (t : Tree b) :
    extra m t ≤ TableTape.Child.scans m Frame.childCost t := by
  cases t with
  | drop _ t | edge _ _ _ _ _ t =>
    simp only [extra,TableTape.Child.scans,Frame.childCost_eq,frames,le_refl]
  | empty | add | join => exact Nat.zero_le _

theorem account (a : Param b) (m : ℕ) (t : Tree b) :
    total (nodeFee a m) t =
      total (CodeGen.Roster.scheduled a.val m) t + total (Wire.guardFees m) t +
      total (extra m) t + total (Frame.stackCost m) t := by
  unfold nodeFee price
  rw [Frame.total_add (fun c => CodeGen.Roster.scheduled a.val m c + Wire.guardFees m c + extra m c)
    (Frame.stackCost m),
    Frame.total_add (fun c => CodeGen.Roster.scheduled a.val m c + Wire.guardFees m c) (extra m),
    Frame.total_add (CodeGen.Roster.scheduled a.val m) (Wire.guardFees m)]

/-- Use both edge/drop frames and guard costs. The bound for
guards uses the same frame allowance again, so explicitly retain
a second copy of that account. -/
theorem funded (a : Param b) (m : ℕ) (t : Tree b) :
    10*b + total (nodeFee a m) t ≤ Frame.work m t + Frame.work m t +
      (total (CodeGen.Emit.Feed.localWork m) t + total (CodeGen.Roster.localWork m) t) := by
  have first := Wire.funded a.val a.property m t
  have second := TableTape.Child.total_le (extra m) (TableTape.Child.scans m Frame.childCost)
    (extra_le m) t
  rw [account]
  unfold Frame.work at first ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.extra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.account
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.funded
