import URMRosterPassCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Emit.Feed
open Stream.Returns (Head)
open Sequential.Serial.Memory
open Linker.Producer

variable {b : ℕ} (a : Head) (ha : a.live.length = b)

def scheduled (m : ℕ) : Tree b → ℕ
  | .add _ c => singleCost a (keys m c)
  | .join l r => pairCost a (keys m l) (keys m r)
  | _ => 0

include ha in
/-- Frame round trips are already present in the earlier account.
The new group sums include the two or four marker writes. -/
theorem node_route (m : ℕ) (t : Tree b) :
    scheduled a m t ≤ TableTape.Child.scans m Frame.childCost t +
      (Emit.Feed.localWork m t + localWork m t) := by
  cases t with
  | empty | drop | edge => exact Nat.zero_le _
  | add i c =>
    simp only [scheduled,TableTape.Child.scans,Frame.childCost_eq,Emit.Feed.localWork,
      localWork,zero_add]
    exact singleCost_le a ha _ (rows_good m c)
  | join l r =>
    simp only [scheduled,TableTape.Child.scans,Frame.childCost_eq,Emit.Feed.localWork,
      localWork,← Nat.add_assoc]
    exact pairCost_le a ha _ _ (rows_good m l) (rows_good m r)

include ha in
theorem total_route (m : ℕ) (t : Tree b) :
    total (scheduled a m) t ≤ Frame.work m t +
      (total (Emit.Feed.localWork m) t + total (localWork m) t) := by
  have h := TableTape.Child.total_le (scheduled a m)
    (fun c => TableTape.Child.scans m Frame.childCost c +
      (Emit.Feed.localWork m c + localWork m c)) (node_route a ha m) t
  rw [Frame.total_add (TableTape.Child.scans m Frame.childCost)
    (fun c => Emit.Feed.localWork m c + localWork m c),
    Frame.total_add (Emit.Feed.localWork m) (localWork m)] at h
  unfold Frame.work
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.node_route
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.total_route
