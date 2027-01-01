import URMRosterRoute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
open Stream.Returns (Head)
open Sequential.Serial.Memory
open Linker.Producer
open KeyBits.Canon (rawRows)
variable {b : ℕ}

theorem leaf_le (f : Tree b → ℕ) (t : Tree b) :
    f .empty ≤ total f t := by
  induction t <;> rw [total] <;> omega

/-- Even an empty input tree produces one raw initial row. Each of
the two raw passes charges a slot renewal on this row, independently
of the counts of successful proposals or occupied child tables. -/
theorem raw_le (m : ℕ) (t : Tree b) :
    10*b ≤ total (Frame.stackCost m) t + total (Frame.listCost m) t := by
  have stack := leaf_le (Frame.stackCost m) t
  have script := leaf_le (Frame.listCost m) t
  rw [Frame.stackCost_eq] at stack
  rw [Frame.listCost_eq] at script
  have base : 7*b+1 ≤ Frame.rawCost (rawStates m (.empty : Tree b)) := by
    simp only [Frame.rawCost,rawStates,rawRows,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,Frame.payment,Frame.rate]
    exact Nat.le_add_left _ _
  omega

theorem fee_le (m : ℕ) (t : Tree b) : 10*b ≤ Frame.work m t :=
  (raw_le m t).trans (Nat.le_add_right _ _)

/-- For the schedule sub-bound, only child scans use the frame
account so far. The one initial split fits the remaining terms,
without charging any setup to a possibly empty group. -/
theorem funded (a : Head) (ha : a.live.length = b) (m : ℕ) (t : Tree b) :
    10*b + total (scheduled a m) t ≤ Frame.work m t +
      (total (Emit.Feed.localWork m) t + total (localWork m) t) := by
  have route := TableTape.Child.total_le (scheduled a m)
    (fun c => TableTape.Child.scans m Frame.childCost c +
      (Emit.Feed.localWork m c + localWork m c)) (node_route a ha m) t
  rw [Frame.total_add (TableTape.Child.scans m Frame.childCost)
    (fun c => Emit.Feed.localWork m c + localWork m c),
    Frame.total_add (Emit.Feed.localWork m) (localWork m)] at route
  rw [Frame.work,add_assoc (total (Frame.stackCost m) t + total (Frame.listCost m) t)]
  exact Nat.add_le_add (raw_le m t) route

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.leaf_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.raw_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.fee_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.funded
