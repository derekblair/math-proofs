import URMDirectTrail

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open KeyBits Linker.Producer Sequential.Serial.Memory
variable {b : ℕ}

theorem movement_le (u : State b) : movement u ≤ Frame.payment u := by
  simp only [movement,encodeKey,tag_length,List.length_ofFn,Frame.payment,Frame.rate,
    Frame.fee,KeyBits.Canon.payload,Frame.charge,Frame.toll]
  omega

theorem both_ways (m : ℕ) (t : Tree b) :
    2*oneWay (keys m t) ≤ 10 + 2*Frame.childCost (keys m t) := by
  have h (us : List (State b)) : (us.map movement).sum ≤ (us.map Frame.payment).sum := by
    induction us with
    | nil => exact le_rfl
    | cons u us ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (movement_le u) ih
  have pay := h (keys m t)
  rw [oneWay,Frame.rawCost,Frame.childCost_eq,TableTape.Child.twice]
  omega

/-- Retain a spare ten units in every subtree. A join spends one
child's spare on both stops and passes the other spare upward.
This also works for empty packed tables. -/
theorem delay_le (m : ℕ) (t : Tree b) : delay m t + 10 ≤ 2*Frame.work m t := by
  unfold Frame.work
  induction t with
  | empty =>
    have h : 10 ≤ Frame.rawCost (rawStates m (.empty : Tree b)) := by
      simp only [Frame.rawCost,rawStates,KeyBits.Canon.rawRows,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,Frame.payment,Frame.rate,Frame.fee,
        KeyBits.Canon.payload,Frame.charge,Frame.toll]
      omega
    simp only [delay,total,Frame.stackCost_eq]
    omega
  | add _ _ ih | edge _ _ _ _ _ _ ih | drop _ _ ih =>
    simp only [delay,total]
    omega
  | join l r il ir =>
    have h := both_ways m l
    simp only [delay,total,TableTape.Child.scans]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.movement_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.both_ways
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.delay_le
