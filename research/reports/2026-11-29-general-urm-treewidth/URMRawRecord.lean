import URMRibbonCapacity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

/-- All bit patterns of the cell layout, including disabled cells,
survive decoding and re-encoding. -/
theorem cell_lossless (n m : ℕ) : Lossless (cellLayout n m) := by
  have a : Lossless (raw (n+1)) := fun _ => rfl
  have b : Lossless (raw (width m)) := fun _ => rfl
  intro x
  exact pair_lossless flag_lossless (pair_lossless a b) x

theorem drawn {α : Type} {d : ℕ} {p : Layout α d} (ok : Lossless p) (h : Cursor) :
    List.ofFn (draw d h).1 = record p (fetch p h.src).value := by
  rw [← port_value p h,record,ok _]

theorem cell_word (x : Cell n m) :
    record (cellLayout n m) x =
      x.live :: (List.ofFn x.data.objective ++ List.ofFn x.data.residue) := by
  rw [← cell_record] <;> rfl

theorem flags_word (x : Bool × Bool) :
    record (flagBit.pair flagBit) x = [x.1,x.2] := by
  change List.ofFn (concatenate (flagBit.write x.1) (flagBit.write x.2)) = _
  have one (b : Bool) : List.ofFn (flagBit.write b) = [b] := by
    rw [List.ofFn_succ,List.ofFn_zero] <;> rfl
  rw [Assembly.list_concat,one,one] <;> rfl

theorem score_timer (n : ℕ) :
    (marks (2+(n+1))).tail.tail = marks (n+1) := by
  rw [Nat.add_comm 2,marks_succ (n+1+1),marks_succ (n+1)] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.cell_lossless
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.drawn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.cell_word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.flags_word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.score_timer
