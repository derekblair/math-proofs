import URMPeakServe
import URMEmitStageRoom

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon hiding inspect
open Sequential.Serial.Ribbon.Spindle (cells footprint)
open Sequential.Serial.Memory.Frame (marks)

/-- At the second field the source, save head and regenerated timer
are reused. The three other heads from the first pass remain allocated. -/
def stageCut (t x : Head) (i : ℕ) :=
  let a := (getField t x blank).1
  let c := (nextField a).1
  let left := collectCut t x blank false i
  let right := collectCut a.renewed a.source a.saved false i
  let rewind := restoreCut c i
  max left (Emit.parked a + max right (max rewind (footprint c)))

theorem endField_le (t x y : Head) :
    footprint (getField t x y).1 ≤ cells t+cells x+cells y+4*t.live.length := by
  rw [getField_eq,← Spindle.trace_end (Spindle.run_trace (startField t x y))]
  simpa only [startField,footprint,show cells blank = 0 from rfl,add_zero] using
    Spindle.reuse_space (startField t x y) ⟨rfl,rfl,rfl,rfl⟩ (Spindle.remaining (startField t x y))

/-- A cut on either field or the reverse transfer back to the
payload. Include the entire second field footprint even at return.
The save stack grows cumulatively through the two fields. -/
theorem stageCut_le {b : ℕ} (t x : Head) (ht : t.live = marks b) (i : ℕ) :
    stageCut t x i ≤ cells t+cells x+8*b := by
  let a := (getField t x blank).1
  have first := collectCut_le t x blank false i x.free rfl
  have doneA : footprint a ≤ cells t+cells x+cells blank+4*t.live.length :=
    endField_le t x blank
  have same : a.source.free = a.saved.live ++ x.free := aligned_field t x blank x.free rfl
  have second := collectCut_le a.renewed a.source a.saved false i x.free same
  have doneC := endField_le a.renewed a.source a.saved
  have back := restoreCut_le _ i x.free (aligned_field a.renewed a.source a.saved x.free same)
  have len : t.live.length = b := by rw [ht,marks,List.length_replicate]
  have renew : a.renewed.live.length = b := by
    have eq : a.renewed = ⟨marks b,[]⟩ := (getField_spec t x blank ht).1
    rw [eq,marks,List.length_replicate]
  have both : Emit.parked a + (cells a.renewed+cells a.source+cells a.saved) = footprint a := by
    unfold Emit.parked footprint
    omega
  rw [len,show cells blank = 0 from rfl] at first doneA
  rw [renew] at second doneC
  unfold stageCut nextField
  apply max_le
  · omega
  · refine (Nat.add_le_add_left
      (max_le second (max_le (back.trans doneC) doneC)) (Emit.parked a)).trans ?_
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.endField_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.stageCut_le
