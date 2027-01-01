import URMEmitAdmission

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open Sequential.Serial.Ribbon
open KeyBits

/-- While the second field is on the reader, the first ordered
head and its two exhausted heads are parked beside it. -/
def parked (a : Spindle.State) := cells a.timer+cells a.held+cells a.ordered

def secondStart (a : Spindle.State) := startField a.renewed a.source a.saved

theorem field_end (b : ℕ) (x : Head) :
    Spindle.footprint (getField (timer b) x blank).1 ≤ cells x+5*b := by
  let s := startField (timer b) x blank
  have h := getField_space (b := b) (timer b) x blank rfl (Spindle.remaining s)
  change Spindle.footprint (Spindle.after (Spindle.remaining s) s) ≤ _ at h
  rw [Spindle.trace_end (Spindle.run_trace s)] at h
  rw [getField_eq]
  change Spindle.footprint (Spindle.run s).1 ≤ _
  have ht : cells (timer b) = b := by simp [cells,timer,marks]
  rw [ht,show cells blank = 0 from rfl] at h
  omega

theorem field_two (b : ℕ) (x : Head) (i : ℕ) :
    let a := (getField (timer b) x blank).1
    parked a + Spindle.footprint (Spindle.after i (secondStart a)) ≤ cells x+9*b := by
  intro a
  have time : a.renewed.live = marks b :=
    congrArg Head.live (getField_spec (b := b) (timer b) x blank rfl).1
  have one : Spindle.footprint a ≤ cells x+5*b := field_end b x
  have two := getField_space a.renewed a.source a.saved time i
  refine (Nat.add_le_add_left two (parked a)).trans ?_
  unfold Spindle.footprint at one
  unfold parked
  omega

theorem field_both (b : ℕ) (x : Head) :
    let a := (getField (timer b) x blank).1
    parked a + Spindle.footprint (nextField a).1 ≤ cells x+9*b := by
  intro a
  have h := field_two b x (Spindle.remaining (secondStart a))
  change parked a + Spindle.footprint
    (Spindle.after (Spindle.remaining (secondStart a)) (secondStart a)) ≤ _ at h
  rw [Spindle.trace_end (Spindle.run_trace (secondStart a))] at h
  simp only [nextField,getField_eq]
  exact h

def pendingReturn (a c : Spindle.State) :=
  parked a+cells c.timer+cells c.held+cells c.renewed+cells c.ordered

theorem returning (b : ℕ) (x : Head) (i : ℕ) :
    let a := (getField (timer b) x blank).1
    let c := (nextField a).1
    let z := Spindle.turnPrefix i c.saved c.source
    pendingReturn a c+cells z.1+cells z.2 ≤ cells x+11*b := by
  intro a c z
  have before : parked a+Spindle.footprint c ≤ cells x+9*b := field_both b x
  have le : c.saved.live.length ≤ 2*b := saved_size (b := b) (timer b) x rfl
  have bound : cells z.1+cells z.2 ≤ cells c.saved+cells c.source+c.saved.live.length :=
    Spindle.turn_space i c.saved c.source
  unfold Spindle.footprint at before
  unfold pendingReturn
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.field_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.field_two
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.field_both
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.returning
