import URMEmitParked

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit

open Sequential.Serial.Ribbon

def fieldSpace (t x y : Head) (i : ℕ) :=
  Spindle.footprint (Spindle.Needle.after i (Spindle.Needle.start (startField t x y))).data

theorem reading_space {b : ℕ} (t x y : Head) (ht : t.live = marks b) (i : ℕ) :
    fieldSpace t x y i ≤ cells t+cells x+cells y+4*b := by
  have h := (Spindle.Needle.field (startField t x y) ⟨rfl,rfl,rfl,rfl⟩ i).2
  simpa only [fieldSpace,Spindle.footprint,startField,show cells blank = 0 from rfl,
    add_zero,ht,marks,List.length_replicate] using h

def rewindSpace (x y : Head) (i : ℕ) :=
  Spindle.ForkStep.size
    (Spindle.ForkStep.after .copy i (Spindle.ForkStep.Turn.entry x y))

/-- During a single child pass count all the heads parked from
earlier reads, including the spent timer and the held head. -/
theorem stage_prefix (b : ℕ) (x : Head) (i : ℕ) :
    let a := (getField (timer b) x blank).1
    let c := (nextField a).1
    fieldSpace (timer b) x blank i ≤ cells x+5*b ∧
      parked a+fieldSpace a.renewed a.source a.saved i ≤ cells x+9*b ∧
      pendingReturn a c+rewindSpace c.saved c.source i ≤ cells x+11*b := by
  intro a c
  refine ⟨?_,?_,?_⟩
  · have h := reading_space (b := b) (timer b) x blank rfl i
    have ht : cells (timer b) = b := by simp [cells,timer,marks]
    rw [ht,show cells blank = 0 from rfl] at h
    omega
  · have ht : a.renewed.live = marks b :=
      congrArg Head.live (getField_spec (b := b) (timer b) x blank rfl).1
    have first : Spindle.footprint a ≤ cells x+5*b := field_end b x
    have second := reading_space a.renewed a.source a.saved ht i
    unfold Spindle.footprint at first
    unfold parked
    omega
  · have before : parked a+Spindle.footprint c ≤ cells x+9*b := field_both b x
    have le : c.saved.live.length ≤ 2*b := saved_size (b := b) (timer b) x rfl
    have motion : rewindSpace c.saved c.source i ≤ cells c.saved+
        max (cells c.source) (c.source.live.length+c.saved.live.length) :=
      (Spindle.ForkStep.Turn.turn_room c.saved c.source i).2.2.2
    have src : c.source.live.length ≤ cells c.source := Nat.le_add_right _ _
    unfold Spindle.footprint at before
    unfold pendingReturn
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.reading_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.stage_prefix
