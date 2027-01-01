import URMForkStepRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
open Forest.Stream.Returns (Head putBit getBit)

theorem execute_copy (s : Head) (g l r : List Bool) :
    execute .copy s g l r = copyHead s g l r := by
  simp only [execute_eq,gates,zero_mul,add_zero] <;> rfl

theorem execute_one (s : Head) (g l r : List Bool) :
    execute .one s g l r = forkHeads (fun _ _ => true) s g l r := by
  simp only [execute_eq,gates,zero_mul,add_zero] <;> rfl

theorem execute_zero (s : Head) (g l r : List Bool) :
    execute .zero s g l r = forkHeads (fun _ _ => false) s g l r := by
  simp only [execute_eq,gates,zero_mul,add_zero] <;> rfl

theorem execute_last (s : Head) (g l r : List Bool) :
    execute .last s g l r = forkHeads (fun last _ => last) s g l r := by
  simp only [execute_eq,gates,zero_mul,add_zero] <;> rfl

theorem execute_mask (a : Bool) (s : Head) (g l r : List Bool) :
    let z := forkHeads (fun _ b => a && b) s g l r
    execute (.mask a) s g l r = {z with work := z.work+s.live.length} := by
  simp only [execute_eq,gates,one_mul] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.execute_copy
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.execute_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.execute_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.execute_last
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.execute_mask
