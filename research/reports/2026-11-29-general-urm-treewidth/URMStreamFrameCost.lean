import URMStreamFrameRows
import URMStreamTagReserve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open KeyBits.Canon Linker Linker.Template Linker.Producer
open TableTape.Tags (scriptCharge description_charge)
variable {b w n m k : ℕ}

def Fits : Script b w n m → Prop
  | .leaf us _ => bounded us
  | .one c us _ => Fits c ∧ bounded us
  | .two l r us _ => Fits l ∧ Fits r ∧ bounded us

theorem input_bounded (m : ℕ) (t : Tree b) : bounded (rawInput m t) := by
  rw [← raw_payloads]
  intro p hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have h := TableTape.Raw.labels_good m t u hu
  exact ⟨h.2.1,h.2.2.1⟩

theorem description_fits (n m : ℕ) (o : Outline b k) : Fits (description n m o) := by
  induction o <;> simp_all only [description,Fits,input_bounded,and_self]

/-- Every raw occurrence is read once in forward order. The two
sums are identical to the reverse stack drain, even on duplicates. -/
theorem description_gates (n m : ℕ) (o : Outline b k) :
    scriptCharge gates (description n m o) = total (TableTape.Raw.nodeCost m) (openTree o) := by
  apply description_charge
  intro t
  rw [← raw_payloads,List.map_map] <;> rfl

theorem description_carries (n m : ℕ) (o : Outline b k) :
    scriptCharge carries (description n m o) = total (TableTape.Raw.nodeTests m) (openTree o) := by
  apply description_charge
  intro t
  rw [← raw_payloads,List.map_map] <;> rfl

theorem script_carries (data : Script b w n m) :
    scriptCharge carries data ≤ (tape data).length := by
  induction data with
  | leaf us xs =>
    have h := group_carries us
    simp only [scriptCharge,tape,List.length_cons,List.length_append]
    omega
  | one c us xs ih =>
    have h := group_carries us
    simp only [scriptCharge,tape,List.length_cons,List.length_append]
    omega
  | two l r us xs il ir =>
    have h := group_carries us
    simp only [scriptCharge,tape,List.length_cons,List.length_append]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.input_bounded
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.description_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.description_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.description_carries
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.script_carries
