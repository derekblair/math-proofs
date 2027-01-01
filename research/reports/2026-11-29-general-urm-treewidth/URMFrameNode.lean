import URMFrameReturn
import URMFrameSeries
import URMStreamTagReserve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits KeyBits.Canon Linker Linker.Producer Linker.Template URMChoice
variable {b k : ℕ}

/-- The two raw passes use different tapes. One pops a pile and
inserts normalized rows. The other reads a counted description. -/
def stackCost (m : ℕ) (t : Tree b) :=
  (rawRun b (marks b) (pile (rawStates m t) [false])).cost

def listCost (m : ℕ) (t : Tree b) :=
  (group (fun _ _ => ()) [] [] (marks b)
    ((series (payloadField b)).write (rawInput m t)) ()).cost

def prefixCost (m : ℕ) (t : Tree b) :=
  collectionSum payment (incoming (compile (base m : Word m) t))

theorem stackCost_eq (m : ℕ) (t : Tree b) :
    stackCost m t = rawCost (rawStates m t) + prefixCost m t := by
  let X := (base m : Word m)
  have good : Sound (mapKeys labelOf (rawRows X t)) := by
    rw [incoming_labels]
    exact incoming_good X t
  have e := rawRun_eq (rawRows X t) good
  dsimp only at e
  rw [incoming_labels] at e
  exact congrArg Loop.cost e

theorem small_input (m : ℕ) (t : Tree b) : ∀ p ∈ rawInput m t, small p := by
  rw [← raw_payloads]
  intro p hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have h := Raw.labels_good m t u hu
  exact ⟨h.2.1,h.2.2.1⟩

theorem listCost_eq (m : ℕ) (t : Tree b) :
    listCost m t = rawCost (rawStates m t) := by
  have h := group_eq (fun _ _ => ()) (rawInput m t) (small_input m t) [] [] [] ()
  rw [List.append_nil] at h
  rw [listCost,h]
  simp only [← raw_payloads,List.map_map,rawCost,payment,Function.comp_def]

theorem script_eq (n m : ℕ) (o : Outline b k) :
    Tags.scriptCharge rate (description n m o) = total (listCost m) (openTree o) := by
  apply Tags.description_charge
  intro t
  simp only [listCost_eq,← raw_payloads,List.map_map,rawCost,payment,Function.comp_def]

def childCost (us : List (Program.State b)) :=
  (roundTrip (fun _ _ => ()) (marks b) (TableTape.pack us) ()).cost

theorem childCost_eq (m : ℕ) (t : Tree b) :
    childCost (keys m t) = Child.twice payment (keys m t) := by
  have h := roundTrip_eq (fun _ _ => ()) (keys m t) (rows_good m t) [] ()
  simp only [List.append_nil] at h
  rw [childCost,h]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.stackCost_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.small_input
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.listCost_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.script_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.childCost_eq
