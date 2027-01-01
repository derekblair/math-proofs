import URMStreamTagLink
import URMTableTagPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
open KeyBits.Canon Linker.Producer
variable {b w n m k : ℕ}

/-- Charge every payload in the script, a bound on the tasks
actually zipped at each node. A join contributes each child once. -/
def scriptCharge (f : Payload b → ℕ) : Linker.Script b w n m → ℕ
  | .leaf us _ => (us.map f).sum
  | .one x us _ => scriptCharge f x + (us.map f).sum
  | .two x y us _ => scriptCharge f x + scriptCharge f y + (us.map f).sum

theorem description_charge (f : Payload b → ℕ) (q : Tree b → ℕ)
    (localEq : ∀ t, ((Linker.rawInput m t).map f).sum = q t)
    (n : ℕ) (o : Outline b k) :
    scriptCharge f (description n m o) = total q (openTree o) := by
  induction o <;> simp_all only [description,scriptCharge,openTree,total,localEq]

theorem description_tests (n m : ℕ) (o : Outline b k) :
    scriptCharge tagChecks (description n m o) =
      total (fun t => count (rawStates m t)) (openTree o) := by
  apply description_charge
  intro t
  simp only [← raw_payloads,List.map_map,Function.comp_def,count]

theorem description_gates (n m : ℕ) (o : Outline b k) :
    scriptCharge cost (description n m o) =
      total (fun t => 5*depth b*count (rawStates m t)) (openTree o) := by
  apply description_charge
  intro t
  rw [← raw_payloads]
  exact cost_sum _ (Raw.labels_good m t)

/-- The three-generation charge in the traversal includes one
full linker reservation on the very description it writes. -/
theorem three_charges (n m : ℕ) (o : Outline b k) :
    total (nodeGates m) (openTree o) = 3*scriptCharge cost (description n m o) := by
  rw [description_gates,mul_comm 3,← Child.total_mul]
  have same : nodeGates (b := b) m =
      (fun t => 5*depth b*count (rawStates m t)*3) := by
    funext t
    unfold nodeGates
    ring
  rw [same]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.description_charge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.description_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.description_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.three_charges
