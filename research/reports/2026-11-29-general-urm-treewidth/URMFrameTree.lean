import URMFrameVisits
import URMWidthCalls

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits.Canon Linker.Producer URMChoice
variable {b : ℕ}

/-- The sums use driver costs on the actual node data, with
one invocation for each repeated occurrence at a join. -/
def work (m : ℕ) (t : Tree b) :=
  total (stackCost m) t + total (listCost m) t + total (Child.scans m childCost) t

theorem stack_le (m : ℕ) (t : Tree b) :
    stackCost m t ≤ (rawStates m t).length * allowance b +
      collectionTests (base m : Word m) t * allowance b := by
  rw [stackCost_eq]
  exact Nat.add_le_add (rawCost_le _ (Raw.labels_good m t))
    (collection_le _ (incoming_good (base m : Word m) t))

theorem total_add (f g : Tree b → ℕ) (t : Tree b) :
    total (fun c => f c + g c) t = total f t + total g t := by
  induction t <;> simp_all only [total] <;> omega

theorem work_le (m : ℕ) (t : Tree b) :
    work m t ≤ WidthBank.calls m t * allowance b := by
  let count := fun c : Tree b => (rawStates m c).length
  let tests : Tree b → ℕ := collectionTests (base m : Word m)
  have stack := Child.total_le (stackCost m)
    (fun c => count c * allowance b + tests c * allowance b) (stack_le m) t
  have script := Child.total_le (listCost m) (fun c => count c * allowance b)
    (fun c => by rw [listCost_eq]; exact rawCost_le _ (Raw.labels_good m c)) t
  have child := Child.total_le (Child.scans m childCost)
    (fun c => Child.scans m List.length c * (2*allowance b)) (children_le m) t
  rw [total_add (fun c => count c * allowance b) (fun c => tests c * allowance b),
    Child.total_mul count,Child.total_mul tests] at stack
  rw [Child.total_mul count] at script
  rw [Child.total_mul (Child.scans m List.length)] at child
  unfold work
  apply (Nat.add_le_add (Nat.add_le_add stack script) child).trans
  unfold WidthBank.calls Dispatch.emitted Dispatch.scanned WidthBank.inspected
  dsimp only [count,tests]
  exact le_of_eq (by ring)

def limit (b N : ℕ) := 7*N*allowance b * 2^(attemptBits b+attemptBits b)

theorem tree_le (m : ℕ) (t : Tree b) :
    work m t ≤ limit b (total (fun _ => 1) t) := by
  apply (work_le m t).trans
  exact (Nat.mul_le_mul_right _ (WidthBank.calls_le m t)).trans (le_of_eq (by unfold limit; ring))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.stack_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.total_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.work_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.tree_le
