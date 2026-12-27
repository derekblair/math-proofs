import URMTableChildPrice
import URMCodeAllowance

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
open KeyBits KeyBits.Canon Linker.Producer
variable {b : ℕ}

/-- A raw generation shared by two writers, then one generation
for collection and a reserve for one more at the linker. -/
def nodeGates (m : ℕ) (t : Tree b) := 5*depth b*(3*count (rawStates m t))
def gateLimit (b : ℕ) := 5*depth b*(3*(6*b+2))

theorem cost_sum (xs : List (State b)) (good : ∀ u ∈ xs, Good (labelOf u)) :
    ((xs.map payload).map cost).sum = 5*depth b*count xs := by
  induction xs with
  | nil => simp [count]
  | cons u us ih =>
    have h := good u (by simp)
    have width : fieldWidth b u.1 u.2.1 = depth b :=
      CodeGen.field_eq h.2.1 h.2.2.1
    have head : cost (payload u) = 5*depth b*tagChecks (payload u) := by
      simp only [cost,payload,width]
    have tail := ih (fun v hv => good v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons,count_cons,tail,head,mul_add]

theorem node_rows (m : ℕ) (t : Tree b) :
    nodeGates m t ≤ (rawStates m t).length * gateLimit b := by
  let xs := rawStates m t
  have size : count xs ≤ xs.length*(6*b+2) := by
    calc
      count xs ≤ (xs.map fun _ => 6*b+2).sum := by
        unfold count
        refine List.sum_le_sum fun u hu => ?_
        have good := Raw.labels_good m t u hu
        have left : u.1 ≤ 3*b := good.2.1
        have right : u.2.1 ≤ 3*b := good.2.2.1
        simp only [tagChecks,payload]
        omega
      _ = xs.length*(6*b+2) := by simp
  unfold nodeGates gateLimit
  exact (Nat.mul_le_mul_left (5*depth b) (Nat.mul_le_mul_left 3 size)).trans
    (le_of_eq (by dsimp only [xs]; ring))

theorem node_bound (m : ℕ) (t : Tree b) :
    nodeGates m t ≤ gateLimit b * 2^attemptBits b := by
  rw [mul_comm (gateLimit b)]
  exact (node_rows m t).trans (Nat.mul_le_mul_right _ (Raw.raw_length m t))

theorem tree_gates (m : ℕ) (t : Tree b) :
    total (nodeGates m) t ≤ total (localVisits (base m : Word m)) t * gateLimit b := by
  rw [← Child.total_mul]
  exact Child.total_le _ _ (fun c =>
    (node_rows m c).trans (Nat.mul_le_mul_right _ (Raw.emissions_visits m c))) t

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.cost_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.node_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.node_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.tree_gates
