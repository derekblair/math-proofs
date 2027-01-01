import URMForestProducer

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
open Linker.Producer
variable {b : ℕ}

def nodeGates (m : ℕ) (t : Tree b) := scans m (twice Raw.gates) t

theorem table_gates (m : ℕ) (t : Tree b) :
    twice Raw.gates (keys m t) ≤ (keys m t).length * (2*Raw.gateLimit b) := by
  let xs := keys m t
  have cost : (xs.map Raw.gates).sum ≤ xs.length * Raw.gateLimit b := by
    calc
      (xs.map Raw.gates).sum ≤ (xs.map fun _ => Raw.gateLimit b).sum :=
        List.sum_le_sum fun u hu => Raw.gates_bound u (label_good u (rows_good m t u hu))
      _ = xs.length * Raw.gateLimit b := by simp
  rw [twice,mul_left_comm _ 2 (Raw.gateLimit b)]
  exact Nat.mul_le_mul_left 2 cost

theorem node_rows (m : ℕ) (t : Tree b) :
    nodeGates m t ≤ scans m List.length t * (2*Raw.gateLimit b) := by
  cases t with
  | empty => simp only [nodeGates,scans,zero_mul,le_refl]
  | add _ t | drop _ t | edge _ _ _ _ _ t => exact table_gates m t
  | join l r =>
    simp only [nodeGates,scans,add_mul,mul_assoc]
    exact Nat.add_le_add (table_gates m l) (Nat.mul_le_mul_left _ (table_gates m r))

theorem node_bound (m : ℕ) (t : Tree b) :
    nodeGates m t ≤ 4*Raw.gateLimit b * 2^attemptBits b := by
  have cap (c : Tree b) : (keys m c).length ≤ 2^attemptBits b :=
    (stored_visits m c).trans ((localVisits_le (base m : Word m) c).trans (attempts_power b))
  have count : scans m List.length t ≤ 2^attemptBits b + 2^attemptBits b := by
    cases t with
    | empty => exact Nat.zero_le _
    | add _ t | drop _ t | edge _ _ _ _ _ t => exact (cap t).trans (Nat.le_add_right _ _)
    | join l r =>
      have pairs := (pairs_visits m (.join l r)).trans
        ((localVisits_le (base m : Word m) (.join l r)).trans (attempts_power b))
      exact Nat.add_le_add (cap l) pairs
  exact (node_rows m t).trans ((Nat.mul_le_mul_right _ count).trans (le_of_eq (by ring)))

theorem total_mul (p : Tree b → ℕ) (k : ℕ) (t : Tree b) :
    total (fun c => p c * k) t = total p t * k := by
  induction t <;> simp_all only [total,add_mul]

/-- Two passes per occurrence and at most two occurrences per
visit in aggregate. A join with an empty right side may still read
its entire left tape, so the visit estimate is for the whole tree. -/
theorem tree_gates (m : ℕ) (t : Tree b) :
    total (nodeGates m) t ≤ total (localVisits (base m : Word m)) t * (4*Raw.gateLimit b) := by
  have cost := total_le (nodeGates m) (fun c => scans m List.length c * (2*Raw.gateLimit b))
    (node_rows m) t
  rw [total_mul (scans m List.length)] at cost
  have count := (Nat.le_add_right _ _).trans (scans_visits m t)
  exact cost.trans ((Nat.mul_le_mul_right _ count).trans (le_of_eq (by ring)))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.table_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.node_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.node_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.total_mul
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.tree_gates
