import URMDispatchCount

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open Linker.Producer KeyBits KeyBits.Canon
variable {b k : ℕ}

def lanes (u : State b) := rowWidth b u.1 u.2.1
def rawLanes (m : ℕ) (t : Tree b) := ((rawStates m t).map lanes).sum

/-- Raw and child readers write a port and advance for each fixed
bit. Description ports are already charged by the fused reader. -/
def portWork (m : ℕ) (t : Tree b) :=
  2*(total (rawLanes m) t + total (Child.scans m (Child.twice lanes)) t)

theorem lane_bound (us : List (State b)) (ok : ∀ u ∈ us, Good (labelOf u)) :
    (us.map lanes).sum ≤ us.length * CodeGen.rowLimit b := by
  calc
    _ ≤ (us.map fun _ => CodeGen.rowLimit b).sum := by
      apply List.sum_le_sum
      intro u hu
      have h := ok u hu
      exact CodeGen.row_bound (n := u.1) (m := u.2.1) h.2.1 h.2.2.1
    _ = _ := by simp

theorem stored_lanes (m : ℕ) (t : Tree b) :
    Child.twice lanes (keys m t) ≤ (keys m t).length * (2*CodeGen.rowLimit b) := by
  rw [Child.twice,mul_left_comm _ 2 (CodeGen.rowLimit b)]
  exact Nat.mul_le_mul_left 2 (lane_bound _ (fun u hu => Child.label_good u (rows_good m t u hu)))

theorem scan_lanes (m : ℕ) (t : Tree b) :
    Child.scans m (Child.twice lanes) t ≤
      Child.scans m List.length t * (2*CodeGen.rowLimit b) := by
  cases t with
  | empty => simp only [Child.scans,zero_mul,le_refl]
  | add _ t | drop _ t | edge _ _ _ _ _ t => exact stored_lanes m t
  | join l r =>
    simp only [Child.scans,add_mul,mul_assoc]
    exact Nat.add_le_add (stored_lanes m l) (Nat.mul_le_mul_left _ (stored_lanes m r))

theorem portWork_le (m : ℕ) (t : Tree b) :
    portWork m t ≤ (emitted m t + 2*scanned m t) * (2*CodeGen.rowLimit b) := by
  have raw := Child.total_le (rawLanes m)
    (fun c : Tree b => (rawStates m c).length * CodeGen.rowLimit b)
    (fun c => lane_bound _ (Raw.labels_good m c)) t
  have child := Child.total_le (Child.scans m (Child.twice lanes))
    (fun c : Tree b => Child.scans m List.length c * (2*CodeGen.rowLimit b)) (scan_lanes m) t
  rw [Child.total_mul (fun c : Tree b => (rawStates m c).length)] at raw
  rw [Child.total_mul (Child.scans m List.length)] at child
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add raw child)).trans
    (le_of_eq (by unfold emitted scanned; ring))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.lane_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.stored_lanes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.scan_lanes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.portWork_le
