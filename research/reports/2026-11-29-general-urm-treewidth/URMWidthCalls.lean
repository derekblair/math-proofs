import URMDispatchBudget
import URMTableWordPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
open Linker.Producer URMChoice
variable {b : ℕ} {R : Type}

/-- One initialization per record inspected, including the final
hit, with no charge for the following records or the table stop. -/
theorem prefix_cost (u : State b) (xs : Rows (State b) R) :
    probeSum (fun _ => cost b) u xs = probes u xs * cost b := by
  induction xs with
  | nil => simp [probeSum,probes]
  | cons p xs ih =>
    obtain ⟨v,x⟩ := p
    by_cases h : u = v
    · simp only [probeSum,probes,if_pos h,add_zero,one_mul]
    · simp only [probeSum,probes,if_neg h,ih,Nat.succ_mul,add_comm]

theorem collection_cost [CommRing R] (xs : Rows (State b) R) :
    collectionSum (fun _ => cost b) xs = comparisons xs * cost b := by
  induction xs with
  | nil => simp [collectionSum,comparisons]
  | cons p xs ih =>
    obtain ⟨u,x⟩ := p
    rw [collectionSum,comparisons,ih,prefix_cost,add_mul]

def inspected (m : ℕ) (t : Tree b) := total (collectionTests (base m : Word m)) t

theorem inspected_le (m : ℕ) (t : Tree b) :
    inspected m t ≤ total (fun _ => 1) t * 2^(attemptBits b + attemptBits b) := by
  unfold inspected
  apply total_bound
  intro c
  rw [pow_add]
  exact (collection_bound (base m : Word m) c).trans
    (Nat.mul_le_mul (attempts_power b) (Assembly.states_attempt_power b))

/-- Raw pop and description read, both passes on each child
occurrence, then all first-hit prefixes. No sharing is assumed. -/
def calls (m : ℕ) (t : Tree b) :=
  2*(Dispatch.emitted m t + Dispatch.scanned m t) + inspected m t

theorem calls_le (m : ℕ) (t : Tree b) :
    calls m t ≤ 7*(total (fun _ => 1) t * 2^(attemptBits b + attemptBits b)) := by
  obtain ⟨e,s⟩ := Dispatch.counts_le m t
  have v : Dispatch.visits m t ≤ total (fun _ => 1) t * 2^(attemptBits b + attemptBits b) :=
    (visits_bound (base m : Word m) t).trans (Nat.mul_le_mul_left _
      ((attempts_power b).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _))))
  have i := inspected_le m t
  unfold calls
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.prefix_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.collection_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.inspected_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.calls_le
