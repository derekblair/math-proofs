import URMTableChildCost
import URMTableRawVisits
import URMValueCalls

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
open Linker.Producer URMChoice
variable {b : ℕ} {R : Type} [CommRing R]

def rightRows (m : ℕ) : Tree b → ℕ
  | .join _ r => (keys m r).length
  | _ => 0

def pairRows (m : ℕ) : Tree b → ℕ
  | .join l r => (keys m l).length * (keys m r).length
  | _ => 0

/-- Every non-root table occurs once as a first child or as a right
child. The latter contributes its actual repeated scans separately. -/
theorem row_balance (m : ℕ) (t : Tree b) :
    total (scans m List.length) t + (keys m t).length + total (rightRows m) t =
      total (fun c => (keys m c).length) t + total (pairRows m) t := by
  induction t <;> simp_all only [total,scans,rightRows,pairRows] <;> omega

theorem charge_lower (xs : Rows (State b) R) (cost : State b → ℕ) (n : ℕ)
    (h : ∀ u, n ≤ cost u) : xs.length*n ≤ charge xs cost := by
  calc
    xs.length*n = (xs.map fun _ => n).sum := by simp
    _ ≤ charge xs cost := by
      unfold charge
      exact List.sum_le_sum fun x _ => h x.1

/-- A zero assignment is among the candidate codes even if all
assignments are rejected. No lower bound on the table sizes is used. -/
theorem pairs_visits (m : ℕ) (t : Tree b) :
    pairRows m t ≤ localVisits (base m : Word m) t := by
  cases t with
  | join l r =>
    simp only [pairRows,keys,List.length_map,localVisits]
    apply charge_lower
    intro u
    simpa only [mul_one] using
      charge_lower (table (compile (base m : Word m) r))
        (fun v => joinVisits u.2.2 v.2.2) 1 (fun v => CodeGen.join_pos u.2.2 v.2.2)
  | _ => exact Nat.zero_le _

theorem stored_visits (m : ℕ) (t : Tree b) :
    (keys m t).length ≤ localVisits (base m : Word m) t := by
  let X := (base m : Word m)
  rw [keys,List.length_map,table_incoming]
  have hits := best_length (incoming (compile X t))
  apply le_trans _ (Raw.incoming_visits X t)
  exact (Nat.le_add_left _ _).trans (le_of_eq hits)

theorem total_le (p q : Tree b → ℕ) (h : ∀ t, p t ≤ q t) (t : Tree b) :
    total p t ≤ total q t := by
  induction t with
  | empty => exact h .empty
  | add x t ih => exact Nat.add_le_add ih (h (.add x t))
  | drop x t ih => exact Nat.add_le_add ih (h (.drop x t))
  | edge x y r a w t ih => exact Nat.add_le_add ih (h (.edge x y r a w t))
  | join l r il ir => exact Nat.add_le_add (Nat.add_le_add il ir) (h (.join l r))

theorem scans_visits (m : ℕ) (t : Tree b) :
    total (scans m List.length) t + (keys m t).length ≤
      2 * total (localVisits (base m : Word m)) t := by
  have stored := total_le (fun c : Tree b => (keys m c).length) _ (stored_visits m) t
  have pairs := total_le (pairRows m) _ (pairs_visits m) t
  have balance := row_balance m t
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.row_balance
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.charge_lower
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.pairs_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.stored_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.total_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.scans_visits
