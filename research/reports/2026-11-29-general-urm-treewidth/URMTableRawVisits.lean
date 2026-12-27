import URMForestJoin
import URMTableRawPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open KeyBits.Canon Linker.Producer URMChoice
variable {b : ℕ} {R : Type} [CommRing R]

/-- Charge each child position at its own allowance, without
replacing the number of codes by a common worst case. -/
theorem bind_visits (xs : Rows (State b) R) (g : State b → Rows (State b) R)
    (visits : State b → ℕ) (ok : ∀ u, (g u).length ≤ visits u) :
    (bindRows xs g).length ≤ charge xs visits := by
  rw [bindRows,List.length_flatMap,charge]
  exact List.sum_le_sum fun x _ => by
    simp only [URMChoice.extend,List.length_map]
    exact ok x.1

theorem incoming_visits (X : R) (t : Tree b) :
    (incoming (compile X t)).length ≤ localVisits X t := by
  cases t with
  | empty => exact le_rfl
  | add x t =>
    rw [compile,incoming,localVisits]
    apply bind_visits
    intro u
    simp only [introduce]
    split
    · exact Nat.zero_le _
    · simp only [List.length_cons,List.length_map,insertCodes,enumerate_length,introVisits]
      exact Nat.add_le_add_right (Finset.card_le_univ (Introduce.cells u.2.2)) _
  | drop x t =>
    rw [compile,incoming,localVisits]
    refine (bind_visits (table (compile X t)) (forget x) (fun _ => 1) ?_).trans
      (by simp [charge])
    intro u
    rw [forget,List.length_map]
    exact option_length _
  | edge x y r a w t =>
    rw [compile,incoming,localVisits]
    refine (bind_visits (table (compile X t)) (edge X x y r a w) (fun _ => 2) ?_).trans
      (by simp [charge,mul_comm])
    intro u
    have left := option_length (Edge.branch u.2.2 x y false)
    have right := option_length (Edge.branch u.2.2 x y true)
    cases r <;> cases a <;>
      simp only [edge,Bool.false_eq_true,if_true,if_false,List.length_append,
        List.length_nil,List.length_map] <;> omega
  | join l r =>
    rw [compile,incoming,localVisits]
    apply bind_visits
    intro u
    apply bind_visits
    intro v
    rw [Program.join,List.length_map]
    exact (List.length_filterMap_le ..).trans (codes_le u.2.2 v.2.2)

/-- Every raw occurrence, including each duplicate, comes from
a visit. No visit can emit more than one record. -/
theorem emissions_visits (m : ℕ) (t : Tree b) :
    (rawStates m t).length ≤ localVisits (base m : Word m) t := by
  let X := (base m : Word m)
  have len := congrArg List.length (incoming_labels X t)
  simp only [mapKeys,List.length_map] at len
  rw [rawStates,List.length_map,len]
  exact incoming_visits X t

theorem nodeCost_visits (m : ℕ) (t : Tree b) :
    nodeCost m t ≤ localVisits (base m : Word m) t * gateLimit b :=
  (nodeCost_rows m t).trans (Nat.mul_le_mul_right _ (emissions_visits m t))

theorem total_visits (m : ℕ) (t : Tree b) :
    total (nodeCost m) t ≤ total (localVisits (base m : Word m)) t * gateLimit b := by
  induction t with
  | empty => exact nodeCost_visits m .empty
  | add x t ih =>
    simp only [total,add_mul]
    exact Nat.add_le_add ih (nodeCost_visits m _)
  | drop x t ih =>
    simp only [total,add_mul]
    exact Nat.add_le_add ih (nodeCost_visits m _)
  | edge x y r a w t ih =>
    simp only [total,add_mul]
    exact Nat.add_le_add ih (nodeCost_visits m _)
  | join l r il ir =>
    simp only [total,add_mul]
    exact Nat.add_le_add (Nat.add_le_add il ir) (nodeCost_visits m _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.bind_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.incoming_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.emissions_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.nodeCost_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.total_visits
