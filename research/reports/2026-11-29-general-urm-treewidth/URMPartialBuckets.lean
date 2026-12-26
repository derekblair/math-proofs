import URMTermBudget

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice URMTreewidth
variable {R : Type} [CommRing R] {b : ℕ} {X : R}

theorem unit_cost {p : State b × Value R} {d : Fin b → Bool} {w : ℤ}
    (h : Contribution p d w 1) : Terms X 1 p.2.2 := by
  obtain ⟨i,eq⟩ := h.factor
  rw [eq]
  simpa only [pow_zero] using Terms.atom (X := X) i 0

theorem edge_cost (X : R) (x y : Fin b) (r a : Bool) (w : ℤ) (u : State b) :
    Cheap X 1 (edge X x y r a w u) := by
  intro p hp
  rcases edge_contribution X x y r a w u hp with ⟨_,step⟩|⟨_,_,_,step⟩
  · exact unit_cost step
  · obtain ⟨i,eq⟩ := step.factor
    rw [eq]
    simpa only [pow_one] using Terms.atom (X := X) i 1

theorem branch_cost (X : R) (u v : State b) : Cheap X 1 (join u v) :=
  fun _ hp => unit_cost (join_contribution u v hp).2

theorem history_cost (X : R) (t : Tree b) : Cheap X 1 (histories (compile X t)) := by
  induction t with
  | empty =>
    intro p hp
    rw [compile,histories,List.mem_singleton] at hp
    subst p
    simpa only [pow_zero,one_mul] using Terms.atom (X := X) 0 0
  | add x t ih =>
    rw [compile,histories]
    exact ih.bind (m := 1) (g := introduce x) (fun u _ hp => unit_cost (intro_contribution x u hp))
  | drop x t ih =>
    rw [compile,histories]
    exact ih.bind (m := 1) (g := forget x) (fun u _ hp => unit_cost (drop_contribution x u hp))
  | edge x y r a w t ih =>
    rw [compile,histories]
    exact ih.bind (edge_cost X x y r a w)
  | join l r left right =>
    rw [compile,histories]
    exact left.bind (m := 1) (g := fun u => bindRows (histories (compile X r)) (join u)) (fun u => right.bind (branch_cost X u))

def budget (t : Tree b) := branches b ^ total (fun _ => 1) t

theorem table_cost (X : R) (t : Tree b) : Cheap X (budget t) (table (compile X t)) := by
  have all := (history_cost X t).stored (table_distinct (compile X t))
    (fun k => table_exact _ (probe k))
  intro p hp
  exact (all p hp).grow (by rw [mul_one]; exact history_length X t)

theorem more_budget (t : Tree b) : budget t ≤ budget t * branches b :=
  le_mul_of_one_le_right (Nat.zero_le _) (le_trans (by decide : 1 ≤ 2) (two_branches b))

/-- Products of child entries and a branch factor are bounded before
the winning keys and scores are known. -/
theorem incoming_cost (X : R) (t : Tree b) : Cheap X (budget t) (incoming (compile X t)) := by
  cases t with
  | empty =>
    intro p hp
    have h : Terms X 1 p.2.2 := history_cost X (.empty : Tree b) p hp
    exact h.grow (by
      rw [budget,total,pow_one]
      exact le_trans (by decide : 1 ≤ 2) (two_branches b))
  | add x t =>
    rw [compile,incoming]
    intro p hp
    have h := (table_cost X t).bind (m := 1) (g := introduce x)
      (fun u _ hu => unit_cost (intro_contribution x u hu))
    exact (h p hp).grow (by simp only [mul_one,budget,total,pow_succ]; exact more_budget t)
  | drop x t =>
    rw [compile,incoming]
    intro p hp
    have h := (table_cost X t).bind (m := 1) (g := forget x)
      (fun u _ hu => unit_cost (drop_contribution x u hu))
    exact (h p hp).grow (by simp only [mul_one,budget,total,pow_succ]; exact more_budget t)
  | edge x y r a w t =>
    rw [compile,incoming]
    intro p hp
    have h := (table_cost X t).bind (edge_cost X x y r a w)
    exact (h p hp).grow (by simp only [mul_one,budget,total,pow_succ]; exact more_budget t)
  | join l r =>
    rw [compile,incoming]
    intro p hp
    have h := (table_cost X l).bind (g := fun u => bindRows (table (compile X r)) (join u))
      (fun u => (table_cost X r).bind (branch_cost X u))
    refine (h p hp).grow ?_
    simp only [mul_one,budget,total]
    rw [pow_succ,pow_add]
    exact le_mul_of_one_le_right (Nat.zero_le _) (le_trans (by decide : 1 ≤ 2) (two_branches b))

def stateBits (b : ℕ) := (Nat.log 2 (b+1)+3)*(15*b+2)

theorem states_power (b : ℕ) : states b ≤ 2^(stateBits b) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b+1)
  have base : 4*b+2 ≤ 2^(Nat.log 2 (b+1)+3) := by
    rw [show Nat.log 2 (b+1)+3 = Nat.log 2 (b+1)+1+2 by omega,pow_add]
    omega
  rw [stateBits,pow_mul]
  exact Nat.pow_le_pow_left base _

def attemptBits (b : ℕ) := stateBits b + (stateBits b + branchBits b)

theorem attempts_power (b : ℕ) : attempts b ≤ 2^(attemptBits b) := by
  rw [attemptBits,pow_add,pow_add]
  exact Nat.mul_le_mul (states_power b) (Nat.mul_le_mul (states_power b) (branch_power b))

/-- Every intermediate bucket visited by the right-to-left collect.
The prefix still waiting to be inserted can have arbitrary length. -/
theorem partial_bits {V : Type} [DecidableEq V] {t : ℕ} (a : Input V)
    (td : NiceTD V) (f : V → Fin (t+1)) (i : ℕ)
    (p : State (t+1) × Value Poly)
    (hp : p ∈ collect ((incoming (compile Polynomial.X (schedule a td f))).drop i)) (k : ℕ) :
    (p.2.2.coeff k).natAbs <
      2^(attemptBits (t+1) + (branchBits (t+1) * td.nodeCount + 1)) := by
  let tree := schedule a td f
  have h := (incoming_cost (Polynomial.X : Poly) tree).partial_collect i p hp
  apply (term_coefficient h k).trans_lt
  rw [pow_add]
  have small : budget tree < 2^(branchBits (t+1) * td.nodeCount + 1) := by
    rw [budget,show total (fun _ => 1) tree = td.nodeCount from schedule_nodes a td f]
    exact history_power _ _
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ((incoming_length (Polynomial.X : Poly) tree).trans (attempts_power _)))
    (Nat.mul_lt_mul_of_pos_left small (by positivity))

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.unit_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.edge_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.branch_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.table_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.more_budget
#print axioms URMForestLift.Reduction.Summary.Bits.Program.incoming_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.states_power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.attempts_power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.partial_bits
