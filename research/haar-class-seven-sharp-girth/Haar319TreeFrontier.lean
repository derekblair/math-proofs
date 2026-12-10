import Haar319Tree

namespace Haar319Row
abbrev FrontierNode := RowState × Nat × Nat

/-- The exact binary frontier, with the row, previous port and index prefix
carried in each node. -/
def treeFrontier (s : RowState) (prev index : Nat) : Nat → List FrontierNode
  | 0 => [(s,prev,index)]
  | d+1 =>
    let c0 := nextPort prev 0
    let c1 := nextPort prev 1
    treeFrontier (applyPort s c0) c0 (2*index) d ++
      treeFrontier (applyPort s c1) c1 (2*index+1) d

theorem frontier_exact_length (s : RowState) (prev index depth : Nat) :
    (treeFrontier s prev index depth).length = 2^depth := by
  induction depth generalizing s prev index with
  | zero => rfl
  | succ d ih => simp [treeFrontier, ih, Nat.pow_succ, Nat.mul_two]

/-- Verifying an exhaustive frontier with the same global owner table
is equivalent to running an unsplit verifier. -/
theorem treeCheck_split (shift whereAt : Nat → Nat) (s : RowState)
    (prev index d k : Nat) :
    treeCheck shift whereAt s prev index (d+k) =
      (treeFrontier s prev index d).all
        (fun n => treeCheck shift whereAt n.1 n.2.1 n.2.2 k) := by
  induction d generalizing s prev index with
  | zero => simp [treeFrontier]
  | succ d ih => simp [treeFrontier, treeCheck, Nat.succ_add, List.all_append, ih]

#print axioms frontier_exact_length
#print axioms treeCheck_split
end Haar319Row
