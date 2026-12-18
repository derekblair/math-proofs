import Std
namespace RepeatBridge

theorem clique_imbalance_improves (z o : Nat) (h : z+1 ≤ o) :
    z * o ≤ (z+1)*(o-1) := by
  rcases o with _ | o
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ, Nat.succ_mul]
    omega

theorem pair_parity_a (i j : Nat) (h : i ≤ j) :
    (i % 2 = j % 2) ↔ ((j-i) % 2 = 0) := by omega

#print axioms clique_imbalance_improves
#print axioms pair_parity_a
end RepeatBridge
