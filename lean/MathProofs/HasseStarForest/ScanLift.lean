import MathProofs.HasseStarForest.TrialSearch
import MathProofs.HasseStarForest.ChineseRemainder

namespace HasseStarForest.PrimeSearch
open ChineseRemainder

variable (b k : ℕ)

theorem pairwise : (List.finRange k).Pairwise (Function.onFun Nat.Coprime (selected b k)) := by
  apply (List.nodup_finRange k).pairwise_of_forall_ne
  intro i _ j _ h
  exact (Nat.coprime_primes ((selected_spec b k).1 i) ((selected_spec b k).1 j)).mpr
    (fun e => h ((selected_spec b k).2.1 e))

/-- Executable CRT on the first k primes found, given a residue function. -/
def lift (r : Fin k → ℕ) : ℕ :=
  (Nat.chineseRemainderOfList r (selected b k) (List.finRange k) (pairwise b k)).val

theorem lift_eq (r : Fin k → ℕ) :
    lift b k r = crtLift (selected b k) r (selected_spec b k).1 (selected_spec b k).2.1 := by
  apply eq_crtLift
  · have h := Nat.chineseRemainderOfList_lt_prod r (selected b k) (List.finRange k)
      (pairwise b k) (fun i _ => ((selected_spec b k).1 i).ne_zero)
    rw [Fin.prod_univ_def]
    exact h
  · intro i
    exact (Nat.chineseRemainderOfList r (selected b k) (List.finRange k)
      (pairwise b k)).property i (by simp)

theorem lift_bits (r : Fin k → ℕ) :
    lift b k r < 2 ^ (k * (bound b k).size) := by
  rw [lift_eq, Nat.mul_comm k (bound b k).size, pow_mul 2 (bound b k).size k]
  apply (crtLift_lt _ _ _ _).trans_le
  rw [← show (∏ _ : Fin k, 2 ^ (bound b k).size) = (2 ^ (bound b k).size)^k by simp]
  exact Finset.prod_le_prod fun i _ =>
    ((selected_spec b k).2.2.2 i).trans (Nat.lt_size_self _).le

end HasseStarForest.PrimeSearch
