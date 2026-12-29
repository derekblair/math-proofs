import MathProofs.DyadicRank.StoredQuotPanel

/-! An exact preflight. Each distinct middle vertex is charged
one product of restricted degrees, even when its endpoints agree. -/
namespace DyadicRank.StoredQuot
open Finset
open MomentTwin (Maps)
open Route (Input)
open Sieve.Pinned (sources walks)
open Sieve.Pinned.Discovery (keys ids prepare expand_length keys_spec)
variable {n : ℕ}

theorem count_eq (N : Input n) (C : Maps n) :
    count N C = ∑ a, (sources N a ∩ (reps C.left).toFinset).card *
      ((N a).toFinset ∩ (reps C.right).toFinset).card := by
  rw [count,measure,← List.sum_toFinset _ (List.nodup_finRange n),ids]
  simp only [restrict_length,turn_set]

theorem count_le (N : Input n) (C : Maps n) : count N C ≤ walks N := by
  rw [count_eq]
  exact sum_le_sum fun _ _ => Nat.mul_le_mul (card_le_card inter_subset_left)
    (card_le_card inter_subset_left)

theorem incoming (N : Input n) (s : Finset (Fin n)) (a : Fin n) :
    s.filter (fun x => a ∈ N x) = sources N a ∩ s := by
  ext x
  simp [sources,and_comm]

theorem expansion (N : Input n) (C : Maps n) :
    (∑ x ∈ (reps C.left).toFinset,
      (Sieve.Pinned.Discovery.expand (keys (restrict N C.right).1) (keys (prepare N).1 x)).length) = count N C := by
  let d := fun i => (keys (restrict N C.right).1 i).length
  have he (x : Fin n) :
      (Sieve.Pinned.Discovery.expand (keys (restrict N C.right).1) (keys (prepare N).1 x)).length =
        ∑ a : Fin n, if a ∈ N x then d a else 0 := by
    rw [expand_length _ _ (keys_spec N x).1,(keys_spec N x).2,← sum_filter]
    rw [show (univ.filter fun a => a ∈ N x) = (N x).toFinset by ext; simp] <;> rfl
  simp_rw [he]
  rw [sum_comm,count_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,incoming,sum_const,Nat.nsmul_eq_mul]
  exact congrArg (fun z => (sources N a ∩ (reps C.left).toFinset).card * z)
    (restrict_length N C.right a)

end DyadicRank.StoredQuot
