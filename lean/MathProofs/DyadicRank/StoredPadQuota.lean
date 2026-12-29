import MathProofs.DyadicRank.StoredPadRank
import MathProofs.DyadicRank.MomentLocalRank

/-! The old lists are read with multiplicity. The new arcs add
two full rows of length n in total, paid for by the rank term. -/
noncomputable section
namespace DyadicRank.StoredPad
open Finset
open Route (Input)
open MomentGrid (rankScale)
open MomentLocal (quota)
variable {n r p : ℕ}

theorem entries_eq (N : Input n) (a : Fin n) :
    Arena.entries (hostList N a) = Arena.entries N + 2*n := by
  have hx : (∑ x, (hostList N a (extra x)).length) = n := by
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · simp [extra_row]
    · intro x _ h
      simp [extra_row,h]
  unfold Arena.entries
  rw [sum_sides,hx]
  simp only [old_row,List.length_cons,List.length_map]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one]
  omega

theorem quota_le (N : Input n) (a : Fin n) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    quota (n+n) (Arena.entries (hostList N a)) r p ≤ 4*quota n (Arena.entries N) r p := by
  have hu : r ≤ rankScale r p :=
    (show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr).trans
      (MomentGrid.square_le_scale hr hp)
  have hv := Nat.mul_le_mul_left n hu
  rw [entries_eq]
  unfold quota
  rw [Nat.add_mul (Arena.entries N),Nat.mul_assoc 2,Nat.succ_mul (n+n),Nat.add_mul n,
    Nat.succ_mul n]
  omega

end DyadicRank.StoredPad
