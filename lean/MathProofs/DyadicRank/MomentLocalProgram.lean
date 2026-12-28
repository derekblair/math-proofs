import MathProofs.DyadicRank.MomentLocalWidth
import MathProofs.DyadicRank.MomentWireRun

/-! With k roles there are k+1 arities to retain per subtree.
The alphabet sizes are for analysis only. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Batch (bits)
open Sieve.Pinned (Role)
open Route (Input)
variable {n : ℕ}

def root (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  mass N (depth o) o.vertices (2+p)

def stretch (h p : ℕ) := growth (2+p) h (2+p)

theorem program_size (o : Order (Fin n)) (N : Input n) (p : ℕ) :
    (MomentShore.program o N p).size ≤ root o N p * stretch (bits n) p := by
  refine le_trans (b := budget N (2+p) (depth o) o.vertices (2+p)) ?_ ?_
  · unfold MomentShore.program
    split
    · exact budget_pos _ _ _ _ _
    · unfold MomentShore.formula
      simpa only [Finset.card_univ,Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] using
        build_size N (MomentShore.need p) (depth o) o.vertices Finset.univ (fun _ _ => True)
          (Nat.le_pow_clog (by decide) _)
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (MomentLevel.level_le o))) _)

theorem width_bound (o : Order (Fin n)) (N : Input n) (p q : ℕ)
    (h : MomentTrace.Width N q (depth o) o.vertices) :
    root o N p * stretch (bits n) p ≤ (n+1)*MomentTrace.multiplier (bits n) (2+p) q := by
  refine (Nat.mul_le_mul_right _ ((mass_width h (2+p)).trans
    (Nat.mul_le_mul_right _ (MomentShore.tree_rows o)))).trans_eq ?_
  unfold stretch growth MomentTrace.multiplier
  ring

end DyadicRank.MomentLocal
