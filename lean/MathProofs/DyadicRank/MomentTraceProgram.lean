import MathProofs.DyadicRank.MomentTraceSize
import MathProofs.DyadicRank.MomentShoreBits

/-! The coefficient depends on the number of distinct rows, not
on a rank or dimension certificate supplied to the program. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Batch (bits)
open Cache (readInts)
open Sieve Sieve.Pinned
open MomentShore (program need rowsPrice)
variable {n p q : ℕ}

def multiplier (h k q : ℕ) :=
  2 * (scale k * (h+1))^k * (q+q+1)^degree k

theorem per_row (o : Order (Fin n)) (k q : ℕ) :
    cap k q (depth o) k ≤ (n+1)*multiplier (bits n) k q := by
  have hd : depth o ≤ bits n := by
    rw [Arena.depth_eq]
    exact MomentWidth.clog_digits n
  refine (Nat.mul_le_mul_right ((q+q+1)^degree k) (Nat.mul_le_mul
    (MomentShore.tree_rows o)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left (scale k) (Nat.succ_le_succ hd)) k))).trans_eq ?_
  simp only [multiplier,Nat.succ_eq_add_one]
  ring

theorem program_size (o : Order (Fin n)) (N : Route.Input n) (p : ℕ)
    (h : Width N q (depth o) o.vertices) :
    (program o N p).size ≤ (n+1)*multiplier (bits n) (2+p) q := by
  refine le_trans ?_ (per_row o (2+p) q)
  unfold program
  split
  · exact cap_pos _ _ _ _
  · simpa only [Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] using
      formula_size N (need p) o h

set_option maxHeartbeats 800000 in
theorem signed_width (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) (h : Width N q (depth o) o.vertices) :
    let y := MomentShore.write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ rowsPrice n (multiplier (bits n) (2+p) q) (bits n) (bits M) p := by
  have hl := program_size o N p h
  obtain ⟨he,hs,hc⟩ := MomentSingle.program_bound o N hn _ M _
    (MomentShore.program_agrees o N p) (MomentShore.program_simple o N p) le_rfl
    w hm hw old (MomentShore.count_digits hl)
  exact ⟨he,hs,hc.trans (MomentShore.absorb hl (bits M) p)⟩

end DyadicRank.MomentTrace
