import MathProofs.DyadicRank.MomentTraceProgram
import MathProofs.DyadicRank.MomentLevelOutput

/-! The shared directory and signed output use the same writer in
all regimes. The VC estimate is polynomial in rank at fixed arity
and fixed dimension. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Batch (bits)
open Cache (readInts)
open Sieve Sieve.Pinned
open Route (Input)
open MomentLevel (write price)
variable {n p r v q : ℕ}

set_option maxHeartbeats 800000 in
theorem write_width (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) (h : Width N q (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (multiplier (bits n) (2+p) q) (bits M) p := by
  obtain ⟨he,hs,hc⟩ := signed_width o N hn M w hm hw old h
  rw [MomentLevel.write_eq]
  exact ⟨he,hs,(Nat.add_le_add (MomentLevel.directory_cost o N) hc).trans_eq
    (MomentLevel.price_eq _ _ _ _ _ _)⟩

theorem write_rank (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (multiplier (bits n) (2+p) (2^r)) (bits M) p :=
  write_width o N hn M w hm hw old (width_rank h)

theorem write_vc (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (hv : onCuts N (fun F => VC F v) (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) (bound r v)) (bits M) p :=
  write_width o N hn M w hm hw old (width_vc h hv)

end DyadicRank.MomentTrace
