import MathProofs.DyadicRank.MomentTraceProgram
import MathProofs.DyadicRank.MomentTracePower
import MathProofs.DyadicRank.MomentEmitDirectory

/-! Include the syntax, length counters and bounded register files.
The compiler neither computes a VC dimension nor checks the rank. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Batch (bits)
open Cache (readInts)
open Sieve Sieve.Pinned
open Route (Input)
open MomentEmit (write price)
variable {n p r v q : ℕ}

theorem emit_width (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) (h : Width N q (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (multiplier (bits n) (2+p) q) (bits M) p :=
  MomentEmit.write_bound o N hn M w hm hw old (program_size o N p h)

theorem emit_rank (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (multiplier (bits n) (2+p) (2^r)) (bits M) p :=
  emit_width o N hn M w hm hw old (width_rank h)

theorem emit_vc (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (hv : onCuts N (fun F => VC F v) (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) (bound r v)) (bits M) p :=
  emit_width o N hn M w hm hw old (width_vc h hv)

theorem emit_polylog (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (hv : onCuts N (fun F => VC F v) (depth o) o.vertices) (c : ℕ) (hc : r ≤ (bits n+1)^c) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) (((bits n+1)^c+1)^v)) (bits M) p :=
  emit_width o N hn M w hm hw old (width_mono (width_vc h hv)
    ((bound_le _ _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hc) _)))

end DyadicRank.MomentTrace
