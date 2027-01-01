import MathProofs.DyadicRank.MomentKeyPrice
import MathProofs.DyadicRank.MomentTraceProgram
import MathProofs.DyadicRank.MomentTracePower

/-! The writer needs no measurement of rank or shattering dimension.
Either estimate supplies an upper bound after the fact. -/
noncomputable section
namespace DyadicRank.MomentKey
open MomentTrace (Width VC bound onCuts multiplier)
open Batch (bits)
open Cache (readInts)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r v q : ℕ}

theorem write_width (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) (h : Width N q (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (multiplier (bits n) (2+p) q) (bits M) p :=
  write_bound o N hn M w hm hw old (MomentTrace.program_size o N p h)

theorem write_rank (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (multiplier (bits n) (2+p) (2^r)) (bits M) p :=
  write_width o N hn M w hm hw old (MomentTrace.width_rank h)

theorem write_vc (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (hv : onCuts N (fun F => VC F v) (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) (bound r v)) (bits M) p :=
  write_width o N hn M w hm hw old (MomentTrace.width_vc h hv)

theorem write_polylog (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (hv : onCuts N (fun F => VC F v) (depth o) o.vertices) (c : ℕ) (hc : r ≤ (bits n+1)^c) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) (((bits n+1)^c+1)^v)) (bits M) p :=
  write_width o N hn M w hm hw old (MomentTrace.width_mono (MomentTrace.width_vc h hv)
    ((MomentTrace.bound_le _ _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hc) _)))

end DyadicRank.MomentKey
