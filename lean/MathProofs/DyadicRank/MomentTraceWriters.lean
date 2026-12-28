import MathProofs.DyadicRank.MomentTraceExamples
import MathProofs.DyadicRank.MomentKeyOutput

/-! The keyed writer uses the same operations on every input.
Each directed sibling rectangle can choose its own covering families. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Batch (bits)
open Cache (readInts)
open Sieve Sieve.Pinned
open Route (Input)
open MomentKey (write price)
variable {n p r m v : ℕ}

theorem write_nested (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (ht : onCuts N Nested (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) (r+1)) (bits M) p := by
  have hv : onCuts N (fun F => VC F 1) (depth o) o.vertices :=
    onCuts_map ht fun _ hh => nested_vc hh
  have hb : bound r 1 ≤ r+1 := by simpa only [pow_one] using bound_le r 1
  exact MomentKey.write_width o N hn M w hm hw old (width_mono (width_vc h hv) hb)

theorem write_cover (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (ht : onCuts N (fun F => Cover F m v) (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) (m * bound r v)) (bits M) p :=
  MomentKey.write_width o N hn M w hm hw old (width_cover h ht)

theorem write_mixed (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (ht : onCuts N (fun F => Mixed F v) (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) (2 * bound r v)) (bits M) p :=
  write_cover o N hn M w hm hw old h (onCuts_map ht fun _ hh => mixed_cover hh)

end DyadicRank.MomentTrace
