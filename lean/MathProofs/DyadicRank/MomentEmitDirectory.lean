import MathProofs.DyadicRank.MomentEmitRun
import MathProofs.DyadicRank.MomentEmitLevel
import MathProofs.DyadicRank.MomentLevelOutput

/-! Build one level directory, form the syntax and length together,
and perform signed delivery with at most 3H+3 scratch registers per
file. Any bound on program length can be substituted afterwards. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Batch (bits)
open Cache (readInts)
open Sieve Sieve.Pinned
open MomentLevel (directory directory_ok directory_cost)
variable {n p g r q : ℕ}

def write (o : Order (Fin n)) (N : Route.Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let z := directory o N
  let a := make N o p z.1
  let y := run (3*depth o+2) M a w old
  (y.1,z.2+y.2)

def price (n e h g u p : ℕ) :=
  MomentLevel.charge n e h + rows n g h u p

theorem price_eq (n e h g u p : ℕ) :
    price n e h g u p =
      MomentLevel.price n e h g u p + (n+1)*g*rate h (h+1+bits g) u p := by
  rw [price,rows,← MomentLevel.price_eq]
  omega

set_option maxHeartbeats 800000 in
theorem write_bound (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (hl : (MomentShore.program o N p).size ≤ (n+1)*g) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n) g (bits M) p := by
  obtain ⟨he,hs,hc⟩ := run_bound o N hn M w hm hw old (make_ok N o p (directory_ok o N))
    (MomentShore.program_agrees o N p) (MomentShore.program_simple o N p) (program_peak o N p) hl
  exact ⟨he,hs,Nat.add_le_add (directory_cost o N) hc⟩

theorem write_rank (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) (hq : 2^r ≤ q) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (MomentShore.multiplier (bits n) (2+p) q) (bits M) p :=
  write_bound o N hn M w hm hw old
    ((MomentShore.program_size o N p h).trans (MomentShore.per_row o (2+p) hq))

end DyadicRank.MomentEmit
