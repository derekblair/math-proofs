import MathProofs.DyadicRank.MomentShoreDigits

/-! The bound uses the actual sibling ranks. At fixed p and c, the
small-rank coefficient is polynomial in the order and weight digits.
The writer itself works for every rank and never tests the regime. -/
noncomputable section
namespace DyadicRank.MomentShore
open Batch (bits)
open Cache (readInts)
open Sieve Sieve.Pinned
variable {n p r q : ℕ}

set_option maxHeartbeats 800000 in
theorem signed_bound (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) (hq : 2^r ≤ q) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ rowsPrice n (multiplier (bits n) (2+p) q) (bits n) (bits M) p := by
  have hl := (program_size o N p h).trans (per_row o (2+p) hq)
  obtain ⟨he,hs,hc⟩ := MomentSingle.program_bound o N hn _ M _
    (program_agrees o N p) (program_simple o N p) le_rfl w hm hw old (count_digits hl)
  exact ⟨he,hs,hc.trans (absorb hl (bits M) p)⟩

theorem signed_rank (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ rowsPrice n (multiplier (bits n) (2+p) (2^r)) (bits n) (bits M) p :=
  signed_bound o N hn M w hm hw old h le_rfl

theorem signed_small (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) (c : ℕ)
    (hc : 2^r ≤ (bits n+1)^c) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ rowsPrice n (multiplier (bits n) (2+p) ((bits n+1)^c)) (bits n) (bits M) p :=
  signed_bound o N hn M w hm hw old h hc

end DyadicRank.MomentShore
