import MathProofs.DyadicRank.MomentDuoRun
import MathProofs.DyadicRank.MomentFiveBlocks
import MathProofs.DyadicRank.MomentShelterUnits

/-! The left side can have arbitrarily many disjoint blocks and
arbitrarily high sibling ranks. The right side is priced by its
own ranks, with no extension or full-row hypothesis there. -/
noncomputable section
namespace DyadicRank.MomentDuo
open Finset
open MomentIsland (Closed side)
open MomentRediscover (Blocks)
open MomentTwin (Undirected)
open MomentTrace (degree)
open MomentShelter (factor)
open MomentLocal (reduced)
open Route (Input)
open Sieve.Pinned
variable {n p d z : ℕ} {N : Input n} {o : Order (Fin n)}

def Separate (o : Order (Fin n)) (N : Input n) (d : ℕ) : Prop :=
  Closed N (side o) ∧ Undirected N ∧ Blocks (MomentTrace.rows N (left o.vertices).toFinset univ) ∧
    bounded (Sparse.host N) d (depth o - 1) (right o.vertices)

theorem left_units (hn : ∀ x, x ∉ N x) (h : Separate o N d) (M : ℕ) (w : Rows n p) :
    MomentFive.units o (half o N false) M w ≤ 2*n+1+3*Arena.entries (half o N false) := by
  have hb : Blocks (MomentTrace.rows (half o N false) univ univ) := by
    apply MomentIsland.blocks (N := N) (f := side o) (b := false)
    rw [MomentIsland.side_rows]
    exact h.2.2.1
  have hl : MomentFive.records (half o N false) ≤ n+2*Arena.entries (half o N false) :=
    MomentFive.block_records (MomentIsland.undirected h.1 h.2.1 false)
      (MomentIsland.loopless hn (side o) false) hb
  unfold MomentFive.units
  omega

theorem combine (hn : ∀ x, x ∉ N x) (h : Separate o N d) (M : ℕ) (w : Rows n p)
    (hr : MomentFive.units o (half o N true) M w ≤ n+1+Arena.entries (half o N true)+z) :
    units o N M w ≤ 3*n+2+3*Arena.entries N+z := by
  have hl := left_units hn h M w
  have he : Arena.entries (half o N false) + Arena.entries (half o N true) = Arena.entries N :=
    MomentIsland.entries N (side o)
  rw [units,ite_eq_left ((MomentIsland.test_iff _ _).mpr h.1)]
  omega

theorem separated (hn : ∀ x, x ∉ N x) (h : Separate o N d) (M : ℕ) (w : Rows n p) :
    units o N M w ≤ 3*n+2+3*Arena.entries N+2^depth o * factor (2^d-1) p :=
  combine hn h M w (MomentShelter.units_rank o M w (MomentIsland.side_rank o h.1 h.2.2.2))

theorem stable (hn : ∀ x, x ∉ N x) (h : Separate o N d) (M : ℕ) (w : Rows n p)
    (he : reduced (half o N true) M w = half o N true) :
    units o N M w ≤ 3*n+2+3*Arena.entries N+2^depth o * (2*(2^d-1)+1)^degree (2+p) :=
  combine hn h M w
    (MomentShelter.units_unchanged o M w (MomentIsland.side_rank o h.1 h.2.2.2) he)

end DyadicRank.MomentDuo
