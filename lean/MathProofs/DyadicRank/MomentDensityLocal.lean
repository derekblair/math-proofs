import MathProofs.DyadicRank.MomentDensityRank

/-! The first side can use local rational ranks with a VC
condition. The second side uses ordinary sibling ranks alone. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open MomentIsland (Closed part)
open MomentLocal (quota)
open MomentTrace (VC)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r M l : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p} {f : Colour n}

theorem local_rank (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (hr : ∀ x, f x = false → (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : ∀ x, f x = false → VC (MomentTrace.rows N (N x).toFinset univ) 1) :
    Eligible N (r+1) f := by
  apply light hu hn hc
  intro x hx
  exact ((MomentTrace.count_vc N _ _ (hr x hx) (hv x hx)).trans
    (MomentTrace.bound_le r 1)).trans_eq (pow_one _)

theorem two_ranks (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hu : Undirected N) (hc : Closed N f)
    (hl : ∀ x, f x = false → (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : ∀ x, f x = false → VC (MomentTrace.rows N (N x).toFinset univ) 1)
    (hs : bounded (Sparse.host (part N f true)) l (depth o) o.vertices)
    (ha : MomentShelter.factor (2^l-1) p ≤ MomentGrid.rankScale r p) (s : Cells) :
    Priced o N M w s (16*quota n (Arena.entries N) r p) := by
  refine ranked (b := 2) (c := 2) hn hm hw hr hp (by omega)
    (local_rank hn hu hc hl hv) (by omega) (MomentPeel.ranked _ _ hs) ?_ s
  exact (Nat.mul_le_mul (MomentShore.tree_rows o) ha).trans
    ((show (n+1)*2*MomentGrid.rankScale r p = 2*((n+1)*MomentGrid.rankScale r p) by ring).le.trans
      (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)))

end DyadicRank.MomentDensity
