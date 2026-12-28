import MathProofs.DyadicRank.MomentSepAuto
import MathProofs.DyadicRank.MomentSepGroups
import MathProofs.DyadicRank.MomentSepRank
import MathProofs.DyadicRank.MomentSepCostRestore

/-! Two local methods for the first side and a sibling bound on
the second. All structural data may be measured before restoring
the universal vertices. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open MomentJoint (Universal)
open MomentShelter (factor)
open MomentTrace (rows)
open MomentTwin (Undirected)
open MomentTrial (base)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n k l p M d : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Flag n}
  {o : Order (Fin n)}

def allowance (o : Order (Fin n)) (N : Input n) (a l p : ℕ) :=
  7*base N + 12*(n+1) + 2*a + 2*(2^depth o * factor (2^(l+2)-1) p)

theorem right_units (hu : Undirected N) (hh : ∀ x ∈ S, Universal N x)
    (hc : Closed N S f)
    (hr : bounded (Sparse.host (MomentIsland.part (erase N S) f true)) l (depth o) o.vertices)
    (M : ℕ) (w : Rows n p) :
    MomentFive.units o (side N S f true) M w ≤
      base N + 2^depth o * factor (2^(l+2)-1) p := by
  rw [MomentScout.units_eq]
  exact Nat.add_le_add (Nat.add_le_add_left (side_le _ _ _ _) _)
    (MomentJoint.right_rank o M w (restore_rank hu hh hc o.nodup hr))

theorem estimate {a : ℕ} (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (hl : ∀ v : Rows n p, MomentFive.units o (side N S f false) M v ≤ base N + a)
    (hr : bounded (Sparse.host (MomentIsland.part (erase N S) f true)) l (depth o) o.vertices)
    (w : Rows n p) :
    (seven o N S f M w).units ≤ allowance o N a l p := by
  refine (count w (star_units hu hn hh o M) hl (right_units hu hh hc hr M)).trans_eq ?_
  unfold allowance base
  ring

theorem global_bound (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (hl : (rows (erase N S) (active S f false) univ).card ≤ k)
    (hr : bounded (Sparse.host (MomentIsland.part (erase N S) f true)) l (depth o) o.vertices)
    (M : ℕ) (w : Rows n p) :
    (seven o N S f M w).units ≤ allowance o N ((k+2)^2*(n+1)) l p :=
  estimate hu hn hh hc (global_units hu hn hh hc hl o M) hr w

theorem local_bound (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (hl : ∀ x ∉ S, f x = false → (rows (erase N S) (erase N S x).toFinset univ).card ≤ d)
    (hr : bounded (Sparse.host (MomentIsland.part (erase N S) f true)) l (depth o) o.vertices)
    (M : ℕ) (w : Rows n p) :
    (seven o N S f M w).units ≤
      allowance o N (3*(d+1)*Arena.entries N + S.card*(3*n^2)) l p :=
  estimate hu hn hh hc (restored_units hu hn hh hc hl o M) hr w

end DyadicRank.MomentSep
