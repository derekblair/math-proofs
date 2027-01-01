import MathProofs.DyadicRank.StoredChainLaw
import MathProofs.DyadicRank.StoredQuotIdentity
import MathProofs.DyadicRank.WalkRows

/-! A single pass over distinct arcs suffices for positive arity.
Each merged row needs two neighborhood sums, regardless of interval size. -/
namespace DyadicRank.StoredChain
open Finset
open Route (Input)
open Sieve.Pinned (allowed)
open StoredQuot (raw empty_middle)
open StoredJet (Site)
variable {n p : ℕ} {N : Input n} {R : Type} [CommRing R]

theorem difference (h : Law N) {x y : Fin n} (hy : y ∈ N x) (z : Fin n → R) :
    (∑ a ∈ (N x).toFinset, z a) - (∑ a ∈ insert y (N y).toFinset, z a) =
      ∑ a ∈ allowed N x y, z a := by
  rw [h.interval hy,sub_eq_iff_eq_add]
  exact (sum_sdiff (h.inside hy)).symm

theorem arcs (h : Law N) (hp : 0 < p) (v : Site n p → R) :
    (∑ x, ∑ y ∈ (N x).toFinset, raw N v x y) = StoredCut.polynomial N p R v := by
  have hz (x y : Fin n) (hy : y ∉ N x) : raw N v x y = 0 := by
    rw [raw,h.missing hy,empty_middle hp,mul_zero]
  have hd : (∑ x, raw N v x x) = 0 := sum_eq_zero fun x _ => hz x x (h.1 x)
  rw [← StoredQuot.subtract_diagonal N v,hd,sub_zero]
  exact sum_congr rfl fun x _ => sum_subset (subset_univ _)
    (fun y _ hy => hz x y (fun he => hy (List.mem_toFinset.mpr he)))

end DyadicRank.StoredChain
