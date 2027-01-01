import MathProofs.DyadicRank.MomentTwinMixed

/-! A certificate involving any diagonal suffices for the single
signed execution. The algorithm does not read the certificate. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open Finset
open MomentGrid (rankScale)
open MomentTail (window)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

set_option maxHeartbeats 800000 in
theorem mixed_rank (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (old : InitialBank (WordSieve.bound n M p))
    (h : units N (mixed N) M w ≤ window n (Arena.entries N) r p) :
    let y := mixedWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ mixedPrice n (Arena.entries N) (bits n) (bits M) r p := by
  obtain ⟨he,hs,hc⟩ := mixed_tail N o hn w hm hw hp r old
  rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.add_zero (mixedPrice n (Arena.entries N) (bits n) (bits M) r p)] at hc
  exact ⟨he,hs,hc⟩

set_option maxHeartbeats 800000 in
theorem mixed_product (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (hr : 1 ≤ r)
    (old : InitialBank (WordSieve.bound n M p)) (hu : Undirected N)
    {D : Fin n → Bool} {C : Maps n} (h : C.Valid (augment N D))
    (hc : (univ.image C.left).card * (univ.image C.right).card ≤ rankScale r p) :
    let y := mixedWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ mixedPrice n (Arena.entries N) (bits n) (bits M) r p := by
  apply mixed_rank N o hn w hm hw hp old
  exact product_window N hr ((hu.units_min hn M w h).trans
    (min_le_min (Nat.mul_le_mul_right (n+1) hc) le_rfl))

end DyadicRank.MomentTwin
