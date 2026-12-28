import MathProofs.DyadicRank.MomentTwinCoefficients

/-! Final signed charges with separate coefficients for the raw
incidences, the vertices and the unmet part of the allowance. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open Finset
open MomentGrid (rankScale)
open MomentTail (walkPrice window)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

set_option maxHeartbeats 1000000 in
theorem joint_bits (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := jointWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧ y.1.size = (2+p)*n ∧
      y.2 ≤ bitPrice false n (Arena.entries N) (bits n) (bits M) r p +
        (best N M w - window n (Arena.entries N) r p)*
          (walkPrice (bits n) (bits M) p + rate (bits n) (bits M) p) := by
  obtain ⟨he,hs,hc⟩ := joint_tail N o hn w hm hw (by omega) r old
  rw [joint_eq] at hc
  exact ⟨he,hs,hc.trans (Nat.add_le_add_right (window_bound false _ _ _ _ hr hp) _)⟩

set_option maxHeartbeats 1000000 in
theorem mixed_bits (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (old : InitialBank (WordSieve.bound n M p)) (hu : Undirected N)
    {D : Fin n → Bool} {C : Maps n} (h : C.Valid (augment N D))
    (hc : (univ.image C.left).card * (univ.image C.right).card ≤ rankScale r p) :
    let y := mixedWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧ y.1.size = (2+p)*n ∧
      y.2 ≤ bitPrice true n (Arena.entries N) (bits n) (bits M) r p := by
  obtain ⟨he,hs,hy⟩ := mixed_product N o hn w hm hw (by omega) hr old hu h hc
  rw [mixed_eq] at hy
  exact ⟨he,hs,hy.trans (window_bound true _ _ _ _ hr hp)⟩

end DyadicRank.MomentTwin
