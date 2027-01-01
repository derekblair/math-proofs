import MathProofs.DyadicRank.MomentTwinClasses

/-! The extra unit per class pair fits under the existing window.
If even the raw arc allowance is smaller than that extra charge,
the distinct arcs alone already bound the walk branch. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open Cache.Slots.Deferred.Direct (arcCount arcCount_le)
open Finset
open MomentGrid (rankScale)
open MomentTail (window window_of_arcs)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

theorem product_window (N : Input n) (hr : 1 ≤ r) {v : ℕ}
    (hv : v ≤ min (rankScale r p * (n+1)) (walks N)) :
    v ≤ window n (Arena.entries N) r p := by
  by_cases ht : rankScale r p ≤ 2*Arena.entries N*r
  · have hu := hv.trans (min_le_left _ _)
    rw [Nat.mul_succ,Nat.mul_comm (rankScale r p) n] at hu
    unfold window
    omega
  · have he := Nat.le_mul_of_pos_right (2*Arena.entries N) hr
    have ha : arcCount N ≤ rankScale r p := (arcCount_le N).trans (by omega)
    exact (hv.trans (min_le_right _ _)).trans (window_of_arcs N ha)

set_option maxHeartbeats 800000 in
theorem joint_product (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (hr : 1 ≤ r)
    (old : InitialBank (WordSieve.bound n M p)) {d : Bool} {C : Maps n}
    (h : C.Valid (uniform N d))
    (hc : (univ.image C.left).card * (univ.image C.right).card ≤ rankScale r p) :
    let y := jointWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ jointPrice n (Arena.entries N) (bits n) (bits M) r p := by
  apply joint_rank N o hn w hm hw hp old
  exact product_window N hr ((best_le N M w d h).trans
    (min_le_min (Nat.mul_le_mul_right (n+1) hc) le_rfl))

end DyadicRank.MomentTwin
