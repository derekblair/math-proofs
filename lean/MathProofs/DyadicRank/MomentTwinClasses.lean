import MathProofs.DyadicRank.MomentTwinJoint

/-! A class bound costs at most one extra row allowance, including
at order zero. Representatives in this criterion are witnesses only. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open Finset
open MomentGrid (rankScale square_le_scale)
open MomentTail (window walkPrice)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

theorem class_excess (N : Input n) (M : ℕ) (w : Rows n p) {d : Bool} {C : Maps n}
    (h : C.Valid (uniform N d))
    (hc : (univ.image C.left).card * (univ.image C.right).card ≤ rankScale r p) :
    best N M w - window n (Arena.entries N) r p ≤ rankScale r p := by
  have hv : best N M w ≤ rankScale r p*(n+1) :=
    ((best_le N M w d h).trans (min_le_left _ _)).trans (Nat.mul_le_mul_right _ hc)
  rw [Nat.mul_succ,Nat.mul_comm (rankScale r p) n] at hv
  unfold window
  omega

def classPrice (n e h u r p : ℕ) :=
  jointPrice n e h u r p + rankScale r p*(walkPrice h u p + rate h u p)

set_option maxHeartbeats 800000 in
theorem joint_classes (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (old : InitialBank (WordSieve.bound n M p)) {d : Bool} {C : Maps n}
    (h : C.Valid (uniform N d)) (hl : (univ.image C.left).card ≤ r)
    (hu : (univ.image C.right).card ≤ r) :
    let y := jointWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ classPrice n (Arena.entries N) (bits n) (bits M) r p := by
  have hc := (Nat.mul_le_mul hl hu).trans (show r*r ≤ rankScale r p by
    rw [← sq]
    exact square_le_scale hr hp)
  obtain ⟨he,hs,hf⟩ := joint_tail N o hn w hm hw (by omega) r old
  exact ⟨he,hs,hf.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (class_excess N M w h hc)) _)⟩

end DyadicRank.MomentTwin
