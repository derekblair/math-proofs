import MathProofs.DyadicRank.MomentFusionPort

/-! Price representative discovery and panel preparation even when
the rectangle loses. Allow a second count survey on the fallback. -/
noncomputable section
namespace DyadicRank.MomentFusion
open Batch (bits)
open MomentLocal (reduced)
open MomentTwin (overhead fixed selectFee)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ}

def fee (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  let a := MomentPrune.build N M w
  let G := a.1
  2*(a.2+(MomentChoice.survey o G p).2) +
    ((labels N).2 + selectFee (MomentTwin.augment N (MomentTwin.mixed N)) G)

def setup (h u p : ℕ) :=
  let f := overhead true h u p
  2*MomentChoice.frontRate h u p + (f 0 0 + f 1 0 + f 0 1)

theorem setup_bound (o : Order (Fin n)) (N : Input n) {w : Rows n p}
    (hw : ∀ j, small M (w j)) (hn : n+1 ≤ z) (he : Arena.entries N ≤ z) :
    fee o N M w + fixed n (bits n) (bits M) p ≤ z*setup (bits n) (bits M) p := by
  let f := overhead true (bits n) (bits M) p
  have ha := MomentTwin.overhead_affine true (bits n) (bits M) p n (Arena.entries N)
  have hb : f n (Arena.entries N) ≤ z*(f 0 0 + f 1 0 + f 0 1) := by
    refine ((Nat.le_add_right _ _).trans_eq ha).trans ?_
    rw [Nat.mul_add z,Nat.mul_add z]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega))
      (Nat.mul_le_mul_right _ (by omega))) (Nat.mul_le_mul_right _ he)
  have hd := MomentTwin.select_bound N (MomentTwin.mixed N) (MomentPrune.selected N M w)
  have hc : (labels N).2 + selectFee (MomentTwin.augment N (MomentTwin.mixed N)) (reduced N M w)
      + fixed n (bits n) (bits M) p ≤ f n (Arena.entries N) := by
    have hl := labels_le N
    unfold reduced f overhead
    omega
  have ht := Nat.mul_le_mul_left 2 (MomentChoice.front_bound N o hw hn he)
  dsimp only [fee]
  rw [(MomentPrune.build_spec N hw).1,Nat.add_assoc]
  refine (Nat.add_le_add ht (hc.trans hb)).trans_eq ?_
  dsimp only [setup,f]
  ring

def rectangleRate (h u p : ℕ) := MomentTwin.rate h u p + (MomentLocal.ioRate h u p*12+1)

theorem rectangle_bound (N : Input n) (M : ℕ) (hn : n+1 ≤ z) (hv : (plan N).volume ≤ z) :
    (plan N).volume*MomentTwin.rate (bits n) (bits M) p + (12*MomentWire.port n M p+1) ≤
      z*rectangleRate (bits n) (bits M) p := by
  have hy := (MomentWire.port_le n M p).trans (MomentLocal.io_le hn _ _ _)
  have hz : 1 ≤ z := by omega
  rw [rectangleRate,Nat.mul_add z]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hv)
    ((Nat.add_le_add (Nat.mul_le_mul_left 12 hy) hz).trans_eq (by ring))

def rate (h u p : ℕ) :=
  setup h u p + max (rectangleRate h u p) (MomentChoice.solver h u p)

end DyadicRank.MomentFusion
