import MathProofs.DyadicRank.MomentSepRun

/-! The surveys are charged at raw input size. Only the winning
coefficient pays the solver rate. Keep the six possible additions
in the fixed term, including positioning after a failed call. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentTrial (base survey)
open MomentWire (answerBits)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p M : ℕ}

def pollRate (h i u p : ℕ) :=
  (MomentPacked.extra h p + 6 + MomentPacked.Cursor.surcharge h p) +
    (8*MomentScout.rate h u p + 23*width h i)

theorem traffic_le (N : Input n) (S : Finset (Fin n)) (M p : ℕ) :
    traffic N S M p ≤ base N*pollRate (bits n) (bits (Arena.entries N)) (bits M) p := by
  have he : Arena.entries (erase N S) ≤ Arena.entries N :=
    Finset.sum_le_sum fun _ _ => List.length_filter_le _ _
  have hb : base (erase N S) ≤ base N := Nat.add_le_add_left he _
  have hn : n ≤ base N := by unfold base; omega
  have hf := (MomentPacked.fee_le (erase N S) p).trans (Nat.mul_le_mul_right _ hb)
  have hw := Nat.mul_le_mul_right (width (bits n) (bits (Arena.entries N)))
    (show 8*Arena.entries N+23 ≤ 23*base N by unfold base; omega)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hf (Nat.mul_le_mul_left 6 hn))
    (Nat.mul_le_mul_right (MomentPacked.Cursor.surcharge (bits n) p) hb))
    (Nat.add_le_add (le_refl (8*survey N M p)) hw)).trans_eq ?_
  unfold survey pollRate
  ring

def fixedRate (h i u p : ℕ) :=
  MomentDensity.firstRate h u p + front h u p + pollRate h i u p + 132*MomentLocal.ioRate h u p

theorem fixed_le (N : Input n) (S : Finset (Fin n)) (M p : ℕ) :
    fixed N S M p + 6*(22*answerBits n M p) ≤
      base N*fixedRate (bits n) (bits (Arena.entries N)) (bits M) p := by
  have hn : n+1 ≤ base N := Nat.le_add_right _ _
  have hy : answerBits n M p ≤ base N*MomentLocal.ioRate (bits n) (bits M) p :=
    (le_max_right _ _).trans ((MomentWire.port_le n M p).trans (MomentLocal.io_le hn _ _ _))
  have ht : 3*answerBits n M p+1+MomentPacked.rest N M p ≤
      base N*MomentDensity.firstRate (bits n) (bits M) p :=
    ((Nat.add_le_add_left (MomentPacked.rest_le N M p) _).trans
      (Nat.le_add_right _ (MomentDensity.traffic N M p))).trans (MomentDensity.fixed_le N M p)
  rw [fixed,setup,Nat.add_comm (base N * front _ _ _),← Nat.add_assoc _ (MomentPacked.rest _ _ _)]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right ht
    (base N * front (bits n) (bits M) p)) (traffic_le N S M p))
    (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 22 hy))).trans_eq ?_
  unfold fixedRate
  ring

theorem best_bill (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (M : ℕ) (w : Rows n p) :
    let z := winner o N S M w
    bill z ≤ z.units*MomentFive.jointRate (bits n) (bits M) p + 6*(22*answerBits n M p) := by
  dsimp only [winner,best,pick]
  split
  · exact (seven_bill o N S (colour N S) M w).le
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right (22*answerBits n M p) (Nat.zero_le 6))
      ((call o N M w).units*MomentFive.jointRate (bits n) (bits M) p)

end DyadicRank.MomentSep
