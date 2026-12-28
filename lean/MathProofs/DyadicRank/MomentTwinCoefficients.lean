import MathProofs.DyadicRank.MomentTwinAffine

/-! The two diagonal policies have different selection costs and
use the same slopes for the two solvers. The flag is true for the
partner scan and false for the comparison of constant diagonals. -/
noncomputable section
namespace DyadicRank.MomentTwin
open MomentPrune (buildPrice)
open MomentTail (window basePrice walkPrice)
open MomentGrid (rankScale scale_pos)

def surveys (d : Bool) (h n e : ℕ) :=
  findPrice n (e+n) h + findPrice n (e+n) h +
    (if d then markPrice n e h else compareFee n h)

set_option maxHeartbeats 1000000 in
theorem surveys_affine (d : Bool) (h : ℕ) : AffineCounts (surveys d h) := by
  intro n e
  cases d with
  | false =>
    simp only [surveys,findPrice,transposePrice,namePrice,compareFee,Bool.false_eq_true,ite_false]
    ring
  | true =>
    simp only [surveys,findPrice,transposePrice,namePrice,markPrice,ite_eq_left (rfl : true = true)]
    ring

def overhead (d : Bool) (h u p n e : ℕ) :=
  surveys d h n e + ((buildPrice n e h u p + selectPrice n e h) +
    (basePrice n e h u p + fixed n h u p))

theorem overhead_affine (d : Bool) (h u p : ℕ) : AffineCounts (overhead d h u p) :=
  (surveys_affine d h).add ((scan_affine h u p).add (recovery_affine h u p))

def withWindow (d : Bool) (n e h u r p : ℕ) :=
  overhead d h u p n e + window n e r p*(walkPrice h u p + rate h u p)

theorem joint_eq (n e h u r p : ℕ) :
    jointPrice n e h u r p = withWindow false n e h u r p := by
  simp only [jointPrice,pairPrice,price,both,withWindow,overhead,surveys,
    Bool.false_eq_true,ite_false,Nat.add_assoc]

theorem mixed_eq (n e h u r p : ℕ) :
    mixedPrice n e h u r p = withWindow true n e h u r p := by
  simp only [mixedPrice,autoPrice,price,both,withWindow,overhead,surveys,ite_eq_left (rfl : true = true)]
  ring

def bitPrice (d : Bool) (n e h u r p : ℕ) :=
  let f := overhead d h u p
  let s := walkPrice h u p + rate h u p
  e*r*((f 0 1-f 0 0)+2*s) + n*rankScale r p*((f 1 0-f 0 0)+s) + f 0 0

theorem window_bound (d : Bool) (n e h u : ℕ) {r p : ℕ} (hr : 1 ≤ r) (hp : 3 ≤ p) :
    withWindow d n e h u r p ≤ bitPrice d n e h u r p := by
  let f := overhead d h u p
  have he := Nat.mul_le_mul_right (f 0 1-f 0 0) (Nat.le_mul_of_pos_right e hr)
  have hn := Nat.mul_le_mul_right (f 1 0-f 0 0) (Nat.le_mul_of_pos_right n (scale_pos hr hp))
  have hl := ((overhead_affine d h u p).bound n e).trans
    (Nat.add_le_add_right (Nat.add_le_add he hn) (f 0 0))
  unfold withWindow
  refine (Nat.add_le_add_right hl _).trans_eq ?_
  dsimp only [bitPrice,f,window]
  ring

end DyadicRank.MomentTwin
