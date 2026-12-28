import MathProofs.DyadicRank.MomentDensity

/-! One comparison for a component. The right hand side of the
density test uses the two set bits at j and j+1. No division. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open MomentTrial (Colour width)
open Route (Input)
variable {n j : ℕ}

def test (n j e t : ℕ) :=
  let a := Wide.multiply (width n) e (bits n+2) (3*2^j)
  let b := TileController.below (width n) a.1 t
  (b.1,a.2+b.2)

def columns (h : ℕ) := 2*MomentTicket.width h*(h+2) + MomentTicket.width h

theorem cut_lt (n : ℕ) (hj : j ≤ bits n) : 3*2^j < 2^(bits n+2) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hp : 0 < (2:ℕ)^bits n := by positivity
  rw [pow_add,show (2:ℕ)^2 = 4 by decide]
  omega

theorem product_lt (N : Input n) (hj : j ≤ bits n) (i : Fin n) :
    arcs N i * (3*2^j) < 2^width n := by
  have he : arcs N i ≤ n*n := (MomentScatter.total_le (MomentLink.name N) (degree N) i).trans
    (order_bound N)
  have hb := ((Batch.bits_mono he).trans (Batch.bits_mul n n))
  have ha : arcs N i < 2^(bits n + bits n) :=
    (Batch.lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  rw [show width n = bits n + bits n + (bits n+2) by unfold width MomentTicket.width; omega,pow_add]
  exact (Nat.mul_le_mul_right _ ha.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (cut_lt n hj) (by positivity))

theorem test_eq (N : Input n) (hj : j ≤ bits n) (i : Fin n) :
    test n j (arcs N i) (tickets N i) = (cutOff N (2^j) i,columns (bits n)) := by
  have ha : arcs N i < 2^width n :=
    (MomentScatter.total_le (MomentLink.name N) (degree N) i).trans_lt (arcs_lt N)
  have ht : tickets N i < 2^width n :=
    (MomentScatter.total_le (MomentLink.name N) (MomentDuo.batchSize N) i).trans_lt (records_lt N)
  have hp := product_lt N hj i
  simp only [test,Wide.multiply_spec _ _ _ _ ha (cut_lt n hj) hp,
    TileController.below_spec _ _ _ hp ht]
  rw [Nat.mul_comm (arcs N i)] <;> rfl

def choices (g : Fin n → Fin n) (e t : Fin n → ℕ) (j : ℕ) : Colour n :=
  fun x => (test n j (e (g x)) (t (g x))).1

theorem choices_eq (N : Input n) (hj : j ≤ bits n) :
    choices (MomentLink.name N) (arcs N) (tickets N) j = side N (2^j) := by
  funext x
  exact congrArg Prod.fst (test_eq N hj (MomentLink.name N x))

end DyadicRank.MomentDensity
