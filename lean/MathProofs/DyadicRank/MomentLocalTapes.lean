import MathProofs.DyadicRank.MomentLocalLinear

/-! The same count covers the two tape capacities and the movement
allowance. The price uses a single length parameter d for syntax. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Batch (bits)
open MomentWire (workLimit portLimit allowance)
open MomentWidth (trials residue)
open MomentSingle (registerDigits slots)
open Tape.Ram (frameBits)
variable {n g z : ℕ}

def workRate (h d u p : ℕ) :=
  let B := residue h u (bits p)
  2*((2+p)+2)*B + 2*frameBits B (registerDigits h d p) + (d+1)

def ioRate (h u p : ℕ) :=
  let T := trials h u p
  residue h u (bits p)*T + (2+p)*(T+1)

def tapeRate (h d u p : ℕ) :=
  let F := workRate h d u p
  let J := ioRate h u p
  (3*F+3*J+2) + (trials h u p*(9*F) + 9*J)

theorem work_le (hn : n+1 ≤ z) (hg : (n+1)*g ≤ z) (h u p : ℕ) :
    workLimit n h g u p ≤ z*workRate h (h+1+bits g) u p := by
  have hs : slots n ((n+1)*g) p ≤ ((2+p)+2)*z := by
    have he := Nat.mul_le_mul_left (2+p) ((Nat.le_succ n).trans hn)
    rw [slots,Nat.add_mul (2+p) 2 z]
    omega
  have hl : (n+1)*g+1 ≤ 2*z := by omega
  have hd := Nat.le_mul_of_pos_left (h+1+bits g+1) (show 0 < z by omega)
  dsimp only [workLimit,workRate]
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs)) (Nat.mul_le_mul_right _ hl)) hd).trans_eq ?_
  ring

theorem io_le (hn : n+1 ≤ z) (h u p : ℕ) :
    portLimit n h u p ≤ z*ioRate h u p := by
  dsimp only [portLimit,ioRate]
  rw [Nat.mul_add z]
  refine max_le ((Nat.le_mul_of_pos_left _ (show 0 < z by omega)).trans (Nat.le_add_right _ _))
    (le_trans ?_ (Nat.le_add_left _ _))
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2+p)
    ((Nat.le_succ n).trans hn))).trans_eq (by ring)

theorem tapes_le (hn : n+1 ≤ z) (hg : (n+1)*g ≤ z) (h u p : ℕ) :
    allowance n h g u p ≤ z*tapeRate h (h+1+bits g) u p := by
  have hf := work_le hn hg h u p
  have hj := io_le hn h u p
  have hc : 2 ≤ z*2 := by omega
  dsimp only [allowance,tapeRate]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 3 hf) (Nat.mul_le_mul_left 3 hj)) hc)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 9 hf))
      (Nat.mul_le_mul_left 9 hj))).trans_eq ?_
  ring

def combined (h d u p : ℕ) := keyRate h d u p + tapeRate h d u p

theorem linear (hn : n+1 ≤ z) {e : ℕ} (he : e ≤ z) (hg : (n+1)*g ≤ z) (h u p : ℕ) :
    MomentWire.price n e h g u p ≤ z*combined h (h+1+bits g) u p :=
  (Nat.add_le_add (key_le hn he hg h u p) (tapes_le hn hg h u p)).trans_eq (Nat.mul_add _ _ _).symm

end DyadicRank.MomentLocal
