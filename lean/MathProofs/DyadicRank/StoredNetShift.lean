import MathProofs.DyadicRank.StoredNetMove

/-! In the collision recursion only the second summand moves by
one. A file with one scratch slot uses the carry alone. -/
noncomputable section
namespace DyadicRank.StoredNet.Shift
open StoredJet (Program Site)
open StoredBuild.Block (move shift)
open Tape.Formula (File slot)
variable {I : Type} {n p u : ℕ}

def bump (k : ℕ) : File I u → File I k
  | .inl i => .inl i
  | .inr j => slot I k (Bits.adc (Nat.clog 2 (u+1)) j.val 0 1).1

theorem bump_eq (k : ℕ) : bump (I := I) (u := u) k = shift k 1 := by
  funext i
  cases i with
  | inl a => rfl
  | inr j =>
    have hj := j.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
    simp only [bump,shift,Bits.adc_spec _ _ 0 1 hj (by positivity) (by decide),
      Nat.add_zero,Nat.add_comm j.val 1]

def rate (L : ℕ) := 3*(Nat.clog 2 L + 1)

abbrev Counted (n p : ℕ) := Program n p × ℕ

def add (x y : Counted n p) : Counted n p :=
  let k := x.1.k+y.1.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  let xs := move (shift k 0) x.1.code
  let ys := move (bump k) y.1.code
  (⟨k,(xs ++ ys) ++ [(i,.add i j)]⟩,x.2+y.2+y.1.code.length*rate (y.1.k+1))

theorem add_fst (x y : Counted n p) : (add x y).1 = StoredPad.plus x.1 y.1 := by
  simp only [add,bump_eq,StoredPad.plus]

def negate (x : Counted n p) : Counted n p := (StoredPad.minus x.1,x.2)

end DyadicRank.StoredNet.Shift
