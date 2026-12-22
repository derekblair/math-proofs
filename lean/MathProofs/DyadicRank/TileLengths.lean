import MathProofs.DyadicRank.TileController
import Mathlib.Data.Nat.Size

/-! Size-driven tile selection. Bit lengths, shifts and bit extraction are
structural operations here. Only full-adder columns are counted. -/
namespace DyadicRank.TileController

variable {V : Type}

/-- Count the input once, retaining the carry even for a zero-width input. -/
def measure : List V → ℕ × ℕ
  | [] => (0, 0)
  | _ :: xs =>
    let a := measure xs
    let z := Bits.adc a.1.size a.1 0 1
    (z.1, a.2 + z.2)

theorem measure_spec (xs : List V) :
    (measure xs).1 = xs.length ∧ (measure xs).2 ≤ xs.length * xs.length.size := by
  induction xs with
  | nil => simp [measure]
  | cons x xs ih =>
    simp only [measure, ih.1, Bits.adc_spec _ xs.length 0 1 (Nat.lt_size_self _) (by positivity)
      (by decide), Nat.add_zero, List.length_cons, Nat.succ_mul]
    have h := Nat.size_le_size (Nat.le_succ xs.length)
    exact ⟨trivial, Nat.add_le_add (ih.2.trans (Nat.mul_le_mul_left _ h)) h⟩

/-- Reserve t copies of the width of R without first evaluating R^t. -/
def width (n R p : ℕ) := max n.size (R.size * (p-p/2))

theorem width_spec (n R p : ℕ) (hp : 2 ≤ p) :
    n < 2 ^ width n R p ∧ R^(p-p/2) < 2 ^ width n R p := by
  refine ⟨Nat.size_le.mp (le_max_left _ _), ?_⟩
  have h := Nat.pow_lt_pow_left (Nat.lt_size_self R) (show p-p/2 ≠ 0 by omega)
  rw [← pow_mul] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

def halves (b S : ℕ) : (ℕ × ℕ) × ℕ :=
  let r := Bits.adc b (S/2) 0 (S%2)
  ((S/2,r.1),r.2)

theorem halves_spec (b S : ℕ) (hs : S < 2^b) :
    halves b S = ((S/2,S-S/2),b) := by
  simp only [halves, Bits.adc_spec b (S/2) 0 (S%2) (by omega) (by positivity) (by omega)]
  congr 2
  omega

end DyadicRank.TileController
