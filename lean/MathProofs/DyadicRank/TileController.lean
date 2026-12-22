import MathProofs.DyadicRank.Tiles
import MathProofs.DyadicRank.Wide

/-! Word arithmetic for selecting the three tile schedules. Width, pattern
parameters, complements and carry-bit access are supplied as wiring. -/
namespace DyadicRank.TileController

def power (b R : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k+1 =>
    let a := power b R k
    let z := Wide.multiply b a.1 b R
    (z.1, a.2 + z.2)

theorem power_spec (b R k : ℕ) (hr : 1 ≤ R) (h : R^k < 2^b) :
    power b R k = (R^k, k * (2*b*b)) := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    have ha := lt_of_le_of_lt (Nat.pow_le_pow_right hr (Nat.le_succ k)) h
    have hb : R < 2^b := lt_of_le_of_lt (by
      simpa using Nat.pow_le_pow_right hr (show 1 ≤ k+1 by omega)) h
    rw [pow_succ] at h
    simp only [power, ih ha, Wide.multiply_spec b _ b _ ha hb h, pow_succ, Nat.succ_mul]

/-- The carry out of x + complement(y) + 1 is clear precisely for x < y. -/
def below (b x y : ℕ) : Bool × ℕ :=
  let a := Bits.adc b x (2^b - 1 - y) 1
  (decide (a.1 < 2^b), a.2)

theorem below_spec (b x y : ℕ) (hx : x < 2^b) (hy : y < 2^b) :
    below b x y = (decide (x < y), b) := by
  simp only [below, Bits.adc_spec b x (2^b - 1 - y) 1 hx (by omega) (by decide)]
  simp only [show x + (2^b - 1 - y) + 1 < 2^b ↔ x < y by omega]

/-- Outer lengths and tile side. Both comparisons run even on a small split. -/
def select (b S R U T : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let a := below b S R
  let c := below b S U
  (if a.1 then (S,R,S) else if c.1 then (S,S,R) else (S,T,U), a.2 + c.2)

noncomputable def price (w : ℝ) (z : ℕ × ℕ × ℕ) : ℝ :=
  tiled z.1 z.2.1 z.2.2 w

theorem select_spec (b S R p : ℕ) (w : ℝ) (hs : S < 2^b) (hr : R < 2^b)
    (hu : R^(p/2) < 2^b) :
    let z := select b S R (R^(p/2)) (R^(p-p/2))
    (price w z.1, z.2) = (tileCharge S R p w, 2*b) := by
  simp only [select, below_spec b _ _ hs hr, below_spec b _ _ hs hu,
    decide_eq_true_eq, tileCharge, ← Nat.cast_pow, Nat.cast_lt, two_mul]
  split_ifs <;> simp [price]

end DyadicRank.TileController
