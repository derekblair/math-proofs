import MathProofs.DyadicRank.Raw

/-! A bit-column model for the division-free modular gates. Bit access,
shifts, wiring, and a final conditional word selection are separate from
the full-adder count. No division by an arbitrary word is used. -/
namespace DyadicRank.Bits

/-- The first component includes the final carry, and the second counts
one full-adder cell per column. All words are read low bit first. -/
def adc : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, c => (c, 0)
  | b+1, x, y, c =>
    let d := x % 2 + y % 2 + c
    let rest := adc b (x/2) (y/2) (d/2)
    (d % 2 + 2 * rest.1, rest.2 + 1)

theorem adc_spec (b x y c : ℕ) (hx : x < 2^b) (hy : y < 2^b) (hc : c < 2) :
    adc b x y c = (x + y + c, b) := by
  induction b generalizing x y c with
  | zero =>
    simp only [pow_zero] at hx hy
    simp [adc, show x = 0 by omega, show y = 0 by omega]
  | succ b ih =>
    rw [pow_succ] at hx hy
    simp only [adc, ih (x/2) (y/2) ((x % 2 + y % 2 + c)/2) (by omega) (by omega) (by omega)]
    congr 1
    omega

/-- With a fixed modulus the complementary word is constant. The high
bit of the second sum selects the reduced result. -/
def plus (b p x y : ℕ) :=
  let s := adc (b+1) x y 0
  let t := adc (b+1) s.1 (2^(b+1) - p) 0
  (if t.1 < 2^(b+1) then s.1 else t.1 % 2^(b+1), s.2 + t.2)

variable {p : ℕ} [NeZero p]

theorem plus_spec (b : ℕ) (hp : p ≤ 2^b) (x y : ZMod p) :
    plus b p x.val y.val = ((x+y).val, 2 * (b+1)) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have ht : 2^(b+1) = 2^b * 2 := pow_succ _ _
  have h₁ := adc_spec (b+1) x.val y.val 0 (by omega) (by omega) (by decide)
  have h₂ := adc_spec (b+1) (x.val+y.val) (2^(b+1)-p) 0 (by omega) (by omega) (by decide)
  simp only [plus, h₁, h₂, Nat.add_zero]
  by_cases h : x.val + y.val < p
  · rw [ite_eq_left (by omega), ZMod.val_add_of_lt h]
    congr 1
    omega
  · rw [ite_eq_right (by omega), ZMod.val_add_of_le (le_of_not_gt h), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    congr 1 <;> omega

/-- Process the remaining high bits first. Two modular additions per
input bit, even when the next bit is zero. -/
def times (b p x : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | k+1, y =>
    let a := times b p x k (y/2)
    let d := plus b p a.1 a.1
    let z := plus b p d.1 (if y % 2 = 0 then 0 else x)
    (z.1, a.2 + d.2 + z.2)

private theorem times_aux (b : ℕ) (hp : p ≤ 2^b) (x : ZMod p) (k y : ℕ) (hy : y < 2^k) :
    times b p x.val k y = ((x * y).val, 4 * (b+1) * k) := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hy
    simp [times, show y = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hy
    let a : ZMod p := x * (y/2 : ℕ)
    let r : ZMod p := if y % 2 = 0 then 0 else x
    have hr : (if y % 2 = 0 then 0 else x.val) = r.val := by
      unfold r
      split <;> simp
    have he : a + a + r = x * y := by
      have hi : y / 2 + y / 2 + y % 2 = y := by omega
      have hr' : r = x * (y % 2 : ℕ) := by
        by_cases h : y % 2 = 0
        · simp [r, h]
        · simp [r, show y % 2 = 1 by omega]
      rw [hr']
      unfold a
      rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, hi]
    have hh : times b p x.val k (y/2) = (a.val, 4 * (b+1) * k) := ih (y/2) (by omega)
    simp only [times, hh, plus_spec b hp, hr, he]
    congr 1
    ring

theorem times_spec (b : ℕ) (hp : p ≤ 2^b) (x y : ZMod p) :
    times b p x.val b y.val = ((x*y).val, 4 * (b+1) * b) := by
  simpa only [ZMod.natCast_zmod_val] using times_aux b hp x b y.val (y.val_lt.trans_le hp)

end DyadicRank.Bits

namespace DyadicRank.Raw
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The number of residues suffices even when there are no roles or no
vertices. Each weight has magnitude bounded by 2^a. -/
theorem residue_count (D a : ℕ) (hD : 0 < D) (z : I × V → ℤ)
    (hz : ∀ j, (z j).natAbs ≤ 2^a) :
    (moduli D (radius z)).length ≤ 2 + (Nat.clog 2 (Fintype.card V) + a) * Fintype.card I := by
  rw [(moduli_spec D _ hD).1]
  apply Nat.clog_le_of_le_pow
  have he : radius z ≤ 2 ^ ((Nat.clog 2 (Fintype.card V) + a) * Fintype.card I) := by
    rw [radius, Fintype.card_fun, ← mul_pow, pow_mul, pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
      (Finset.sup_le fun j _ => hz j)) _
  rw [pow_add]
  have hp : 0 < 2 ^ ((Nat.clog 2 (Fintype.card V) + a) * Fintype.card I) := by positivity
  omega

end DyadicRank.Raw
