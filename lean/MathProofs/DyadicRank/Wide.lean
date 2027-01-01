import MathProofs.DyadicRank.WordField

/-! Unreduced products and conversion back from an offset code. The
fixed-width product is formed by two ripple adds per multiplier bit.
Shifts, bit selection and the signed interpretation are wiring. -/
namespace DyadicRank.Wide
open Bits

def multiply (k x : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | b+1, y =>
    let t := multiply k x b (y/2)
    let s := adc k t.1 t.1 0
    let z := adc k s.1 (if y%2 = 0 then 0 else x) 0
    (z.1,t.2+s.2+z.2)

theorem multiply_spec (k x b y : ℕ) (hx : x < 2^k) (hy : y < 2^b) (hxy : x*y < 2^k) :
    multiply k x b y = (x*y,2*k*b) := by
  induction b generalizing y with
  | zero =>
    rw [pow_zero] at hy
    simp [multiply,show y = 0 by omega]
  | succ b ih =>
    rw [pow_succ] at hy
    have he : x*(y/2)+x*(y/2)+(if y%2 = 0 then 0 else x) = x*y := by
      have ht : (if y%2 = 0 then 0 else x) = x*(y%2) := by
        split
        next h => rw [h,mul_zero]
        next => rw [show y%2 = 1 by omega,mul_one]
      rw [ht,← Nat.mul_add,← Nat.mul_add,show y/2+y/2+y%2 = y by omega]
    have ha : x*(y/2) < 2^k := by omega
    have ht : x*(y/2)+x*(y/2) < 2^k := by omega
    have hs : (if y%2 = 0 then 0 else x) < 2^k := by split <;> omega
    simp only [multiply,ih (y/2) (by omega) ha,adc_spec k _ _ 0 ha ha (by decide),
      Nat.add_zero,adc_spec k _ _ 0 ht hs (by decide),he]
    congr 1
    ring

/-- Decode the last shifted residue by adding the complement of the
offset with a carry-in. The high bit determines the sign in the biased
output encoding. -/
def finish (k B x : ℕ) : ℤ × ℕ :=
  let t := adc k x (2^k-1-B) 1
  ((t.1:ℤ) - (2^k:ℕ),t.2)

theorem finish_spec (k B x : ℕ) (hx : x < 2^k) (hb : B < 2^k) :
    finish k B x = ((x:ℤ)-B,k) := by
  simp only [finish,adc_spec k _ (2^k-1-B) 1 hx (by omega) (by decide)]
  congr 1
  omega

end DyadicRank.Wide
