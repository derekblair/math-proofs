import MathProofs.DyadicRank.MomentWidthArena

/-! Bound the search for odd primes through the logarithm of the
request count. The determinant radius itself may be exponential. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le bits_mono)
open Sparse (limit)

abbrev radius (n r : ℕ) := limit (Fin n)^r

def oddBits (h s : ℕ) := 2*(h+s+3)+6

def oddPrice (h s : ℕ) :=
  let b := oddBits h s
  let a := 8*(h+s+3+1)
  2*(b+3)*((b+2)*a)+(a+1)*(PrimeTable.magnitude 2*(b+1))

theorem request_digits (n r : ℕ) :
    bits (Radix.requests (radius n r)) ≤ bits n+bits r+2 := by
  have ht : Radix.requests (radius n r) ≤ Nat.clog 2 (limit (Fin n))*r+2 :=
    (moduli_spec 2 _ (by decide)).1.symm.trans_le (Bits.panel_prime_count _ _)
  exact (bits_mono ht).trans (sum_digits (mul_digits (value_digits (limit_log n))
    (le_refl (bits r))) (show bits 2 ≤ 2 from bits_le (by decide)))

theorem odd_digits (n r : ℕ) :
    bits (PrimeTable.limitFor 2 (Radix.requests (radius n r))) ≤ oddBits (bits n) (bits r) := by
  unfold PrimeTable.limitFor oddBits
  rw [show Nat.clog 2 2 = 1 by decide]
  have ht := (succ_digits _).trans (Nat.succ_le_succ (request_digits n r))
  exact (search_digits _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht) 6)

theorem panel_digits (n r : ℕ) :
    Bits.panelWidth (radius n r) ≤ oddBits (bits n) (bits r) :=
  (clog_digits _).trans (odd_digits n r)

theorem odd_bound (n r : ℕ) :
    Bits.oddSearchRate (Radix.requests (radius n r)) ≤ oddPrice (bits n) (bits r) := by
  have hw := (mark_digits _).trans (Nat.add_le_add_right (odd_digits n r) 3)
  have hc := (clog_digits _).trans (odd_digits n r)
  have ha : Bits.oddFactor (Radix.requests (radius n r)) ≤ 8*(bits n+bits r+3+1) :=
    Nat.mul_le_mul_left 8 (Nat.succ_le_succ ((succ_digits _).trans
      (Nat.succ_le_succ (request_digits n r))))
  dsimp only [Bits.oddSearchRate,oddPrice]
  gcongr

end DyadicRank.MomentWidth
