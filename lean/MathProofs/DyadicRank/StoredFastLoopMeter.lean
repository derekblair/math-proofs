import MathProofs.DyadicRank.StoredFastLoopTree

/-! Word requests of the batch loops outside the support scan.
Count both comparator reads as well as the copy in a merge. Count
initialization even for a spare buffer. -/
namespace DyadicRank.StoredBit.FastLoop
open Batch (bits)

def transferCount (a m : ℕ) (pool spare tests : ℕ)
    (columns guards probes pivots : ℕ) :=
  pool + spare + moves (bits m) 1 m + tests +
    (a*a + a + a + a*(a+1)) + a +
    columns + guards + m + a*columns + 3*a*m + probes +
    (4 + 2*a + 4*a*a)*pivots

/-- The read for the head of a column is distinct from the quotient
guard. Each hit causes a second key read for its remainder. A pivot
copies one identifier, writes the column number, rereads its pivot
entry, normalizes a row and updates the full square. -/
def meter (a m : ℕ) :=
  transferCount a m (2*a) m (moves (bits m) 1 m) m (m+m) (a*m) a

theorem transfer_le {a m pool spare tests columns guards probes pivots : ℕ}
    (hpool : pool ≤ 2*a) (hspare : spare ≤ m) (htests : tests ≤ moves (bits m) 1 m)
    (hc : columns ≤ m) (hg : guards ≤ m+columns) (hs : probes ≤ a*columns)
    (hp : pivots ≤ a) :
    transferCount a m pool spare tests columns guards probes pivots ≤ meter a m := by
  have := Nat.mul_le_mul_left a hc
  have := Nat.mul_le_mul_left (4 + 2*a + 4*a*a) hp
  unfold meter transferCount
  omega

theorem meter_le (a m : ℕ) :
    meter a m ≤ 18 * (1 + a*m + a^3 + moves (bits m) 1 m) + 5*m := by
  have h₁ : a ≤ a^3 := Nat.le_self_pow (by decide) _
  have h₂ : a^2 ≤ a^3 := by
    by_cases ha : a = 0
    · simp [ha]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [show meter a m =
    2*moves (bits m) 1 m + 5*m + 10*a + 4*a^2 + 5*(a*m) + 4*a^3 by
      unfold meter transferCount
      ring]
  omega

def localFee (u : Level) :=
  support u + (u.sizes.map fun x => meter x.1 x.2).sum

theorem meter_sum (xs : List (ℕ × ℕ)) :
    (xs.map fun x => meter x.1 x.2).sum ≤
      18 * ((xs.map fun x => 1 + x.1*x.2 + x.1^3).sum + sortCharge xs) +
      5 * (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    unfold sortCharge at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add (meter_le x.1 x.2) ih).trans_eq (by ring)

end DyadicRank.StoredBit.FastLoop
