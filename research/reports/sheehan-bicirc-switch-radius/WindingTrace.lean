import Mathlib

namespace WindingTrace

/-- The trace recurrence of the signed monomer-dimer transfer matrix
with characteristic polynomial X² + X + 1. -/
def signedTrace : Nat → Int
  | 0 => 2
  | 1 => -1
  | n+2 => -signedTrace (n+1)-signedTrace n

theorem signedTrace_three (n : ℕ) : signedTrace (n+3) = signedTrace n := by
  change signedTrace ((n+1)+2) = signedTrace n
  rw [signedTrace]
  change -signedTrace (n+2)-signedTrace (n+1) = signedTrace n
  rw [signedTrace]
  ring

theorem signedTrace_mod (n : ℕ) : signedTrace n = signedTrace (n % 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · rw [Nat.mod_eq_of_lt h]
    · have he : n-3+3=n := by omega
      have lt : n-3 < n := by omega
      have r := signedTrace_three (n-3)
      rw [he] at r
      rw [r, ih (n-3) lt]
      congr 1
      omega

theorem signedTrace_exact (n : ℕ) :
    signedTrace n = if 3 ∣ n then 2 else -1 := by
  rw [signedTrace_mod]
  have h : n % 3 < 3 := Nat.mod_lt n (by decide)
  have he : 3 ∣ n ↔ n % 3 = 0 := by omega
  interval_cases v : n % 3 <;> simp [he, signedTrace]

/-- Extraction of the number of odd-cardinality tilings from the
unweighted total and the signed total. -/
theorem odd_extraction {even odd total trace : ℤ}
    (ht : total=even+odd) (hs : trace=even-odd) :
    (total-trace)/2=odd := by
  omega

#print axioms signedTrace_three
#print axioms signedTrace_exact
#print axioms odd_extraction
end WindingTrace
