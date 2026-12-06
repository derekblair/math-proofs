import Mathlib

namespace URMSignedRank

/-- Signed total of ordered merging histories: each step takes the next
element on either side or simultaneously takes both next elements. -/
def mergeWeight : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | m+1, 0 => -mergeWeight m 0
  | 0, n+1 => -mergeWeight 0 n
  | m+1, n+1 => -mergeWeight m (n+1) - mergeWeight (m+1) n - mergeWeight m n
termination_by m n => m+n

theorem mergeWeight_eq (m n : ℕ) : mergeWeight m n = (-1 : ℤ)^(m+n) := by
  cases m with
  | zero =>
    cases n with
    | zero => simp [mergeWeight]
    | succ n =>
      rw [mergeWeight, mergeWeight_eq 0 n]
      simp [pow_succ]
  | succ m =>
    cases n with
    | zero =>
      rw [mergeWeight, mergeWeight_eq m 0]
      simp [pow_succ]
    | succ n =>
      rw [mergeWeight, mergeWeight_eq m (n+1), mergeWeight_eq (m+1) n,
        mergeWeight_eq m n]
      rw [show m+(n+1) = m+n+1 by omega, show m+1+n = m+n+1 by omega,
        show m+1+(n+1) = m+n+1+1 by omega]
      simp only [pow_succ]
      ring
termination_by m+n

#print axioms mergeWeight_eq


open Finset

/-- Euler sign cancellation for a nonempty available batch. -/
theorem nonemptyBatch {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : s.Nonempty) :
    (∑ t ∈ s.powerset.erase ∅, -(-1 : ℤ)^t.card) = 1 := by
  have hp : (∑ t ∈ s.powerset, (-1 : ℤ)^t.card) = 0 := by
    simpa [Nat.ne_of_gt (card_pos.mpr h)] using sum_pow_mul_eq_add_pow (-1 : ℤ) 1 s
  have he : (∅ : Finset ι) ∈ s.powerset := by simp
  have hs := sum_erase_add _ (fun t : Finset ι => (-1 : ℤ)^t.card) he
  rw [hp] at hs
  simp only [card_empty, pow_zero] at hs
  rw [sum_neg_distrib]
  linarith

#print axioms nonemptyBatch

end URMSignedRank
