import Mathlib

/-!
# The prime search of the reduction: `k` primes above a threshold, each at most `2 ^ k` times it

The reduction asks for `k` distinct primes, each above a threshold `t` (the number of anchors,
the total size `T + 1 + ∑ d` and the code bound `N` of §3 and §4 of the record).  Bertrand's
postulate, `Nat.exists_prime_lt_and_le_two_mul`, puts a prime in the doubling interval
`(n, 2 * n]` of every positive `n`.  `bertrandPrime n` is the least such prime;
`primeSeq t` iterates it: `primeSeq t 0` lies in `(t, 2 * t]` and `primeSeq t (i + 1)` in
`(primeSeq t i, 2 * primeSeq t i]`.  The sequence is strictly increasing, so its first `k` terms
are distinct primes, all above `t`, and the `i`-th is at most `2 ^ (i + 1) * t`
(`exists_primes`).  That the search is fixed-parameter tractable (trial division in each
doubling interval) is written.
-/

namespace HasseStarForest.PrimeSearch

/-- Bertrand's postulate as used here: a prime in the doubling interval of every `n`, the
interval `(1, 2]` serving `n = 0`. -/
theorem exists_double (n : ℕ) : ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * max 1 n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (max 1 n) (by omega)
  exact ⟨p, hp, by omega, h2⟩

/-- The least prime in Bertrand's doubling interval `(n, 2 * n]` of a positive `n`; `3` for
`n = 0`, the interval being that of `1`. -/
noncomputable def bertrandPrime (n : ℕ) : ℕ := Nat.find (exists_double n)

theorem bertrandPrime_spec (n : ℕ) :
    (bertrandPrime n).Prime ∧ n < bertrandPrime n ∧ bertrandPrime n ≤ 2 * max 1 n :=
  Nat.find_spec (exists_double n)

theorem bertrandPrime_prime (n : ℕ) : (bertrandPrime n).Prime := (bertrandPrime_spec n).1

theorem one_le_bertrandPrime (n : ℕ) : 1 ≤ bertrandPrime n := (bertrandPrime_prime n).one_le

theorem lt_bertrandPrime (n : ℕ) : n < bertrandPrime n := (bertrandPrime_spec n).2.1

theorem bertrandPrime_le_two_mul (n : ℕ) (hn : 1 ≤ n) : bertrandPrime n ≤ 2 * n := by
  have h := (bertrandPrime_spec n).2.2
  simp only [Nat.max_eq_right hn] at h
  exact h

/-- The iterated Bertrand primes above `t`: the first prime after `t` in its doubling interval,
then the first prime after that one, and so on. -/
noncomputable def primeSeq (t : ℕ) : ℕ → ℕ
  | 0 => bertrandPrime t
  | i + 1 => bertrandPrime (primeSeq t i)

theorem primeSeq_prime (t : ℕ) (i : ℕ) : (primeSeq t i).Prime := by
  cases i with
  | zero => exact bertrandPrime_prime t
  | succ i => exact bertrandPrime_prime _

theorem one_le_primeSeq (t : ℕ) (i : ℕ) : 1 ≤ primeSeq t i := (primeSeq_prime t i).one_le

theorem primeSeq_lt_succ (t : ℕ) (i : ℕ) : primeSeq t i < primeSeq t (i + 1) :=
  lt_bertrandPrime _

/-- Every term lies above the threshold `t`. -/
theorem lt_primeSeq (t : ℕ) (i : ℕ) : t < primeSeq t i := by
  induction i with
  | zero => exact lt_bertrandPrime t
  | succ i ih => exact lt_trans ih (primeSeq_lt_succ t i)

theorem le_primeSeq (t : ℕ) (ht : 1 ≤ t) (i : ℕ) : primeSeq t i ≤ 2 ^ (i + 1) * t := by
  induction i with
  | zero =>
      simpa only [primeSeq, Nat.zero_add, Nat.pow_one] using bertrandPrime_le_two_mul t ht
  | succ i ih =>
    refine le_trans (bertrandPrime_le_two_mul _ (one_le_primeSeq t i)) ?_
    rw [show 2 ^ (i + 1 + 1) * t = 2 * (2 ^ (i + 1) * t) by ring]
    exact Nat.mul_le_mul_left 2 ih

/-- The sequence is strictly increasing. -/
theorem strictMono_primeSeq (t : ℕ) : StrictMono (primeSeq t) :=
  strictMono_nat_of_lt_succ (primeSeq_lt_succ t)

theorem injective_primeSeq (t : ℕ) : Function.Injective (primeSeq t) :=
  (strictMono_primeSeq t).injective

/-- Distinct terms are coprime. -/
theorem coprime_primeSeq (t : ℕ) {i j : ℕ} (h : i ≠ j) :
    Nat.Coprime (primeSeq t i) (primeSeq t j) :=
  (Nat.coprime_primes (primeSeq_prime t i) (primeSeq_prime t j)).mpr
    (fun he => h (injective_primeSeq t he))

/-- **The prime search.**  Above every positive threshold `t` there are `k` distinct primes, all
at most `2 ^ k` times `t`. -/
theorem exists_primes (t : ℕ) (ht : 1 ≤ t) (k : ℕ) :
    ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧ (∀ i, t < p i) ∧
      (∀ i, p i ≤ 2 ^ k * t) := by
  refine ⟨fun i => primeSeq t i.val, fun i => primeSeq_prime t i.val, ?_,
    fun i => lt_primeSeq t i.val, fun i => ?_⟩
  · intro i j hij
    exact Fin.val_injective (injective_primeSeq t hij)
  · have hi := i.isLt
    exact le_trans (le_primeSeq t ht i.val)
      (Nat.mul_le_mul_right t (Nat.pow_le_pow_right (n := 2) (by omega) (by omega)))

end HasseStarForest.PrimeSearch
