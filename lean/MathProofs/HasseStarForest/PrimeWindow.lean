import Mathlib

namespace HasseStarForest.PrimeSearch
open Finset Real

/-- A deliberately loose quadratic inverse bound for the prime counting function. -/
theorem many_primes (m : ℕ) (hm : 1 ≤ m) :
    m ≤ Nat.primeCounting ((8*m)^2) := by
  let n := (8*m)^2
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (n : ℝ) = (8*(m : ℝ))^2 := by simp [n]
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; nlinarith
  have hl : log n ≤ 16 * (m : ℝ) - 2 := by
    rw [hn, log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show 0 < 8*(m : ℝ) by positivity)]
  have hs : log ((n : ℝ)+1) ≤ 1 + log n := by
    calc
      _ ≤ log (2*(n : ℝ)) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by linarith)]
        linarith [log_two_lt_d9]
  change m ≤ Nat.primeCounting n
  by_contra! bad
  have hb : (Nat.primeCounting n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt bad
  have hc := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  have u := mul_le_mul_of_nonneg_right hb (log_nonneg hn1)
  have v := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)
  have l := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg n)
  nlinarith

theorem window (b k : ℕ) :
    ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i, b < p i) ∧ (∀ i, p i ≤ (8*(b+k+1))^2) := by
  let s := Nat.primesLE ((8*(b+k+1))^2)
  let t := s \ range (b+1)
  have h : b+k+1 ≤ s.card := by
    unfold s
    rw [Nat.primesLE_card_eq_primeCounting]
    exact many_primes _ (by omega)
  have ht : k ≤ t.card := by
    have a := le_card_sdiff (range (b+1)) s
    rw [card_range] at a
    unfold t
    omega
  obtain ⟨u, hu, hk⟩ := exists_subset_card_eq ht
  let e := (Fintype.equivFinOfCardEq (show Fintype.card u = k by simpa using hk)).symm
  have spec (i : Fin k) := mem_sdiff.mp (hu (e i).property)
  exact ⟨fun i => (e i).val, fun i => (Nat.mem_primesLE.mp (spec i).1).2,
    Subtype.val_injective.comp e.injective,
    fun i => Nat.le_of_not_gt (fun hi => (spec i).2 (mem_range.mpr hi)),
    fun i => (Nat.mem_primesLE.mp (spec i).1).1⟩

end HasseStarForest.PrimeSearch
