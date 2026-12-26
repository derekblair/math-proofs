import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic

/-! A quantitative deterministic supply of good characteristics. Enumerate
only up to a near-linear function of the requested count plus the bit
length of a common denominator. Discard all its prime divisors. -/
namespace DyadicRank
open Finset

def searchLimit (k : ℕ) := 8 * (k + 1) * (Nat.clog 2 (k+1) + 1)

theorem enough_primes (k : ℕ) : k ≤ (searchLimit k).primeCounting := by
  let c := Nat.clog 2 (k + 1)
  let n := searchLimit k
  let b := 2 * c + 4
  have hn : 1 < n := by
    change 1 < 8 * (k + 1) * (c + 1)
    nlinarith
  have hsize : (k + 1) * b ≤ n := by
    change (k + 1) * (2 * c + 4) ≤ 8 * (k + 1) * (c + 1)
    nlinarith
  have hu : n + 1 ≤ 2 ^ b := by
    have h₁ : k + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide) _
    have h₂ : c + 1 ≤ 2 ^ c := c.lt_two_pow_self
    calc
      n + 1 ≤ 2 * n := by omega
      _ = 16 * ((k+1) * (c+1)) := by unfold n searchLimit c; ring
      _ ≤ 16 * (2 ^ c * 2 ^ c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
      _ = 2 ^ b := by rw [show b = c+c+4 by unfold b; omega, pow_add, pow_add]; ring
  have hu' : Real.log ((n : ℝ) + 1) ≤ (b : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hb := (Real.log_le_log (by positivity : 0 < (n : ℝ))
    (show (n : ℝ) ≤ n + 1 by linarith)).trans hu'
  have hsize' : ((k : ℝ) + 1) * b ≤ n := by exact_mod_cast hsize
  have h : (k : ℝ) ≤ n.primeCounting := by
    apply le_trans _ (Chebyshev.pi_ge n)
    rw [le_div_iff₀ (Real.log_pos hn')]
    have ht := mul_le_mul_of_nonneg_right hsize' (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)]
  exact_mod_cast h

theorem excluded_le (D : ℕ) (hD : 0 < D) : D.primeFactors.card ≤ Nat.clog 2 D := by
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
  calc
    _ = ∏ _p ∈ D.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ D.primeFactors, p :=
      prod_le_prod (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
    _ ≤ D := Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
    _ ≤ _ := Nat.le_pow_clog (by decide) _

def pool (D k : ℕ) :=
  (Nat.primesLE (searchLimit (k + Nat.clog 2 D))).filter (fun p => ¬p ∣ D)

def primes (D k : ℕ) := ((pool D k).sort (· ≤ ·)).take k

theorem prime_bound (D k p : ℕ) (h : p ∈ primes D k) :
    p ≤ searchLimit (k + Nat.clog 2 D) := by
  have hp : p ∈ pool D k := (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take h)
  exact Nat.le_of_mem_primesLE (mem_filter.mp hp).1

private theorem lower_prod (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) :
    2 ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p List.mem_cons_self).two_le
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem primes_spec (D : ℕ) (hD : 0 < D) (k : ℕ) :
    (primes D k).length = k ∧ (primes D k).Pairwise Nat.Coprime ∧
    (∀ p ∈ primes D k, p.Prime ∧ p.Coprime D) ∧ 2 ^ k ≤ (primes D k).prod := by
  have hlen : k ≤ (pool D k).card := by
    have h := enough_primes (k + Nat.clog 2 D)
    rw [← Nat.primesLE_card_eq_primeCounting] at h
    have he : pool D k = Nat.primesLE (searchLimit (k + Nat.clog 2 D)) \ D.primeFactors := by
      ext p
      simp only [pool, mem_filter, mem_sdiff, Nat.mem_primeFactors, Nat.mem_primesLE]
      grind
    rw [he]
    have ht : k + Nat.clog 2 D ≤ (Nat.primesLE (searchLimit (k + Nat.clog 2 D)) \
        D.primeFactors).card + D.primeFactors.card :=
      h.trans card_le_card_sdiff_add_card
    have := excluded_le D hD
    omega
  have hl : (primes D k).length = k := by
    rw [primes, List.length_take, length_sort, min_eq_left hlen]
  have hg (p) (hp : p ∈ primes D k) : Nat.Prime p ∧ Nat.Coprime p D := by
    have hm : p ∈ pool D k := (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hp)
    obtain ⟨hx,hy⟩ := mem_filter.mp hm
    have hq := Nat.prime_of_mem_primesLE hx
    exact ⟨hq, hq.coprime_iff_not_dvd.mpr hy⟩
  refine ⟨hl, ?_, hg, ?_⟩
  · have hu : (primes D k).Nodup := (sort_nodup (pool D k) (· ≤ ·)).take
    exact hu.pairwise_of_forall_ne fun p hp q hq =>
      (Nat.coprime_primes (hg p hp).1 (hg q hq).1).mpr
  · have h := lower_prod (primes D k) (fun p hp => (hg p hp).1)
    rwa [hl] at h

end DyadicRank
