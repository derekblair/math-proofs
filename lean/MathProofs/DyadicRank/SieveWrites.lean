import MathProofs.DyadicRank.PrimeFlags

/-! Bound all writes even when a composite is marked many times.
Divisions below occur only in the proof. Each dyadic block contributes
at most N. Scan and initialization are charged separately. -/
namespace DyadicRank.PrimeTable
open Finset

def harmonic (N m : ℕ) := ∑ j ∈ range m, N/(j+1)

theorem block (N m : ℕ) : harmonic N (m+m) ≤ harmonic N m + N := by
  rw [harmonic,sum_range_add]
  refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_div_le N m)) _
  by_cases h : m = 0
  · simp [h]
  · calc
      _ ≤ ∑ _j ∈ range m, N/m :=
        sum_le_sum fun j _ => Nat.div_le_div_left (by omega) (by omega)
      _ = _ := by simp

theorem dyadic (N k : ℕ) : harmonic N (2^k) ≤ (k+1)*N := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    rw [pow_succ,mul_two,Nat.succ_mul]
    exact (block _ _).trans (Nat.add_le_add_right ih _)

theorem layers_cost (N k : ℕ) : (layers N k).writes ≤ harmonic N k := by
  induction k with
  | zero => simp [layers,harmonic]
  | succ k ih =>
    rw [layers,cross,harmonic,sum_range_succ]
    exact (strike_cost _ _ _ _ _ (by omega) (by omega)).trans
      (Nat.add_le_add ih (Nat.div_le_div_left (by omega) (by omega)))

theorem writes_le (N : ℕ) :
    (layers N N).writes ≤ (Nat.clog 2 N + 1)*N := by
  apply (layers_cost N N).trans
  refine le_trans ?_ (dyadic N (Nat.clog 2 N))
  exact sum_le_sum_of_subset (range_mono (Nat.le_pow_clog (by decide) _))

def transfers (N : ℕ) := (N+1) + (layers N N).writes + (N+1) + (scan N).length

theorem transfers_le (N : ℕ) :
    transfers N ≤ (Nat.clog 2 N + 4)*N + 3 := by
  have hs : (scan N).length ≤ N+1 := (List.length_filter_le _ _).trans_eq List.length_range
  have hw := writes_le N
  unfold transfers
  rw [Nat.add_mul] at hw ⊢
  omega

end DyadicRank.PrimeTable
