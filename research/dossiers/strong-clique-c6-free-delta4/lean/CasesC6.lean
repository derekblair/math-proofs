/-
  `CasesC6.lean`: Exact case enumerations and Lemma 3/4/6 bounds for `Δ = 4, T = 12` (34 cases)
  and `Δ = 5, T = 16` (72 cases, including `Even n'` at `r₀ = 10`).
-/

import ReductionC6
import Lemmas6

namespace Erdos149

open scoped Classical
open SimpleGraph

/-! ### Part 1: `Δ = 4, T = 12` (`34` cases, `n ≤ 16`) -/

def casesD4 : List (ℕ × ℕ) :=
  ((List.range 7).map fun i => (6 + i, 5)) ++
  ((List.range 9).map fun i => (6 + i, 6)) ++
  ((List.range 9).map fun i => (7 + i, 7)) ++
  ((List.range 9).map fun i => (8 + i, 8))

theorem casesD4_length : casesD4.length = 34 := rfl

theorem mem_casesD4_iff (n r0 : ℕ) :
    (n, r0) ∈ casesD4 ↔
      (r0 = 5 ∧ 6 ≤ n ∧ n ≤ 12) ∨
      (r0 = 6 ∧ 6 ≤ n ∧ n ≤ 14) ∨
      (r0 = 7 ∧ 7 ≤ n ∧ n ≤ 15) ∨
      (r0 = 8 ∧ 8 ≤ n ∧ n ≤ 16) := by
  unfold casesD4
  simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (((⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) | ⟨i, hi, rfl, rfl⟩) | ⟨i, hi, rfl, rfl⟩) <;>
      omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · left; left; left; exact ⟨n - 6, by omega, by omega, rfl⟩
    · left; left; right; exact ⟨n - 6, by omega, by omega, rfl⟩
    · left; right; exact ⟨n - 7, by omega, by omega, rfl⟩
    · right; exact ⟨n - 8, by omega, by omega, rfl⟩

/-- Exact reduction case bound for `Δ = 4, T = 12`: every `ReducedWitness 4 12`
    falls into one of the 34 explicit `(n', r₀)` cells in `casesD4`. -/
theorem lemma4_bounds_4_12 (w : ReducedWitness 4 12) :
    (w.n', w.r₀) ∈ casesD4 := by
  have h1 := w.hr₀_ge
  have h2 := w.hr₀_le_two_Δ
  have h3 := w.hT_tight
  have h4 := w.hn'_bound
  have h5 := w.hhandshaking
  have hr₀_mem : w.r₀ = 5 ∨ w.r₀ = 6 ∨ w.r₀ = 7 ∨ w.r₀ = 8 := by omega
  have h6 : 6 ≤ w.n' := by omega
  have hbud := lemma3_master_budget w
  have hball := lemma4_b_all_eq (by omega : 1 ≤ 4) w
  have hO_card := O_set_card w
  rw [mem_casesD4_iff]
  rcases hr₀_mem with hr5 | hr6 | hr7 | hr8
  · left
    refine ⟨hr5, h6, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 4) w hO
      have haS_le : a_S w ≤ 1 := by rw [hr5] at hbud; omega
      have hb_le : b_all w + 2 * a_S w ≤ 9 := by rw [hr5] at hball; omega
      have hx_le : x ≤ a_S w := le_trans hx (min_le_right _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; left
    refine ⟨hr6, h6, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 4) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 12 := by rw [hr6] at hball; omega
      have hx_le : x ≤ 2 := le_trans hx (min_le_left _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; left
    refine ⟨hr7, by have := w.hr₀_le_n'; omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 4) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 15 := by rw [hr7] at hball; omega
      have hx_le : x ≤ 2 := le_trans hx (min_le_left _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; right
    refine ⟨hr8, by have := w.hr₀_le_n'; omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 4) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 18 := by rw [hr8] at hball; omega
      have hx_aS : x ≤ a_S w := le_trans hx (min_le_right _ _)
      have hx_2 : x ≤ 2 := le_trans hx (min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · rcases (by omega : a_S w ≤ 1 ∨ 2 ≤ a_S w) with ha1 | ha2
        · omega
        · have h2mul : 2 * (O_set w).card ≤ 14 := by omega
          omega
      · have h3mul : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega

/-! ### Part 2: Parity Lemma at `r₀ = 2Δ` and `Δ = 5, T = 16` (`72` cases, `n ≤ 24`) -/

/-- When `Δ` is odd and `r₀ = 2Δ`, `Δ`-regularity (`lemma6_regular`) forces `Even w.n'`. -/
theorem lemma6_even_of_odd_delta {Δ T : ℕ} (w : ReducedWitness6 Δ T)
    (hodd : Odd Δ) (hr₀ : w.r₀ = 2 * Δ) : Even w.n' := by
  have hreg := (lemma6_regular w hr₀).1
  have hsum := w.G'.sum_degrees_eq_twice_card_edges
  have hleft : ∑ v : Fin w.n', w.G'.degree v = w.n' * Δ := by
    calc ∑ v : Fin w.n', w.G'.degree v
        = ∑ _v : Fin w.n', Δ := Finset.sum_congr rfl fun v _ => hreg v
      _ = w.n' * Δ := by simp [Finset.sum_const, smul_eq_mul]
  rw [hleft] at hsum
  obtain ⟨m, hm⟩ := hodd
  have h1 : w.n' * (2 * m + 1) = 2 * w.G'.edgeFinset.card :=
    (congrArg (w.n' * ·) hm.symm).trans hsum
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm w.n' 2 m] at h1
  rw [Nat.even_iff]
  omega

def maxND5 (r0 : ℕ) : ℕ :=
  if r0 = 5 then 13
  else if r0 = 6 then 18
  else if r0 = 7 then 21
  else if r0 = 8 then 22
  else if r0 = 9 then 23
  else 24

def casesD5 : List (ℕ × ℕ) :=
  ([5, 6, 7, 8, 9]).flatMap (fun r0 =>
    let lo := max r0 7
    let hi := maxND5 r0
    (List.range (hi + 1 - lo)).map fun i => (lo + i, r0)) ++
  ([10, 12, 14, 16, 18, 20, 22, 24]).map fun n => (n, 10)

theorem casesD5_length : casesD5.length = 72 := rfl

end Erdos149
