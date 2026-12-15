/-
  `BoundsD5.lean`: `ReducedWitness`-level `r₀ = 2Δ` regularity/parity,
  exact characterization `mem_casesD5_iff` (72 cells), and `lemma4_bounds_5_16`.
-/

import CasesC6

namespace Erdos149

open scoped Classical
open SimpleGraph

/-- At `r₀ = 2 * Δ`, every `ReducedWitness Δ T` is `Δ`-regular, every clique edge has
    `0` common neighbors, and `k11_count w = 0`. (Generalizes `lemma6_regular` from
    `ReducedWitness6` to plain `ReducedWitness` so it remains valid after `swap01`.) -/
theorem reduced_regular_at_two_delta {Δ T : ℕ} (w : ReducedWitness Δ T)
    (hr₀ : w.r₀ = 2 * Δ) :
    (∀ v : Fin w.n', w.G'.degree v = Δ) ∧
    (∀ u v : Fin w.n', s(u, v) ∈ w.C' →
      (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card = 0) ∧
    k11_count w = 0 := by
  have hdef : ∀ u v : Fin w.n', s(u, v) ∈ w.C' →
      (Δ - w.G'.degree u) + (Δ - w.G'.degree v) +
        (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card = 0 := by
    intro u v huv
    have h := reduced_defect_inequality w huv
    rw [hr₀] at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hmin := reduced_min_degree w v
    have hmax := w.hmaxDeg v
    rw [hr₀] at hmin
    omega
  · intro u v huv
    have h := hdef u v huv
    omega
  · have h := hdef ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
      ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ w.hseed_mem
    unfold k11_count
    omega

/-- Parity lemma on plain `ReducedWitness`: odd `Δ` and `r₀ = 2 * Δ` force `Even w.n'`. -/
theorem reduced_even_of_odd_delta {Δ T : ℕ} (w : ReducedWitness Δ T)
    (hodd : Odd Δ) (hr₀ : w.r₀ = 2 * Δ) : Even w.n' := by
  have hreg := (reduced_regular_at_two_delta w hr₀).1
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

/-- Exact arithmetic characterization of membership in `CasesC6.casesD5` (72 cells). -/
theorem mem_casesD5_iff (n r0 : ℕ) :
    (n, r0) ∈ casesD5 ↔
      (r0 = 5 ∧ 7 ≤ n ∧ n ≤ 13) ∨
      (r0 = 6 ∧ 7 ≤ n ∧ n ≤ 18) ∨
      (r0 = 7 ∧ 7 ≤ n ∧ n ≤ 21) ∨
      (r0 = 8 ∧ 8 ≤ n ∧ n ≤ 22) ∨
      (r0 = 9 ∧ 9 ≤ n ∧ n ≤ 23) ∨
      (r0 = 10 ∧ 10 ≤ n ∧ n ≤ 24 ∧ Even n) := by
  unfold casesD5
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, i, hi, hni, har⟩ | ⟨x, hx, hnx, h10⟩)
    · rcases ha with rfl | rfl | rfl | rfl | rfl <;>
        dsimp [maxND5] at hi hni <;> omega
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨5, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨6, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨7, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨8, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨9, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨10, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨11, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨12, by omega⟩⟩))))
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
            ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, hev⟩)
    · left; refine ⟨5, by simp, n - 7, by dsimp [maxND5]; omega, by omega, rfl⟩
    · left; refine ⟨6, by simp, n - 7, by dsimp [maxND5]; omega, by omega, rfl⟩
    · left; refine ⟨7, by simp, n - 7, by dsimp [maxND5]; omega, by omega, rfl⟩
    · left; refine ⟨8, by simp, n - 8, by dsimp [maxND5]; omega, by omega, rfl⟩
    · left; refine ⟨9, by simp, n - 9, by dsimp [maxND5]; omega, by omega, rfl⟩
    · right
      rw [Nat.even_iff] at hev
      rcases (by omega : n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 ∨ n = 24)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨10, by simp, rfl, rfl⟩
      · exact ⟨12, by simp, rfl, rfl⟩
      · exact ⟨14, by simp, rfl, rfl⟩
      · exact ⟨16, by simp, rfl, rfl⟩
      · exact ⟨18, by simp, rfl, rfl⟩
      · exact ⟨20, by simp, rfl, rfl⟩
      · exact ⟨22, by simp, rfl, rfl⟩
      · exact ⟨24, by simp, rfl, rfl⟩

/-- Exact general-graph reduction case bound for `Δ = 5, T = 16` (analog of `lemma4_bounds_4_12`):
    every `ReducedWitness 5 16` falls into one of the 72 explicit `(n', r₀)` cells in `casesD5`. -/
theorem lemma4_bounds_5_16 (w : ReducedWitness 5 16) :
    (w.n', w.r₀) ∈ casesD5 := by
  have h1 := w.hr₀_ge
  have h2 := w.hr₀_le_two_Δ
  have h3 := w.hT_tight
  have h4 := w.hr₀_le_n'
  have h5 := w.hhandshaking
  have hr₀_mem : w.r₀ = 5 ∨ w.r₀ = 6 ∨ w.r₀ = 7 ∨ w.r₀ = 8 ∨ w.r₀ = 9 ∨ w.r₀ = 10 := by omega
  have h7 : 7 ≤ w.n' := by omega
  have hbud := lemma3_master_budget w
  have hball := lemma4_b_all_eq (by omega : 1 ≤ 5) w
  have hO_card := O_set_card w
  rw [mem_casesD5_iff]
  rcases hr₀_mem with hr5 | hr6 | hr7 | hr8 | hr9 | hr10
  · left
    refine ⟨hr5, h7, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 5) w hO
      have haS_le : a_S w ≤ 0 := by rw [hr5] at hbud; omega
      have hb_le : b_all w ≤ 12 := by rw [hr5] at hball; omega
      have hx_le : x ≤ a_S w := le_trans hx (min_le_right _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; left
    refine ⟨hr6, h7, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 5) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 16 := by rw [hr6] at hball; omega
      have hx_le : x ≤ a_S w := le_trans hx (min_le_right _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; left
    refine ⟨hr7, h7, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 5) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 20 := by rw [hr7] at hball; omega
      have hx_le : x ≤ a_S w := le_trans hx (min_le_right _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; right; left
    refine ⟨hr8, by omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 5) w hO
      have hb_le : b_all w ≤ 24 := by rw [hr8] at hball; omega
      have hx_le : x ≤ 3 := le_trans hx (min_le_left _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; right; right; left
    refine ⟨hr9, by omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 5) w hO
      have hb_le : b_all w ≤ 28 := by rw [hr9] at hball; omega
      have hx_le : x ≤ 3 := le_trans hx (min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · omega
      · have h3mul : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; right; right; right
    refine ⟨hr10, by omega, ?_, reduced_even_of_odd_delta w ⟨2, rfl⟩ hr10⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 5) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 32 := by rw [hr10] at hball; omega
      have hx_aS : x ≤ a_S w := le_trans hx (min_le_right _ _)
      have hx_3 : x ≤ 3 := le_trans hx (min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · rcases (by omega : a_S w ≤ 2 ∨ 3 ≤ a_S w) with ha2 | ha3
        · omega
        · have h2mul : 2 * (O_set w).card ≤ 26 := by omega
          omega
      · have h3mul : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega

/-- Convenience wrapper for `ReducedWitness6 5 16` (compatible with `lemma6_even_of_odd_delta`). -/
theorem lemma4_bounds_5_16_w6 (w : ReducedWitness6 5 16) :
    (w.n', w.r₀) ∈ casesD5 :=
  lemma4_bounds_5_16 w.toReducedWitness

#print axioms reduced_regular_at_two_delta
#print axioms reduced_even_of_odd_delta
#print axioms mem_casesD5_iff
#print axioms lemma4_bounds_5_16
#print axioms lemma4_bounds_5_16_w6

end Erdos149
