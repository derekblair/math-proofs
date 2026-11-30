module

public import D6.Core.Budget_B

/-!
# D6.BoundsD6

Stage-0 general-graph case table `casesD6` (`151` `(n, r0)` cells for `Δ = 6, T = 21`)
and formal exhaustion proof `lemma4_bounds_6_21`.
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

def maxND6 : ℕ → ℕ
  | 6 => 22
  | 7 => 26
  | 8 => 30
  | 9 => 31
  | 10 => 32
  | 11 => 33
  | 12 => 34
  | _ => 0

def casesD6 : List (ℕ × ℕ) :=
  ((List.range 16).map fun i => (7 + i, 6)) ++
  ((List.range 20).map fun i => (7 + i, 7)) ++
  ((List.range 23).map fun i => (8 + i, 8)) ++
  ((List.range 23).map fun i => (9 + i, 9)) ++
  ((List.range 23).map fun i => (10 + i, 10)) ++
  ((List.range 23).map fun i => (11 + i, 11)) ++
  ((List.range 23).map fun i => (12 + i, 12))

theorem casesD6_length : casesD6.length = 151 := by
  simp [casesD6]

theorem mem_casesD6_iff (n r0 : ℕ) :
    (n, r0) ∈ casesD6 ↔
      (r0 = 6 ∧ 7 ≤ n ∧ n ≤ 22) ∨
      (r0 = 7 ∧ 7 ≤ n ∧ n ≤ 26) ∨
      (r0 = 8 ∧ 8 ≤ n ∧ n ≤ 30) ∨
      (r0 = 9 ∧ 9 ≤ n ∧ n ≤ 31) ∨
      (r0 = 10 ∧ 10 ≤ n ∧ n ≤ 32) ∨
      (r0 = 11 ∧ 11 ≤ n ∧ n ≤ 33) ∨
      (r0 = 12 ∧ 12 ≤ n ∧ n ≤ 34) := by
  unfold casesD6
  simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ((((((⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) |
      ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) <;>
      omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
            ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · left; left; left; left; left; left; exact ⟨n - 7, by omega, by omega, rfl⟩
    · left; left; left; left; left; right; exact ⟨n - 7, by omega, by omega, rfl⟩
    · left; left; left; left; right; exact ⟨n - 8, by omega, by omega, rfl⟩
    · left; left; left; right; exact ⟨n - 9, by omega, by omega, rfl⟩
    · left; left; right; exact ⟨n - 10, by omega, by omega, rfl⟩
    · left; right; exact ⟨n - 11, by omega, by omega, rfl⟩
    · right; exact ⟨n - 12, by omega, by omega, rfl⟩

theorem lemma4_bounds_6_21 (w : ReducedWitness 6 21) :
    (w.n', w.r₀) ∈ casesD6 := by
  have h1 := w.hr₀_ge
  have h2 := w.hr₀_le_two_Δ
  have h3 := w.hT_tight
  have h4 := w.hr₀_le_n'
  have h5 := w.hhandshaking
  have hr₀_mem : w.r₀ = 6 ∨ w.r₀ = 7 ∨ w.r₀ = 8 ∨ w.r₀ = 9 ∨ w.r₀ = 10 ∨
      w.r₀ = 11 ∨ w.r₀ = 12 := by omega
  have h7 : 7 ≤ w.n' := by omega
  have hball := lemma4_b_all_eq w
  have hO_card := O_set_card w
  rw [mem_casesD6_iff]
  rcases hr₀_mem with hr6 | hr7 | hr8 | hr9 | hr10 | hr11 | hr12
  · left
    refine ⟨hr6, h7, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 20 := by rw [hr6] at hball; omega
      have hx_le : x ≤ a_S w := Nat.le_trans hx (Nat.min_le_right _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; left
    refine ⟨hr7, h7, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 25 := by rw [hr7] at hball; omega
      have hx_le : x ≤ a_S w := Nat.le_trans hx (Nat.min_le_right _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; left
    refine ⟨hr8, by omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 30 := by rw [hr8] at hball; omega
      have hx_le : x ≤ a_S w := Nat.le_trans hx (Nat.min_le_right _ _)
      have hx_4 : x ≤ 4 := Nat.le_trans hx (Nat.min_le_left _ _)
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · omega
      · have h2mul : 2 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; right; left
    refine ⟨hr9, by omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w ≤ 35 := by rw [hr9] at hball; omega
      have hx_4 : x ≤ 4 := Nat.le_trans hx (Nat.min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · omega
      · have h3mul : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; right; right; left
    refine ⟨hr10, by omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w ≤ 40 := by rw [hr10] at hball; omega
      have hx_4 : x ≤ 4 := Nat.le_trans hx (Nat.min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · omega
      · have h3mul : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; right; right; right; left
    refine ⟨hr11, by omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w ≤ 45 := by rw [hr11] at hball; omega
      have hx_4 : x ≤ 4 := Nat.le_trans hx (Nat.min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · omega
      · have h3mul : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · right; right; right; right; right; right
    refine ⟨hr12, by omega, ?_⟩
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 50 := by rw [hr12] at hball; omega
      have hx_le : x ≤ a_S w := Nat.le_trans hx (Nat.min_le_right _ _)
      have hx_4 : x ≤ 4 := Nat.le_trans hx (Nat.min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · omega
      · have h3mul : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega

end

end D6
