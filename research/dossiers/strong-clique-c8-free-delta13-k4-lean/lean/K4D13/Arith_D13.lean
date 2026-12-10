module

public import KGLow.Staircase_Arith

/-!
  #6 `K4D13.Arith_D13`: Pure `Init` arithmetic engine for `k = 4, Δ ≥ 13` (ZERO Mathlib).
  Proves **Lemma 6.1** (`strict_deficit_d13`) and **Lemma 6.3** (`b0_ham_margin_d13`,
  `shift_d13_ge`, `lemma_case2a_d13`, `lemma_case2b_d13`) across all three modes
  (Mode A1, Mode Eq13, Mode Stab14) for `d ∈ {0, 1, 2}` (**E5** local `int_sq_nonneg`).
-/

namespace K4D13

open KGLow

@[expose] public section

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hnn : 0 ≤ -x := Int.neg_nonneg.mpr h
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    exact hsq ▸ Int.mul_nonneg hnn hnn

/-- **Lemma 6.1 (`Strict-Deficit`):** For `Δ ≥ 13`, `T ≤ 2`, `|U| ≤ 4`,
`|U|Δ + T(2T + 1) + (Δ - 13) + 8 ≤ 7(Δ - 3)`. -/
theorem strict_deficit_d13 {Δ T u : Nat} (hΔ : 13 ≤ Δ) (hT : T ≤ 2) (hu : u ≤ 4) :
    u * Δ + T * (2 * T + 1) + (Δ - 13) + 8 ≤ 7 * (Δ - 3) := by
  have huΔ : u * Δ ≤ 4 * Δ := Nat.mul_le_mul_right Δ hu
  have hTT : T * (2 * T + 1) ≤ 10 := by
    have h1 : T * (2 * T + 1) ≤ 2 * (2 * 2 + 1) := Nat.mul_le_mul hT (by omega)
    omega
  omega

/-- **Lemma 6.3(1) (`Case 1, b = 0, d ∈ {1, 2}`):** `baseZ 4 Δ δ d ≥ d(6 - d) + 2`. -/
theorem b0_ham_margin_d13 {Δ δ d : Int} (hΔ : 13 ≤ Δ)
    (hmode : δ = 0 ∨ (Δ = 13 ∧ δ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13))
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    d * (6 - d) + 2 ≤ baseZ 4 Δ δ d := by
  rcases hmode with rfl | ⟨rfl, rfl⟩ | ⟨h14, rfl⟩
  · have hid : baseZ 4 Δ 0 d - baseZ 4 13 0 d = 2 * (d * (Δ - 13)) := by unfold baseZ; grind
    have hnn : 0 ≤ d * (Δ - 13) := Int.mul_nonneg (by omega) (by omega)
    have hbase : d * (6 - d) + 2 ≤ baseZ 4 13 0 d := by
      rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;> unfold baseZ <;> omega
    omega
  · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;> unfold baseZ <;> omega
  · have hid : baseZ 4 Δ (Δ - 13) d - baseZ 4 13 0 d = 2 * (d * (Δ - 13) - (Δ - 13)) := by
      unfold baseZ; grind
    have hds : Δ - 13 ≤ d * (Δ - 13) := by
      have := Int.mul_le_mul_of_nonneg_right hd1 (by omega : 0 ≤ Δ - 13)
      simpa using this
    have hbase : d * (6 - d) + 2 ≤ baseZ 4 13 0 d := by
      rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;> unfold baseZ <;> omega
    omega

/-- **Lemma 6.3(2) (`Unified Shift, b ≥ 1`):** `lowerZ 4 13 δ₀ d b j ≤ lowerZ 4 Δ δ d b j`. -/
theorem shift_d13_ge {Δ δ δ₀ d b j : Int} (hΔ : 13 ≤ Δ)
    (hmode : (δ = 0 ∧ δ₀ = 0) ∨ (Δ = 13 ∧ δ = 1 ∧ δ₀ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13 ∧ δ₀ = 0))
    (hb : 1 ≤ b) (hj : 0 ≤ j) (hd : 0 ≤ d) :
    lowerZ 4 13 δ₀ d b j ≤ lowerZ 4 Δ δ d b j := by
  rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h14, rfl, rfl⟩
  · have hsh := stability_shift_ge (k := 4) (Δ₀ := 13) (s := Δ - 13) (δ := 0)
      (d := d) (b := b) (j := j) (by omega) hb hj hd (Or.inl rfl)
    rwa [show (13 : Int) + (Δ - 13) = Δ by omega] at hsh
  · exact Int.le_refl _
  · have hsh := stability_shift_ge (k := 4) (Δ₀ := 13) (s := Δ - 13) (δ := Δ - 13)
      (d := d) (b := b) (j := j) (by omega) hb hj hd (Or.inr rfl)
    rwa [show (13 : Int) + (Δ - 13) = Δ by omega] at hsh

/-- **Lemma 6.3(3) (`Case 2a, m ≤ 2`):** `(m - j)(m - j - 1) ≤ 2` and `20 ≤ lowerZ 4 13 δ₀ d b j`. -/
theorem lemma_case2a_d13 {δ₀ d b j : Int} (hδ₀ : δ₀ = 0 ∨ δ₀ = 1)
    (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (_hb1 : 1 ≤ b)
    (hm2 : 7 - d - b ≤ 2) (hj0 : 0 ≤ j) (hjm : j ≤ 7 - d - b) :
    (7 - d - b - j) * (6 - d - b - j) ≤ 2 ∧ 20 ≤ lowerZ 4 13 δ₀ d b j := by
  constructor
  · have hcases : 7 - d - b - j = 0 ∨ 7 - d - b - j = 1 ∨ 7 - d - b - j = 2 := by omega
    rcases hcases with h | h | h
    · rw [h, show 6 - d - b - j = -1 by omega]; decide
    · rw [h, show 6 - d - b - j = 0 by omega]; decide
    · rw [h, show 6 - d - b - j = 1 by omega]; decide
  · have hβ : betaIIZ 4 13 d ≤ betaStarZ 4 13 d j := Int.le_max_right _ _
    have hbj : 0 ≤ b + j := by omega
    have hmul : 2 * betaIIZ 4 13 d * (b + j) ≤ 2 * betaStarZ 4 13 d j * (b + j) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hbj
    unfold lowerZ
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;>
      · unfold betaIIZ baseZ at *; omega

/-- **Lemma 6.3(4) (`Case 2b, m ≥ 3`):** `lowerZ 4 13 δ₀ d b j ≥ (d + b)(6 - d - b) + 3`. -/
theorem lemma_case2b_d13 {δ₀ d b j : Int} (hδ₀ : δ₀ = 0 ∨ δ₀ = 1)
    (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hb1 : 1 ≤ b)
    (hm3 : 3 ≤ 7 - d - b) (hj0 : 0 ≤ j) (hjm : j ≤ 7 - d - b) :
    (d + b) * (6 - d - b) + 3 ≤ lowerZ 4 13 δ₀ d b j := by
  have hbb : b ≤ b * b := by
    have := Int.mul_le_mul_of_nonneg_left hb1 (by omega : (0 : Int) ≤ b)
    simpa using this
  rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
  · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · have hid : lowerZ 4 13 δ₀ 0 b 0 - (0 + b) * (6 - 0 - b) =
          b * b + 2 * b + 2 - 2 * δ₀ := by
        unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; grind
      have hsq := int_sq_nonneg b; omega
    · have hid : lowerZ 4 13 δ₀ 1 b 0 - (1 + b) * (6 - 1 - b) =
          b * b + 6 * b + 5 - 2 * δ₀ := by
        unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; grind
      have hsq := int_sq_nonneg b; omega
    · have hid : lowerZ 4 13 δ₀ 2 b 0 - (2 + b) * (6 - 2 - b) =
          b * b + 10 * b + 4 - 2 * δ₀ := by
        unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; grind
      have hsq := int_sq_nonneg b; omega
  · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · have hid : lowerZ 4 13 δ₀ 0 b j - (0 + b) * (6 - 0 - b) =
          (b - 1) * (b - 1) + 4 * (j - 1) + 5 - 2 * δ₀ := by
        unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; grind
      have hsq := int_sq_nonneg (b - 1); omega
    · have hid : lowerZ 4 13 δ₀ 1 b j - (1 + b) * (6 - 1 - b) =
          b * b + 2 * b + 6 * (j - 1) + 11 - 2 * δ₀ := by
        unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; grind
      have hsq := int_sq_nonneg b; omega
    · have hid : lowerZ 4 13 δ₀ 2 b j - (2 + b) * (6 - 2 - b) =
          b * b + 6 * b + 8 * (j - 1) + 12 - 2 * δ₀ := by
        unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; grind
      have hsq := int_sq_nonneg b; omega

end
end K4D13
