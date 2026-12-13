import MathProofs.CubeParity.Families

/-!
# Exact weighted and prescribed-star hypercube families

* `weighted_family` gives integer identities with denominators cleared.
  `headline` states the same result with the mean and edge counts over ℚ.
* `star_even` relates the optimum in every even total dimension to the
  frustration index of the leaf cube. `star_square_plus_one` and
  `star_power_four` give explicit infinite families.
* `dimension_51`, `dimension_63`, `dimension_67` and `dimension_79`
  give the edge counts directly.

The two-colour maximum requires both colours to be square-free. The
star maximum prescribes every square parity and forbids squares
whose four edges are all positive.
-/

namespace CubeParity

/-- Positive and negative edge counts, maximum mean signed degree, and
maximum number of positive edges in the star with one more direction. -/
def Values (n : ℕ) (F B μ : ℚ) : Prop :=
  IsLeast {k : ℚ | ∃ A : Signing (Fin n), Fully A ∧ (negative A : ℚ) = k} F ∧
  IsGreatest {k : ℚ | ∃ A : Signing (Fin n), Both A ∧ (positive A : ℚ) = k} B ∧
  IsGreatest {k : ℚ | ∃ A : Signing (Fin n), Fully A ∧ (score A : ℚ) / 2 ^ n = k} μ ∧
  IsGreatest {k : ℚ | ∃ S : StarSigning (Fin n), (S.count : ℚ) = k} (2 * B)

theorem Exact.values {n : ℕ} {r : ℤ} {μ : ℚ} (h : Exact n r) (hr : 0 < r) (hn : 2 ≤ n)
    (he : 2 * (r : ℚ) * μ = n + (r : ℚ) ^ 2 - 1) :
    Values n ((n - μ) * 2 ^ (n - 2)) ((n + μ) * 2 ^ (n - 2)) μ := by
  obtain ⟨F, B, M, hF, hB, hM, hS, eF, eB, eM⟩ := h
  have hp : (2 : ℚ) ^ n = 4 * 2 ^ (n - 2) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hn]
  have ef : (F : ℚ) = (n - μ) * 2 ^ (n - 2) := by
    have h' := congrArg (Int.cast : ℤ → ℚ) eF
    push_cast at h'
    rw [← he, hp] at h'
    apply mul_left_cancel₀ (show 8 * (r : ℚ) ≠ 0 by positivity)
    linear_combination h'
  have eb : (B : ℚ) = (n + μ) * 2 ^ (n - 2) := by
    have h' := congrArg (Int.cast : ℤ → ℚ) eB
    push_cast at h'
    rw [← he, hp] at h'
    apply mul_left_cancel₀ (show 8 * (r : ℚ) ≠ 0 by positivity)
    linear_combination h'
  have em : (M : ℚ) / 2 ^ n = μ := by
    have h' := congrArg (Int.cast : ℤ → ℚ) eM
    push_cast at h'
    rw [← he, mul_assoc (2 * (r : ℚ))] at h'
    exact (div_eq_iff (by positivity)).mpr (mul_left_cancel₀ (show 2 * (r : ℚ) ≠ 0 by positivity) h')
  rw [← ef, ← eb]
  unfold Values
  rw [← em, ← Int.cast_ofNat (n := 2), ← Int.cast_mul]
  obtain ⟨A,hA,rfl⟩ := hF.1
  obtain ⟨C,hC,rfl⟩ := hB.1
  obtain ⟨D,hD,rfl⟩ := hM.1
  obtain ⟨S,hS'⟩ := hS.1
  refine ⟨⟨⟨A,hA,rfl⟩, ?_⟩, ⟨⟨C,hC,rfl⟩, ?_⟩, ⟨⟨D,hD,rfl⟩, ?_⟩,
    ⟨⟨S, congrArg _ hS'⟩, ?_⟩⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact_mod_cast hF.2 ⟨T,hT,rfl⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact_mod_cast hB.2 ⟨T,hT,rfl⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hM.2 ⟨T,hT,rfl⟩) (by positivity)
  · rintro _ ⟨T,rfl⟩
    exact_mod_cast hS.2 ⟨T,rfl⟩

/-- Both signs, including the exceptional deletion and the Hamming endpoint.
There is no external existence, lifting or optimality hypothesis. -/
theorem headline {k d a n : ℕ} {ε : ℤ}
    (hk : 3 ≤ k) (hd : 0 < d) (ha : 1 ≤ a)
    (hb : a ≤ 3 * 2 ^ (k - 3) ∨ a = 2 ^ k - 1) (he : ε = 1 ∨ ε = -1)
    (hn : (n : ℤ) = ((d : ℤ) * 2 ^ k) ^ 2 + 1 + ε * (2 * d * a)) :
    let r := (d : ℚ) * 2 ^ k
    let μ := r + ε * d * a / r
    Values n ((n - μ) * 2 ^ (n - 2)) ((n + μ) * 2 ^ (n - 2)) μ := by
  have h := weighted_family hk hd ha hb he hn
  have h₂ : 2 ≤ n := by
    have hb' : a ≤ 2 ^ k := by
      have hp : 2 ^ k = 2 ^ (k - 3) * (8 : ℕ) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.sub_add_cancel hk]
      omega
    have hp : 8 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    have ha' : (d : ℤ) * a ≤ d * (2 : ℤ) ^ k := by exact_mod_cast Nat.mul_le_mul_left d hb'
    have hr : 8 ≤ (d : ℤ) * 2 ^ k := by exact_mod_cast (show 8 ≤ d * 2 ^ k by nlinarith)
    rcases he with rfl | rfl <;> nlinarith
  apply h.values (by positivity) h₂
  have hn' := congrArg (Int.cast : ℤ → ℚ) hn
  push_cast at hn' ⊢
  rw [hn']
  field_simp
  ring

theorem dimension_51 : Values 51 (351 * 2 ^ 46) (465 * 2 ^ 46) (57 / 8) := by
  have h := headline (n := 51) (k := 3) (d := 1) (a := 7) (ε := -1)
    (by decide) (by decide) (by decide) (.inr rfl) (.inr rfl) (by norm_num)
  norm_num at h ⊢
  exact h

theorem dimension_63 : Values 63 (441 * 2 ^ 58) (567 * 2 ^ 58) (63 / 8) := by
  have h := headline (n := 63) (k := 3) (d := 1) (a := 1) (ε := -1)
    (by decide) (by decide) (by decide) (.inl (by decide)) (.inr rfl) (by norm_num)
  norm_num at h ⊢
  exact h

theorem dimension_67 : Values 67 (471 * 2 ^ 62) (601 * 2 ^ 62) (65 / 8) := by
  have h := headline (n := 67) (k := 3) (d := 1) (a := 1) (ε := 1)
    (by decide) (by decide) (by decide) (.inl (by decide)) (.inl rfl) (by norm_num)
  norm_num at h ⊢
  exact h

theorem dimension_79 : Values 79 (561 * 2 ^ 74) (703 * 2 ^ 74) (71 / 8) := by
  have h := headline (n := 79) (k := 3) (d := 1) (a := 7) (ε := 1)
    (by decide) (by decide) (by decide) (.inr rfl) (.inl rfl) (by norm_num)
  norm_num at h ⊢
  exact h

end CubeParity
