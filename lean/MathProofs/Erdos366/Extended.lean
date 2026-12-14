import MathProofs.Erdos366.Cover

/-! ## Inclusive bound and the exact residual question at 10^27 -/

namespace Erdos366

theorem endpoint23 : ¬ Full 3 (10 ^ 23 + 1) :=
  fun h => (by decide : ¬ 11 ^ 3 ∣ 10 ^ 23 + 1) (h 11 (by decide) (by decide))

theorem exclusion23 : Exclusion (10 ^ 23) :=
  Boxes.global endpoint23 Boxes.cover

/-- A successor outside the new bound still needs to be tested only if
it is strictly below the final endpoint and is not a pure cube. -/
def Remaining : Prop :=
  ∀ n : ℕ, 10 ^ 23 < n → n < 10 ^ 27 → (¬ ∃ x : ℕ, n + 1 = x ^ 3) →
    Full 2 n → ¬ Full 3 (n + 1)

theorem sweep27_iff_remaining : sweep27 = true ↔ Remaining := by
  rw [sweep27_iff]
  constructor
  · exact fun h n hlo hhi _ => h n (by omega) hhi.le
  intro h n hn hl hf hg
  rcases hl.eq_or_lt with rfl | hlt
  · exact endpoint27 hg
  by_cases he : n ≤ 10 ^ 23
  · exact exclusion23 n hn he hf hg
  refine h n (by omega) hlt ?_ hf hg
  rintro ⟨x, hx⟩
  have hx₁ : 2 ≤ x := by
    by_contra! hh
    have : x ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left (by omega) _
    omega
  have hx₂ : x ≤ 10 ^ 9 :=
    (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (by rw [← hx]; exact hlt)
  exact cubes27 hx₁ hx₂ (by rwa [← hx, Nat.add_sub_cancel])

end Erdos366
