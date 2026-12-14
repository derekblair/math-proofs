import MathProofs.Erdos366.Cover
import MathProofs.Erdos366.Squares
import MathProofs.Erdos366.HighPowers

/-! ## Inclusive bound and the exact residual question at 10^27 -/

namespace Erdos366

theorem endpoint23 : ¬ Full 3 (10 ^ 23 + 1) :=
  fun h => (by decide : ¬ 11 ^ 3 ∣ 10 ^ 23 + 1) (h 11 (by decide) (by decide))

theorem exclusion23 : Exclusion (10 ^ 23) :=
  Boxes.global endpoint23 Boxes.cover

/-- No 3-full perfect power in the target interval has a squarefull predecessor. -/
theorem perfectPowers27 {m : ℕ} (h₁ : 1 < m) (h₂ : m ≤ 10 ^ 27)
    (hf : Full 3 m) (hp : ∃ x k : ℕ, 2 ≤ k ∧ m = x ^ k) : ¬ Full 2 (m - 1) := by
  obtain ⟨x, k, hk, rfl⟩ := hp
  have hx : 2 ≤ x := by
    by_contra! h
    have : x ^ k ≤ 1 ^ k := Nat.pow_le_pow_left (by omega) _
    rw [one_pow] at this
    omega
  by_cases hk' : 5 ≤ k
  · exact highPowers27 hx hk' h₂
  interval_cases k
  · exact squares27 hx h₂ hf
  · exact cubes27 hx ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h₂)
  · rw [show x ^ 4 = (x ^ 2) ^ 2 from pow_mul x 2 2] at h₂ hf ⊢
    exact squares27 (hx.trans (Nat.le_self_pow (by decide) _)) h₂ hf

/-- The unresolved range omits both the checked endpoint and all perfect powers. -/
def Remaining : Prop :=
  ∀ n : ℕ, 10 ^ 23 < n → n < 10 ^ 27 → (¬ ∃ x k : ℕ, 2 ≤ k ∧ n + 1 = x ^ k) →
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
  intro hp
  exact perfectPowers27 (m := n + 1) (by omega) hlt hg hp
    (by rwa [Nat.add_sub_cancel])

end Erdos366
