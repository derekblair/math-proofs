import MathProofs.Erdos366.Cover
import MathProofs.Erdos366.Squares
import MathProofs.Erdos366.HighPowers

/-! ## Unconditional inclusive directional exclusion at 10^27 -/

namespace Erdos366

theorem endpoint23 : ¬ Full 3 (10 ^ 23 + 1) :=
  fun h => (by decide : ¬ 11 ^ 3 ∣ 10 ^ 23 + 1) (h 11 (by decide) (by decide))

/-- All canonical triples lie in the region cover. The last successor
is handled separately, so the bound on the smaller member is inclusive. -/
theorem exclusion27 : Exclusion (10 ^ 27) :=
  Boxes.global endpoint27 Boxes.cover

/-- Transfer the result back to the original closed Boolean by its
specification. The separate box computation avoids unfolding one huge term. -/
theorem sweep27_verified : sweep27 = true := sweep27_iff.mpr exclusion27

theorem directional27 (n : ℕ) (hn : 0 < n) (hu : n ≤ 10 ^ 27) (h : Full 2 n) :
    ¬ Full 3 (n + 1) :=
  exclusion27 n hn hu h

theorem both_three_27 {n : ℕ} (hn : 0 < n) (hu : n ≤ 10 ^ 27) (h : Full 3 n) :
    ¬ Full 3 (n + 1) :=
  directional27 n hn hu fun p hp hd =>
    (pow_dvd_pow p (by decide : 2 ≤ 3)).trans (h p hp hd)

theorem exclusion23 : Exclusion (10 ^ 23) :=
  monotone_exclusion exclusion27 (by decide)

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

/-- The earlier residual range omits the checked endpoint and all perfect powers. -/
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

/-- In particular the entire residual range from the previous bound is closed. -/
theorem remaining_verified : Remaining := sweep27_iff_remaining.mp sweep27_verified

end Erdos366
