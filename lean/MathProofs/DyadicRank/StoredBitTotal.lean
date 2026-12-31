import MathProofs.DyadicRank.StoredBitWords

/-! Assembly of the two bounds of Section 586: word steps per prime and
bit time per step, including inversion by powering. -/
namespace DyadicRank.StoredBit

theorem mul_pow (c₁ c₂ Q λ p : ℕ) :
    (c₁ * Q * λ ^ (p + 3)) * (c₂ * λ ^ 7) = (c₁ * c₂) * Q * λ ^ (p + 10) := by
  rw [show (10 : ℕ) = 3 + 7 from rfl, Nat.pow_add]
  ring

/-- Word steps at a per-step bit price. -/
theorem total_le {steps per c₁ c₂ Q λ p : ℕ} (hs : steps ≤ c₁ * Q * λ ^ (p + 3))
    (hp : per ≤ c₂ * λ ^ 7) : steps * per ≤ (c₁ * c₂) * Q * λ ^ (p + 10) :=
  (Nat.mul_le_mul hs hp).trans_eq (mul_pow c₁ c₂ Q λ p)

/-- A per-step price from one addition, multiplication, division and
inversion on words no wider than the CRT word. -/
theorem step_le {m : Machine} {λ : ℕ} (hw : m.word ≤ λ ^ 2) (hA : m.address ≤ λ)
    (hλ : 1 ≤ λ) (hr : m.residue ≤ λ) :
    add m m.word + mul m m.word + div m m.word + inverse m ≤ 600 * λ ^ 7 := by
  have h1 := add_le (m := m) (w := m.word) hw hA hλ (le_refl _)
  have h2 := mul_le (m := m) (w := m.word) hw hA hλ (le_refl _)
  have h3 := div_le (m := m) (w := m.word) hw hA hλ (le_refl _)
  have h4 := inverse_le (m := m) hw hA hλ hr
  have h5 : 56 * λ ^ 4 ≤ 56 * λ ^ 7 :=
    Nat.mul_le_mul_left 48 (Nat.pow_le_pow_right (by omega) (by omega))
  have h6 : 124 * λ ^ 6 ≤ 124 * λ ^ 7 :=
    Nat.mul_le_mul_left 112 (Nat.pow_le_pow_right (by omega) (by omega))
  have h7 : 52 * λ ^ 6 ≤ 52 * λ ^ 7 :=
    Nat.mul_le_mul_left 46 (Nat.pow_le_pow_right (by omega) (by omega))
  have h9 : 24 * λ ^ 4 ≤ 24 * λ ^ 7 :=
    Nat.mul_le_mul_left 24 (Nat.pow_le_pow_right (by omega) (by omega))
  omega

end DyadicRank.StoredBit
