import MathProofs.DyadicRank.StoredBitWords
import Mathlib.Tactic.Ring

/-! Assembly of the two bounds of Section 586: word steps per prime and
bit time per step, including inversion by powering. -/
namespace DyadicRank.StoredBit

theorem mul_pow (c₁ c₂ Q ℓ p : ℕ) :
    (c₁ * Q * ℓ ^ (p + 3)) * (c₂ * ℓ ^ 7) = (c₁ * c₂) * Q * ℓ ^ (p + 10) := by
  rw [show (10 : ℕ) = 3 + 7 from rfl, Nat.pow_add]
  ring

/-- Word steps at a per-step bit price. -/
theorem total_le {steps per c₁ c₂ Q ℓ p : ℕ} (hs : steps ≤ c₁ * Q * ℓ ^ (p + 3))
    (hp : per ≤ c₂ * ℓ ^ 7) : steps * per ≤ (c₁ * c₂) * Q * ℓ ^ (p + 10) :=
  (Nat.mul_le_mul hs hp).trans_eq (mul_pow c₁ c₂ Q ℓ p)

/-- A per-step price from one addition, multiplication, division and
inversion on words no wider than the CRT word. -/
theorem step_le {m : Machine} {ℓ : ℕ} (hw : m.word ≤ ℓ ^ 2) (hA : m.address ≤ ℓ)
    (hℓ : 1 ≤ ℓ) (hr : m.residue ≤ ℓ) :
    add m m.word + mul m m.word + div m m.word + inverse m ≤ 600 * ℓ ^ 7 := by
  have h1 := add_le (m := m) (w := m.word) hA hℓ hw
  have h2 := mul_le (m := m) (w := m.word) hA hℓ hw
  have h3 := div_le (m := m) (w := m.word) hA hℓ hw
  have h4 := inverse_le (m := m) hA hℓ hr
  have h5 : 56 * ℓ ^ 4 ≤ 56 * ℓ ^ 7 :=
    Nat.mul_le_mul_left 56 (Nat.pow_le_pow_right (by omega) (by omega))
  have h6 : 124 * ℓ ^ 6 ≤ 124 * ℓ ^ 7 :=
    Nat.mul_le_mul_left 124 (Nat.pow_le_pow_right (by omega) (by omega))
  have h7 : 52 * ℓ ^ 6 ≤ 52 * ℓ ^ 7 :=
    Nat.mul_le_mul_left 52 (Nat.pow_le_pow_right (by omega) (by omega))
  calc add m m.word + mul m m.word + div m m.word + inverse m
      ≤ 56 * ℓ ^ 4 + 124 * ℓ ^ 6 + 52 * ℓ ^ 6 + 276 * ℓ ^ 7 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
    _ ≤ 56 * ℓ ^ 7 + 124 * ℓ ^ 7 + 52 * ℓ ^ 7 + 276 * ℓ ^ 7 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h5 h6) h7) _
    _ = 508 * ℓ ^ 7 := by ring
    _ ≤ 600 * ℓ ^ 7 := by omega

end DyadicRank.StoredBit
