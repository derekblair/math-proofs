import Mathlib

namespace IntervalStarConstruction
open scoped BigOperators

/-- Integer tag conservation at a serial injector forces a unique carry
and a unique real-edge selection; the candidate set is not assumed capped. -/
theorem serial_tag_forces_one (H s h q cap : ℕ)
    (big : 2 < H) (small : 2*cap < H) (qcap : q ≤ cap)
    (balance : H+2*(s+1) = h*(H+2*s)+2*q) : h=1 ∧ q=1 := by
  have h0 : h ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at balance
    omega
  have h2 : ¬ 2 ≤ h := by
    intro htwo
    have hb := Nat.mul_le_mul_right (H + 2*s) htwo
    omega
  have he : h=1 := by omega
  rw [he, one_mul] at balance
  exact ⟨he, by omega⟩

/-- Zero-based padding for one true anchor and each subsequent anchor. -/
def pad (p T : ℤ) (beta : ℕ → ℤ) : ℕ → ℤ
  | 0 => p-T-1-beta 0
  | j+1 => p-1-(beta (j+1)-beta j)

/-- These shifts give the desired difference of every normalized
denominator, with no matrix inversion or approximate arithmetic. -/
theorem prefix_pad (p T : ℤ) (beta : ℕ → ℤ) (t : ℕ) :
    (t+1 : ℕ) + beta t + (∑ j ∈ Finset.range (t+1), pad p T beta j) =
      ((t+1 : ℕ) : ℤ)*p-T := by
  induction t with
  | zero => simp [pad]
  | succ t ih =>
    rw [Finset.sum_range_succ, pad]
    push_cast at ih ⊢
    linarith

theorem pad_nonneg (p T S : ℤ) (beta : ℕ → ℤ)
    (large : T+1+S ≤ p) (posT : 0 ≤ T)
    (hb : ∀ t, 0 ≤ beta t ∧ beta t ≤ S) (t : ℕ) :
    0 ≤ pad p T beta t := by
  cases t with
  | zero =>
    simp only [pad]
    have h := hb 0
    omega
  | succ t =>
    simp only [pad]
    have h := hb t
    have j := hb (t+1)
    omega

#print axioms serial_tag_forces_one
#print axioms prefix_pad
#print axioms pad_nonneg
end IntervalStarConstruction
