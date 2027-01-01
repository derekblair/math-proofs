import MathProofs.DyadicRank.StoredBitScreen
import MathProofs.DyadicRank.StoredBitPrefix

/-! A rank-independent ceiling for the numerical ledger in Section 594.
The larger rank and integer exponent are used for addressing only. -/
namespace DyadicRank.StoredBit.Shape
open Batch (bits bits_mono bits_mul bits_le)

def height (s : Shape) := Nat.clog 2 s.n + 2

def ledger (s : Shape) (Q : ℕ) :=
  2308 + 2 * ((s.p + 2) * s.n) +
    s.p.factorial * (Q * (10 ^ 7 * (s.p + 1) * s.height ^ (s.p + 2)))

def cells (s : Shape) :=
  words s.n s.e + s.ledger (s.e * (s.n + 1) + (s.n + 1) * (s.n + 1) ^ s.p)

theorem cells_cover (s : Shape) {r t : ℕ} (hr : r ≤ s.n + 1) (ht : t ≤ r ^ s.p) :
    words s.n s.e + s.ledger (s.e * r + (s.n + 1) * t) ≤ s.cells := by
  have h := Nat.add_le_add (Nat.mul_le_mul_left s.e hr)
    (Nat.mul_le_mul_left (s.n + 1) (ht.trans (Nat.pow_le_pow_left hr _)))
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)) _) _

theorem data_le (s : Shape) : bits s.n ≤ s.logSize ∧ bits (s.n + 1) ≤ s.logSize ∧
    bits s.e ≤ s.logSize ∧ s.height ≤ s.logSize := by
  have h := bits_mono (show s.n + 1 ≤ s.n + s.e + 1 by omega)
  have he := bits_mono (show s.e ≤ s.n + s.e + 1 by omega)
  have hn := bits_mono (show s.n ≤ s.n + 1 by omega)
  have hc : Nat.clog 2 s.n ≤ bits s.n := Nat.clog_mono_right _ (Nat.le_succ _)
  unfold height logSize
  omega

theorem prefix_digits (s : Shape) : bits (words s.n s.e) ≤ 6 * s.logSize := by
  obtain ⟨hn, -, he, -⟩ := data_le s
  have hl := log_min s
  have hm := bits_mul 3 s.n
  have hk := bits_mul 2 s.e
  have h₁ := digit_value 2
  have h₂ : bits 3 ≤ 2 := bits_le (by decide)
  have h₃ := digit_sum (3 * s.n) (2 * s.e)
  exact (digit_sum (3 * s.n + 2 * s.e) 2).trans (by omega)

/-- Coefficient of the input length in the heap address bound. -/
def heapFactor (p : ℕ) := 64 + 4 * p + bits p.factorial

theorem cells_digits (s : Shape) : bits s.cells ≤ heapFactor s.p * s.logSize := by
  obtain ⟨hn, hn', he, hh⟩ := s.data_le
  have hl := log_min s
  have hq : bits (s.e * (s.n + 1) + (s.n + 1) * (s.n + 1) ^ s.p) ≤
      3 * s.logSize + 1 + s.p * s.logSize := by
    have h₁ := (bits_mul _ _).trans (Nat.add_le_add he hn')
    have h₂ := (digit_power (s.n + 1) s.p).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn') _)
    have h₃ := (bits_mul _ _).trans (Nat.add_le_add hn' h₂)
    exact (digit_sum _ _).trans ((Nat.add_le_add h₁ h₃).trans (by omega))
  have h₀ : bits (2308 + 2 * ((s.p + 2) * s.n)) ≤ 16 + s.p + s.logSize := by
    have h₁ : bits 2308 ≤ 12 := bits_le (by decide)
    have h₂ := (bits_mul _ _).trans (Nat.add_le_add (digit_value (s.p + 2)) hn)
    have h₃ := (bits_mul _ _).trans (Nat.add_le_add (digit_value 2) h₂)
    exact (digit_sum _ _).trans ((Nat.add_le_add h₁ h₃).trans (by omega))
  have hR : bits (10 ^ 7 * (s.p + 1) * s.height ^ (s.p + 2)) ≤
      26 + s.p + (s.p + 2) * s.logSize := by
    have h₁ : bits (10 ^ 7) ≤ 24 := bits_le (by decide)
    have h₂ := (bits_mul _ _).trans (Nat.add_le_add h₁ (digit_value (s.p + 1)))
    have h₃ := (digit_power _ (s.p + 2)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((digit_value _).trans hh)) _)
    exact (bits_mul _ _).trans ((Nat.add_le_add h₂ h₃).trans (by omega))
  have h₁ := (bits_mul _ _).trans (Nat.add_le_add hq hR)
  have h₂ := (bits_mul _ _).trans (Nat.add_le_add (le_refl (bits s.p.factorial)) h₁)
  have h₃ := (digit_sum _ _).trans (Nat.add_le_add h₀ h₂)
  refine (digit_sum _ _).trans ((Nat.add_le_add s.prefix_digits h₃).trans ?_)
  have hp := Nat.le_mul_of_pos_right s.p (show 0 < s.logSize by omega)
  have hf := Nat.le_mul_of_pos_right (bits s.p.factorial) (show 0 < s.logSize by omega)
  unfold heapFactor
  simp only [Nat.add_mul, Nat.mul_assoc]
  omega

end DyadicRank.StoredBit.Shape
