import MathProofs.DyadicRank.StoredBitHeap
import MathProofs.DyadicRank.StoredBitTotal
import MathProofs.DyadicRank.StoredBitKeys

/-! Pick all three widths before issuing any arithmetic instruction.
Address the heap down to individual bits, including its end cursor. -/
namespace DyadicRank.StoredBit.Shape
open Batch (bits bits_mul bits_mono lt_two_pow bits_le)

def unitSize (s : Shape) := heapFactor s.p * s.logSize
def precision (s : Shape) := 16 * s.unitSize
def machine (s : Shape) : Machine := ⟨s.precision, s.precision ^ 2, s.digits⟩

theorem unit_le (s : Shape) : 2 ≤ s.unitSize ∧ s.logSize ≤ s.unitSize ∧
    s.count + 2 ≤ s.unitSize ∧ s.digits + 3 ≤ s.unitSize := by
  have h := s.count_le
  have hl := s.log_min
  have hd := s.digits_le
  unfold unitSize heapFactor
  simp only [Nat.add_mul, Nat.mul_assoc] at h ⊢
  omega

theorem precision_pos (s : Shape) : 1 ≤ s.precision := by
  have := s.unit_le.1
  unfold precision
  omega

theorem bit_cursor (s : Shape) : s.cells * s.machine.word < 2 ^ s.machine.address := by
  have h₁ : bits s.cells ≤ s.unitSize := s.cells_digits
  have h₂ := (bits_mul 16 s.unitSize).trans
    (Nat.add_le_add (show bits 16 ≤ 5 from bits_le (by decide)) (digit_value s.unitSize))
  have h₃ := digit_power (16 * s.unitSize) 2
  have hu := s.unit_le.1
  change s.cells * (16 * s.unitSize) ^ 2 < 2 ^ (16 * s.unitSize)
  exact (lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide)
    ((bits_mul _ _).trans (by omega)))

theorem cursor_cover (s : Shape) {r t : ℕ} (hr : r ≤ s.n + 1) (ht : t ≤ r ^ s.p) :
    (words s.n s.e + s.ledger (s.e * r + (s.n + 1) * t)) * s.machine.word <
      2 ^ s.machine.address :=
  (Nat.mul_le_mul_right _ (s.cells_cover hr ht)).trans_lt s.bit_cursor

theorem key_fit (s : Shape) : s.n * s.n < 2 ^ s.machine.address := by
  have hn := s.data_le.1
  have hu := s.unit_le.2.1
  change s.n * s.n < 2 ^ (16 * s.unitSize)
  exact (lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide)
    ((bits_mul _ _).trans (by omega)))

theorem crt_width (s : Shape) : s.digits * s.count + 1 ≤ s.machine.word := by
  obtain ⟨hu, -, ht, hb⟩ := s.unit_le
  change _ ≤ s.precision ^ 2
  rw [sq]
  have h' := Nat.mul_le_mul (show s.digits + 1 ≤ s.precision by unfold precision; omega)
    (show s.count + 1 ≤ s.precision by unfold precision; omega)
  rw [Nat.succ_mul, Nat.mul_succ] at h'
  omega

theorem crt_fit (s : Shape) : 2 * s.radius < s.screened.prod ∧
    s.screened.prod < 2 ^ s.machine.word :=
  ⟨s.screen_range.2.1, s.screen_range.2.2.trans_le (Nat.pow_le_pow_right (by decide) s.crt_width)⟩

def tariff (s : Shape) :=
  add s.machine s.machine.word + mul s.machine s.machine.word +
    div s.machine s.machine.word + inverse s.machine

theorem tariff_le (s : Shape) :
    s.tariff ≤ (600 * (16 * heapFactor s.p) ^ 7) * s.logSize ^ 7 := by
  have h : s.machine.residue ≤ s.precision := by
    have := s.unit_le.2.2.2
    change s.digits ≤ 16 * s.unitSize
    omega
  refine (step_le (m := s.machine) (le_refl _) (le_refl _) s.precision_pos h).trans_eq ?_
  unfold precision unitSize
  rw [← Nat.mul_assoc 16, Nat.mul_pow, Nat.mul_assoc]

end DyadicRank.StoredBit.Shape
