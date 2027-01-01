import MathProofs.DyadicRank.StoredBitPrecision

/-! Bound the column count actually returned by the marking and
division loops. The list and the charge come from the same call. -/
namespace DyadicRank.StoredBit.Shape
open Batch (bits bits_mul)
open PrimeTable (width magnitude searchColumns screeningColumns)

theorem mark_width (s : Shape) : width s.limit ≤ s.unitSize := by
  have hd := s.unit_le.2.2.2
  have h₁ := (bits_mul 2 (s.limit + 1)).trans
    (Nat.add_le_add (digit_value 2) ((digit_sum s.limit 1).trans
      (Nat.add_le_add (le_refl s.digits) (digit_value 1))))
  exact h₁.trans (by omega)

theorem mark_columns (s : Shape) :
    (PrimeTable.find 2 s.count).2 ≤ 68 * s.unitSize ^ 4 := by
  have hm := s.mark_width
  obtain ⟨hu, -, ht, hb⟩ := s.unit_le
  have hN := s.limit_le.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left ht 2))
  have hL : Nat.clog 2 s.limit ≤ s.digits := Nat.clog_mono_right _ (Nat.le_succ _)
  have h₂ : 1 ≤ s.unitSize ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h₁ : searchColumns s.limit ≤ 32 * s.unitSize ^ 4 := by
    unfold searchColumns
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm)
      (Nat.mul_le_mul (show Nat.clog 2 s.limit + 2 ≤ 2 * s.unitSize by omega) hN)).trans_eq ?_
    ring
  have h₃ : screeningColumns 2 s.limit ≤ 36 * s.unitSize ^ 4 := by
    unfold screeningColumns
    rw [show magnitude 2 = 2 by decide]
    calc
      _ ≤ 9 * s.unitSize ^ 2 * (2 * (2 * s.unitSize)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 2 (by omega))
      _ = 36 * s.unitSize ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  exact (PrimeTable.find_spec 2 s.count).2.trans ((Nat.add_le_add h₁ h₃).trans_eq (by ring))

end DyadicRank.StoredBit.Shape
