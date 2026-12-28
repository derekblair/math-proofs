import MathProofs.DyadicRank.MomentWidthArena

/-! The number of rounds depends on the pattern arity itself.
The width of a screened residue uses only its binary length. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits bits_le)
open Cache.Slots.Deferred.Direct
open Route Sparse

abbrev loss (n : ℕ) := height n * perRow (Fin n)

def trials (h w m : ℕ) := 2+(h+w)*(2+m)
def indexCap (h w j : ℕ) := 4+5*h+w+j
def residue (h w j : ℕ) := 2*indexCap h w j+6

theorem rounds_bound (n M m : ℕ) : WordSieve.rounds n M m ≤ trials (bits n) (bits M) m :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add (clog_digits n)
    (clog_digits M))) 2

theorem rounds_digits (n M m : ℕ) :
    bits (WordSieve.rounds n M m) ≤ 4+bits n+bits M+bits m := by
  have h₂ : bits 2 ≤ 2 := bits_le (by decide)
  have ha := sum_digits (value_digits (clog_digits n)) (value_digits (clog_digits M))
  have hb := sum_digits h₂ (le_refl (bits m))
  exact (sum_digits h₂ (mul_digits ha hb)).trans (by omega)

theorem loss_digits (n : ℕ) : bits (loss n) ≤ 3*bits n :=
  (mul_digits (value_digits (height_digits n)) (value_digits (perRow_digits n))).trans
    (by omega)

theorem index_digits (n M m : ℕ) :
    bits (WordSieve.rounds n M m + loss n*n) ≤ indexCap (bits n) (bits M) (bits m) := by
  refine (sum_digits (rounds_digits n M m) (mul_digits (loss_digits n)
    (le_refl (bits n)))).trans ?_
  unfold indexCap
  omega

theorem table_digits (n M m : ℕ) :
    bits (tableCap n (loss n) (WordSieve.rounds n M m)) ≤ residue (bits n) (bits M) (bits m) :=
  (search_digits _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (index_digits n M m)) 6)

theorem residue_digits (n M m : ℕ) :
    WordSieve.bits n M m ≤ residue (bits n) (bits M) (bits m) :=
  (clog_digits _).trans (table_digits n M m)

end DyadicRank.MomentWidth
