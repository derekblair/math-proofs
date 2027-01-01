import MathProofs.DyadicRank.MomentWidthBasic

/-! Operand widths for the routed representation. Multiplicities
count towards the input length even on a fixed vertex set. -/
namespace DyadicRank.MomentWidth
open Batch (bits bits_le bits_mono)
open Cache.Slots.Deferred.Direct
open Arena Route Sparse

theorem height_digits (n : ℕ) : height n ≤ bits n := clog_digits n

theorem limit_digits (n : ℕ) : bits (limit (Fin n)) ≤ bits n+1 := by
  refine (bits_mono ?_).trans (succ_digits n)
  simp only [limit,Fintype.card_fin]
  omega

theorem limit_log (n : ℕ) : Nat.clog 2 (limit (Fin n)) ≤ bits n := by
  refine Nat.clog_mono_right 2 ?_
  simp only [limit,Fintype.card_fin]
  omega

theorem perRow_digits (n : ℕ) : perRow (Fin n) ≤ 2*bits n := by
  rw [perRow,Fintype.card_fin]
  have := clog_digits n
  have := limit_log n
  omega

def wordCap (h e : ℕ) := 7*h+e+13

theorem arena_digits (n e : ℕ) : word n e ≤ wordCap (bits n) (bits e) := by
  have hn := le_refl (bits n)
  have hd := value_digits (height_digits n)
  have h₁ : bits 1 ≤ 1 := bits_le (by decide)
  have h₂ : bits 2 ≤ 2 := bits_le (by decide)
  have h₄ : bits 4 ≤ 3 := bits_le (by decide)
  have ha := mul_digits (sum_digits hn (le_refl (bits e))) (sum_digits (mul_digits h₄ hd) h₂)
  have hb := mul_digits hn (sum_digits (mul_digits h₂ hd) h₁)
  have hc := mul_digits (sum_digits hd h₁) (sum_digits ha hb)
  have hf := (bits_mono (directory_bound_linear n)).trans (mul_digits h₄ (succ_digits n))
  refine (sum_digits hn (sum_digits hc hf)).trans ?_
  unfold wordCap
  omega

end DyadicRank.MomentWidth
