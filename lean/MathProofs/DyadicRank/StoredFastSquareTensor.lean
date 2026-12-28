import MathProofs.DyadicRank.StoredCutHost
import MathProofs.DyadicRank.Rank48

/-! Divide the output coefficients by sixteen in the screened
prime field. After lifting the resulting scalars, the bilinear
identity holds on arbitrary functions of the dual inputs. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open StoredCut (RingAt liftField)
open Rank48 (Ix)
variable {I : Type} {q : ℕ} [Fact q.Prime]

def weight4 (q : ℕ) [Fact q.Prime] (r : ℕ) (c : Ix) : ZMod q :=
  (Rank48.post r c : ZMod q) / 16

theorem weight4_sum (ho : (16 : ZMod q) ≠ 0) (a d c : Ix) :
    (∑ r ∈ range 48, weight4 q r c *
      ((Rank48.left r a : ZMod q) * (Rank48.right r d : ZMod q))) =
      if a.1 = c.1 ∧ a.2 = d.1 ∧ d.2 = c.2 then 1 else 0 := by
  calc
    _ = (∑ r ∈ range 48,
        ((Rank48.left r a * Rank48.right r d * Rank48.post r c : ℤ) : ZMod q)) / 16 := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      unfold weight4
      push_cast
      ring
    _ = _ := by
      rw [← Int.cast_sum,← Rank48.coeff,Rank48.tensor,Rank48.target]
      by_cases he : a.1 = c.1 ∧ a.2 = d.1 ∧ d.2 = c.2
      · simp [he,ho]
      · simp [he]

theorem contract4 (ho : (16 : ZMod q) ≠ 0) (x y : Ix → RingAt I q) (i j : Fin 4) :
    (∑ r ∈ range 48, liftField I q (weight4 q r (i,j)) *
      ((∑ a, liftField I q (Rank48.left r a) * x a) *
        (∑ d, liftField I q (Rank48.right r d) * y d))) =
      ∑ k, x (i,k) * y (k,j) := by
  have h (r : ℕ) :
      liftField I q (weight4 q r (i,j)) *
        ((∑ a, liftField I q (Rank48.left r a) * x a) *
          (∑ d, liftField I q (Rank48.right r d) * y d)) =
      ∑ a, ∑ d, liftField I q (weight4 q r (i,j) *
        ((Rank48.left r a : ZMod q) * (Rank48.right r d : ZMod q))) * (x a * y d) := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    simp only [map_mul]
    ring
  simp_rw [h]
  rw [sum_comm]
  have ht (a : Ix) :
      (∑ r ∈ range 48, ∑ d, liftField I q (weight4 q r (i,j) *
        ((Rank48.left r a : ZMod q) * (Rank48.right r d : ZMod q))) * (x a * y d)) =
      ∑ d, if a.1 = i ∧ a.2 = d.1 ∧ d.2 = j then x a * y d else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_mul,← map_sum,weight4_sum ho]
    by_cases he : a.1 = i ∧ a.2 = d.1 ∧ d.2 = j <;> simp [he]
  simp_rw [ht]
  simp [Fintype.sum_prod_type,ite_and,sum_ite_irrel]

end DyadicRank.StoredFast
