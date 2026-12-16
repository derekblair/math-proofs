import MathProofs.PolyspacePoset.MeasuredWork
import MathProofs.PolyspacePoset.Selection

/-! The A price pays for a run of the fixed device on the raw
order matrix, including the selector-independent construction of
every instruction. The implication uses the mathematical selector
and does not charge this device for executing that selector. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

def rateA (budget : ℕ → ℕ) (n : ℕ) := perSlot n*(budget n+2)*(5*(n+1)^6)

theorem rateA_poly {b : ℕ → ℕ} (h : Poly b) : Poly (rateA b) :=
  (slot_poly.mul (h.add (.const 2))).mul
    ((Poly.const 5).mul ((Poly.var.add (.const 1)).pow 6))

theorem price_A_execution :
    ∃ (d : Device) (budget : ℕ → ℕ), Poly (rateA budget) ∧ Poly (linkedSpace d budget) ∧
      ∀ (n : ℕ) [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
        (x : Fin (n*n) → Bool), Reads false (inputBits n x) (shape n) →
        let xs := numbered (shape n)
        ∃ (t : ℕ) (r : Strip), fixedRun d n x t = .live (dimension n) (.run (ready [] r)) ∧
          answers n r ∧ (t : ℚ) ≤ rateA budget n * quoteFor xs .A ∧
          (select xs = .A → (t : ℚ) ≤ rateA budget n * target^n) ∧
          ∀ i ≤ t, linkedBits (fixedRun d n x i) ≤ linkedSpace d budget n := by
  obtain ⟨b,d,g⟩ := generator_exists
  refine ⟨d,b,rateA_poly g.1,linked_poly d g.1,?_⟩
  intro n _ _ x pm xs
  obtain ⟨t,r,e,a,h,l⟩ := measured_device g pm
  have route : (totalWork xs : ℚ) ≤ 5 * PolyspacePoset.overhead xs.length * quoteFor xs .A :=
    route_A (numbered_nodup _)
  have len : xs.length = n := numbered_length _
  rw [len] at route
  have time : (t : ℚ) ≤ rateA b n * quoteFor xs .A := by
    calc
      _ ≤ ((perSlot n*(b n+2) : ℕ) : ℚ) * totalWork xs := by exact_mod_cast h
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left route (Nat.cast_nonneg _)).trans
        unfold rateA PolyspacePoset.overhead
        push_cast
        exact (mul_assoc ..).symm.le
  refine ⟨t,r,e,a,time,fun sel => time.trans ?_,l⟩
  have p := selected_price xs
  rw [sel,len] at p
  exact mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)

end PolyspacePoset.Store.Physical.Builder
