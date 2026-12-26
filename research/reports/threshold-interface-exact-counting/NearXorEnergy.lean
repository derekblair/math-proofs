import Init
namespace MathProofs.Research.NearXor
theorem component_step (a b c : Int) (h₁ : a = b) (h₂ : b = c) : a = c := h₁.trans h₂
theorem energy_zero (a b : Int) (h : (a-b)*(a-b)=0) : a=b := by
  have u := Int.mul_eq_zero.mp h
  omega
theorem norm_split (a b : Nat) : a+b=0 ↔ a=0 ∧ b=0 := by omega
#print axioms component_step
#print axioms energy_zero
#print axioms norm_split
end MathProofs.Research.NearXor
