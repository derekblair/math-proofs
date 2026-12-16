import Init
namespace MathProofs.Research.ReconnectionParity
theorem singleton_class_parity (a b c d : Nat)
    (h₁ : (a+b)%2=0) (h₂ : (a+c)%2=0) (h₃ : (a+d)%2=0) :
    b%2=a%2 ∧ c%2=a%2 ∧ d%2=a%2 := by omega
theorem scalar_block (u : Bool) :
    ((true ^^ u) ^^ u) = true ∧ (true ^^ true) = false := by
  cases u <;> decide
#print axioms singleton_class_parity
#print axioms scalar_block
end MathProofs.Research.ReconnectionParity
