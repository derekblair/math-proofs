import Std

namespace ForcedMinimalStem
-- A jump of less than E/3 cannot skip the entire integer balance interval.
theorem crossing (E H K : Nat) (h₁ : H > 2*E) (h₂ : K ≤ 2*E)
    (hl : H < K+E) : E < K ∧ K ≤ 2*E := by omega

-- If the last forced vertex is still majority-ahead of b, exhausting the
-- b-free ideal is impossible when the next rank mass is less than 1/3.
theorem cannot_exhaust (E S A : Nat)
    (hs : 3*S > 2*E) (ha : 3*A < E) (h : S ≤ A) : False := by omega

-- Exact rational values on the 4-chain plus singleton fixture.
theorem chain_fixture :
    (3 : Nat)*4 > 2*5 ∧
    3*3 ≤ (2 : Nat)*5 ∧
    (5 : Nat) < 3*3 ∧
    3*4^2 ≤ (2 : Nat)*5^2 := by decide

#print axioms crossing
#print axioms cannot_exhaust
#print axioms chain_fixture
end ForcedMinimalStem
