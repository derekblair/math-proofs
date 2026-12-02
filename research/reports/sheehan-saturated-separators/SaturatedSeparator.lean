import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace SaturatedSeparator

private theorem smallFactor {a b c : Nat}
    (hb : 2≤b) (hc : 2≤c) (h : a*b*c<16) : a<4 := by
  have hl : 4*a≤a*b*c := calc
    4*a = a*(2*2) := by ring
    _ ≤ a*(b*c) := Nat.mul_le_mul_left a (Nat.mul_le_mul hb hc)
    _ = a*b*c := by ring
  omega

theorem only_low_mixed {a b c : Nat}
    (ha:2≤a) (hb:2≤b) (hc:2≤c)
    (pa:a%2=0) (pb:b%2=0) (pc:c%2=0)
    (h:a*b*c<16) : a=2 ∧ b=2 ∧ c=2 := by
  have aa := smallFactor hb hc h
  have h' : b*a*c<16 := by simpa only [Nat.mul_comm b a] using h
  have bb := smallFactor ha hc h'
  have h'' : c*a*b<16 := by
    have e : c*a*b = a*b*c := by ring
    simpa only [e] using h
  have cc := smallFactor ha hb h''
  omega

theorem other_patterns {a b c : Nat} (ha:2≤a) (hb:2≤b) (hc:2≤c) :
    16≤2*(a*b*c) ∧ 32≤4*(a*b*c) := by
  have h : 8≤a*b*c := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  omega

theorem all_small_bound {a b c : Nat} (ha:4≤a) (hb:4≤b) (hc:4≤c) :
    64≤a*b*c := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

#print axioms only_low_mixed
#print axioms other_patterns
#print axioms all_small_bound
end SaturatedSeparator
