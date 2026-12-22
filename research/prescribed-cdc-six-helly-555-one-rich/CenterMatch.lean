import Std

namespace CenterMatch

abbrev Color := BitVec 2

/-- A common-center 5/5/5 arm. Only four loads are independent; all three
arms have exactly two of the noncommon marks and all three common marks. -/
structure Arm where
  i : Color
  j : Color
  u : Color
  v : Color

def Arm.third (a : Arm) (stem : Color) : Color :=
  stem ^^^ a.i ^^^ a.j ^^^ a.u ^^^ a.v

def balanced (a b c : Arm) : Prop :=
  b.i = c.i ∧ a.i = c.j ∧ a.j = b.j ∧
  a.u ^^^ b.u = c.u ∧ a.v ^^^ b.v = c.v ∧
  a.third (1 : Color) ^^^ b.third (2 : Color) = c.third (3 : Color)

/-- Agreement on the multiply represented noncommon marks together with
an XOR test on only two common coordinates is sufficient as well as necessary.
The third common coordinate follows from the three distinct stem colors. -/
theorem xor_slice (a b c : Arm) :
    balanced a b c ↔
    b.i = c.i ∧ a.i = c.j ∧ a.j = b.j ∧
    a.u ^^^ b.u = c.u ∧ a.v ^^^ b.v = c.v := by
  rcases a with ⟨ai,aj,au,av⟩
  rcases b with ⟨bi,bj,bu,bv⟩
  rcases c with ⟨ci,cj,cu,cv⟩
  simp only [balanced, Arm.third]
  constructor
  · rintro ⟨hi,hj,hk,hu,hv,_⟩
    exact ⟨hi,hj,hk,hu,hv⟩
  · rintro ⟨hi,hj,hk,hu,hv⟩
    refine ⟨hi,hj,hk,hu,hv,?_⟩
    rw [←hi, ←hj, ←hk, ←hu, ←hv]
    have zero (x : Color) : x ^^^ x = 0 := BitVec.xor_self
    have constant : ((1 : Color) ^^^ 2) = 3 := by decide
    calc
      _ = ((1 : Color) ^^^ 2) ^^^ (aj ^^^ aj) ^^^ bi ^^^ ai ^^^
          (au ^^^ bu) ^^^ (av ^^^ bv) := by ac_rfl
      _ = _ := by rw [zero, constant]; simp

end CenterMatch

#print axioms CenterMatch.xor_slice
