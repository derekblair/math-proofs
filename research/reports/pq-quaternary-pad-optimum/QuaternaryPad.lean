import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic

set_option linter.unusedSectionVars false

namespace QuaternaryPad

def gadd {A : Type*} [Add A] (c : A → A → A) (u v : A × A) : A × A :=
  (u.1+v.1, u.2+v.2+c u.1 v.1)

theorem cocycle_assoc {A : Type*} [AddCommGroup A] (c : A → A → A)
    (hl : ∀ a b d, c (a+b) d=c a d+c b d)
    (hr : ∀ a b d, c a (b+d)=c a b+c a d)
    (x y z : A×A) :
    gadd c (gadd c x y) z = gadd c x (gadd c y z) := by
  apply Prod.ext
  · change x.1+y.1+z.1 = x.1+(y.1+z.1)
    abel
  · simp only [gadd, hl, hr]
    abel

variable {F : Type*} [Field F] [CharP F 2]
def cocycle (s : F → F) (x y : F) := s (x*y)
def gneg (u : F×F) : F×F := (u.1,u.2+u.1)

private theorem double_zero (x : F) : x+x=0 := by
  rw [← two_mul]
  exact (congrArg (· * x) (CharP.cast_eq_zero F 2)).trans (zero_mul x)

theorem field_cocycle_assoc (s : F → F)
    (hs : ∀ x y, s (x+y) = s x+s y) (x y z : F×F) :
    gadd (cocycle s) (gadd (cocycle s) x y) z =
      gadd (cocycle s) x (gadd (cocycle s) y z) := by
  apply cocycle_assoc
  · intro a b d
    simp only [cocycle, add_mul, hs]
  · intro a b d
    simp only [cocycle, mul_add, hs]

theorem teich_difference (s : F → F)
    (hs : ∀ x y, s (x+y) = s x+s y) (hroot : ∀ x, s (x*x)=x)
    (x d : F) :
    gadd (cocycle s) (x+d,0) (gneg (x,0)) = (d,s (x*d)) := by
  apply Prod.ext
  · change (x+d)+x = d
    calc
      (x+d)+x = (x+x)+d := by abel
      _ = d := by rw [double_zero, zero_add]
  · change 0+(0+x)+s ((x+d)*x)=s (x*d)
    rw [zero_add, zero_add, add_mul, hs, hroot, mul_comm d x, ← add_assoc,
      double_zero, zero_add]

theorem difference_fibre (s : F ≃ F) {d : F} (hd : d≠0) :
    Function.Bijective (fun x => s (x*d)) := by
  constructor
  · intro x y h
    exact mul_right_cancel₀ hd (s.injective h)
  · intro y
    refine ⟨s.symm y / d, ?_⟩
    change s ((s.symm y / d) * d) = y
    rw [div_mul_cancel₀ _ hd, Equiv.apply_symm_apply]

def allowance : Nat := 100*15*8759*2^256

set_option exponentiation.threshold 2000 in
theorem arithmetic :
    allowance < 2^280 ∧
    2^278 < allowance ∧
    2^512-1 ≤ allowance*(2^233-1) ∧
    2*232+48=512 ∧ 232+48=280 ∧
    280/2<512-280 := by
  unfold allowance
  decide

#print axioms cocycle_assoc
#print axioms teich_difference
#print axioms difference_fibre
#print axioms arithmetic
end QuaternaryPad
