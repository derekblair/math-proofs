import CubicZeroNormAvoid
import CubicProjectionArithmetic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

def differenceHom : F →+ F where
  toFun := difference T
  map_zero' := by simp [difference]
  map_add' x y := by simp only [difference,map_add]; abel

theorem zero_norm_c32_five_image
    (a b : F)
    (hc : ∀ z, cub T z = z)
    (ha : T (T a) = -(a + T a)) (hb : T (T b) = -(b + T b))
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (hhalf : Function.Injective (fun z : F => z+z))
    (start : Fin 5 → F) (hstart : Function.Injective (fun j => difference T (start j))) :
    HasCycle (affine T a) (affine T b) 32 := by
  let J := (differenceHom T).range
  let P := QuotientAddGroup.mk' J
  have hP (z : F) : P (T z) = P z := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (QuotientAddGroup.eq_zero_iff (T z-z)).mpr ⟨z,rfl⟩
  have hnpj (z : F) (hz : ∀ x, difference T x ≠ z) : P z ≠ 0 := by
    intro e
    obtain ⟨w,hw⟩ := (QuotientAddGroup.eq_zero_iff z).mp e
    exact hz w hw
  have norm3 (z : F) (hz : T (T z) = -(z + T z)) : (3 : ℤ) • P z = 0 := by
    have ee := congrArg P hz
    simp only [hP,map_neg,map_add] at ee
    calc
      _ = P z + (P z + P z) := by abel
      _ = -(P z + P z) + (P z + P z) := congrArg (· + (P z + P z)) ee
      _ = 0 := neg_add_cancel _
  let target : Fin 4 → F := fun j =>
    [((-1 : ℤ) • a + (-1 : ℤ) • T a + (1 : ℤ) • T b),
     ((-3 : ℤ) • a + (-2 : ℤ) • T a + (2 : ℤ) • b + (2 : ℤ) • T b),
     ((-2 : ℤ) • a + (-3 : ℤ) • T a + (1 : ℤ) • b + (3 : ℤ) • T b),
     ((-2 : ℤ) • T a + (-1 : ℤ) • b + (2 : ℤ) • T b)][j]
  obtain ⟨i,hi⟩ := avoid_gaps T (by decide : 4 < 5) start hstart (fun _ => false) target hc
  apply zero_norm_c32_avoiding_four T P a b (start i) hc ha hb hP hne hhalf
  · exact one_nonzero_residue (norm3 a ha) (norm3 b hb) (hnpj a pa) (hnpj b pb)
  · exact hi

#print axioms zero_norm_c32_five_image
end OrderTwoSlit
