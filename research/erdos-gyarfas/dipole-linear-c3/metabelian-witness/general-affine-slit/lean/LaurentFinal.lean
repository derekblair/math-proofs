import LaurentTriple
import CubicNoTwoTorsionFinal

namespace OrderTwoSlit.General
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem dyadic_not_cubic (a b : F) (anti : antiFree T)
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (halfF : Function.Injective (fun z : F => z+z))
    (halfQ : Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z))
    (hc : ¬ ∀ z, cub T z=z) :
    HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  push_neg at hc
  obtain ⟨w,hw⟩ := hc
  have hn : gapExpr T 3 w≠0 := sub_ne_zero.mpr hw
  by_cases small : ∀ x, gapExpr T 3 x=0 ∨ gapExpr T 3 x=gapExpr T 3 w ∨
      gapExpr T 3 x= -gapExpr T 3 w
  · exact dyadic_third_triple T a b anti pa pb hmove hplus halfF halfQ w hn small
  · push_neg at small
    obtain ⟨x,hx0,hx1,hx2⟩ := small
    let U := T.trans (T.trans T)
    have eq (z : F) : difference U z=gapExpr T 3 z := rfl
    obtain ⟨start,hinj⟩ := SmallCubicModels.five_from_other U x w halfF
      (by simpa only [eq] using hn) (by simpa only [eq] using hx0)
      (by simpa only [eq] using hx1) (by simpa only [eq] using hx2)
    apply dyadic_five_third_displacements T a b anti pa pb hmove hplus halfQ start
    simpa only [eq] using hinj

theorem affine_slit_dyadic (a b : F) (anti : antiFree T)
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (halfF : Function.Injective (fun z : F => z+z))
    (halfQ : Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z)) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases hc : ∀ z, cub T z=z
  · exact NoTwoTorsion.cubic_dyadic_any_image T a b hc pa pb hmove halfF
  · rcases dyadic_not_cubic T a b anti pa pb hmove hplus halfF halfQ hc with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

#print axioms dyadic_not_cubic
#print axioms affine_slit_dyadic
end OrderTwoSlit.General
