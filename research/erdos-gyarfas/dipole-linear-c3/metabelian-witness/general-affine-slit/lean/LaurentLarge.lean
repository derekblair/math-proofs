import LaurentRatioActual
import LaurentFilter

namespace OrderTwoSlit.General
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem dyadic_five_third_displacements (a b : F) (anti : antiFree T)
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (half : Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z))
    (start : Fin 5 → F) (hinj : Function.Injective (fun i => gapExpr T 3 (start i))) :
    HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases r1 : qdiff T a=qdiff T b+qdiff T b
  · exact Or.inl (doubled_projection_right_c8 T a b half pb r1)
  by_cases r2 : qdiff T b=qdiff T a+qdiff T a
  · exact Or.inl (doubled_projection_left_c8 T a b half pa r2)
  exact Or.inr (c32_five_third_displacements T a b anti pa pb hmove hplus half r1 r2 start hinj)

#print axioms dyadic_five_third_displacements
end OrderTwoSlit.General
