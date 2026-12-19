import CubicRatioActual
import CubicZeroNormOrigin

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem cubic_quotient_difference_no_two
    (hc : ∀ z, cub T z=z) (half : Function.Injective (fun z : F => z+z)) :
    Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z) := by
  let J := (differenceHom T).range
  let P := qdiff T
  have nadd (x y : F) : norm3 T (x+y) = norm3 T x + norm3 T y := by
    simp only [norm3,map_add]
    abel
  have nJ (z : F) (hz : z ∈ J) : norm3 T z = 0 := by
    obtain ⟨u,hu⟩ := hz
    change T u-u=z at hu
    have h3 : T (T (T u))=u := hc u
    rw [← hu]
    simp only [norm3,map_sub,h3]
    abel
  have sat (d : F) (h : d+d ∈ J) : d ∈ J := by
    have e := nJ (d+d) h
    rw [nadd] at e
    have hn : norm3 T d=0 := half (by simpa using e)
    let w := T d + (d+d)
    have hw : difference T w = -(d+d+d) := by
      change T (T d+(d+d))-(T d+(d+d)) = _
      simp only [map_add]
      have hnorm : T (T d) = -(d+T d) := eq_neg_of_add_eq_zero_right hn
      rw [hnorm]
      abel
    have hthree : d+d+d ∈ J := by
      have hminus : -(d+d+d) ∈ J := ⟨w,hw⟩
      simpa only [neg_neg] using J.neg_mem hminus
    have hdiff := J.sub_mem hthree h
    exact (show d+d+d-(d+d)=d by abel) ▸ hdiff
  intro x y e
  have hrep (z : F ⧸ J) : ∃ w, P w=z := QuotientAddGroup.mk_surjective z
  obtain ⟨a,rfl⟩ := hrep x
  obtain ⟨b,rfl⟩ := hrep y
  change P a + P a = P b + P b at e
  have hP0 : P ((a-b)+(a-b))=0 := by
    simp only [map_add,map_sub]
    rw [show P a-P b+(P a-P b)=(P a+P a)-(P b+P b) by abel,e,sub_self]
  have hm : a-b ∈ J := sat _ ((QuotientAddGroup.eq_zero_iff _).mp hP0)
  exact sub_eq_zero.mp (by simpa only [map_sub] using (QuotientAddGroup.eq_zero_iff (a-b)).mpr hm)

#print axioms cubic_quotient_difference_no_two
end OrderTwoSlit
