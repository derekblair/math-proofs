import CubicRatioTape
import CubicNonzeroActual

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

def qdiff : F →+ F ⧸ (differenceHom T).range :=
  QuotientAddGroup.mk' (differenceHom T).range

theorem invariant_qdiff (x : F) : qdiff T (T x) = qdiff T x := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff (T x-x)).mpr ⟨x,rfl⟩

theorem qdiff_nonzero_of_proper (z : F) (hz : ∀ x, difference T x ≠ z) :
    qdiff T z ≠ 0 := by
  intro e
  obtain ⟨w,hw⟩ := (QuotientAddGroup.eq_zero_iff z).mp e
  exact hz w hw

theorem doubled_projection_left_c8
    (a b : F) (hc : ∀ z, cub T z = z)
    (half : Function.Bijective (fun x : F => x+x))
    (pa : ∀ x, difference T x ≠ a)
    (he : qdiff T b = qdiff T a + qdiff T a) :
    HasCycle (affine T a) (affine T b) 8 := by
  let c := (-1 : ℤ) • a + (-1 : ℤ) • T (T a) + (1 : ℤ) • b
  have hp : qdiff T c = 0 := by
    simp only [c,map_add,map_zsmul,invariant_qdiff,he]
    abel
  obtain ⟨u,hu⟩ := (QuotientAddGroup.eq_zero_iff c).mp hp
  change T u-u=c at hu
  have hc3 : T (T (T u)) = u := hc u
  have hr : T (T (T u)) + c = T u := by
    rw [hc3,← hu]; abel
  have hn := qdiff_nonzero_of_proper T a pa
  have h2 : qdiff T a + qdiff T a ≠ 0 :=
    fun h => hn (quotient_difference_no_two T half (by simpa using h))
  exact ratio_1_tape T (qdiff T) a b hc (invariant_qdiff T) (T u) hr he hn h2

theorem doubled_projection_right_c8
    (a b : F) (hc : ∀ z, cub T z = z)
    (half : Function.Bijective (fun x : F => x+x))
    (pb : ∀ x, difference T x ≠ b)
    (he : qdiff T a = qdiff T b + qdiff T b) :
    HasCycle (affine T a) (affine T b) 8 := by
  let c := (-1 : ℤ) • T a + (1 : ℤ) • b + (1 : ℤ) • T b
  have hp : qdiff T c = 0 := by
    simp only [c,map_add,map_zsmul,invariant_qdiff,he]
    abel
  obtain ⟨u,hu⟩ := (QuotientAddGroup.eq_zero_iff c).mp hp
  change T u-u=c at hu
  have hr : T (-u) + c = -u := by
    rw [map_neg,← hu]; abel
  have hn := qdiff_nonzero_of_proper T b pb
  have h2 : qdiff T b + qdiff T b ≠ 0 :=
    fun h => hn (quotient_difference_no_two T half (by simpa using h))
  exact ratio_2_tape T (qdiff T) a b hc (invariant_qdiff T) (-u) hr he hn h2

#print axioms doubled_projection_left_c8
#print axioms doubled_projection_right_c8
end OrderTwoSlit
