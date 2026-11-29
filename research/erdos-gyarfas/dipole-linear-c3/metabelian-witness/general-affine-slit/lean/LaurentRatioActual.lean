import LaurentRatio

namespace OrderTwoSlit.General
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem qdiff_symm (z : F) : qdiff T (T.symm z)=qdiff T z :=
  (invariant_qdiff T (T.symm z)).symm.trans (congrArg (qdiff T) (T.apply_symm_apply z))

theorem doubled_projection_left_c8
    (a b : F)
    (half : Function.Injective (fun x : F ⧸ (differenceHom T).range => x+x))
    (pa : ∀ x, difference T x ≠ a)
    (he : qdiff T b = qdiff T a + qdiff T a) :
    HasCycle (affine T a) (affine T b) 8 := by
  let c := (-1 : ℤ) • T.symm a + (-1 : ℤ) • a + (1 : ℤ) • b
  have hp : qdiff T c = 0 := by
    simp only [c,map_add,map_zsmul,qdiff_symm,he]
    abel
  obtain ⟨u,hu⟩ := (QuotientAddGroup.eq_zero_iff c).mp hp
  change T u-u=c at hu
  have hr : T.symm (T u) + c = T u := by
    rw [T.symm_apply_apply,← hu]; abel
  have hn := qdiff_nonzero_of_proper T a pa
  have h2 : qdiff T a + qdiff T a ≠ 0 :=
    fun h => hn (half (by simpa using h))
  exact ratio_1_tape T (qdiff T) a b (invariant_qdiff T) (T u) hr he hn h2

theorem doubled_projection_right_c8
    (a b : F)
    (half : Function.Injective (fun x : F ⧸ (differenceHom T).range => x+x))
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
    fun h => hn (half (by simpa using h))
  exact ratio_2_tape T (qdiff T) a b (invariant_qdiff T) (-u) hr he hn h2

#print axioms doubled_projection_left_c8
#print axioms doubled_projection_right_c8
end OrderTwoSlit.General
