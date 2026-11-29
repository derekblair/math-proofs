import CubicFiveActual
import CubicBudgetTwo

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)
theorem nonzero_norm_b_dyadic_nonopposite
    (a b : F)
    (hc : ∀ z, cub T z = z)
    (nb : b + T b + T (T b) ≠ 0)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Bijective (fun z : F => z+z))
    (ho : qdiff T a ≠ -qdiff T b) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases r1 : qdiff T a = qdiff T b + qdiff T b
  · exact Or.inr (Or.inl (doubled_projection_right_c8 T a b hc half pb r1))
  by_cases r2 : qdiff T b = qdiff T a + qdiff T a
  · exact Or.inr (Or.inl (doubled_projection_left_c8 T a b hc half pa r2))
  by_cases hn : HasCycle (affine T a) (affine T b) 4
  · exact Or.inl hn
  · right; right
    let J := (differenceHom T).range
    let P := qdiff T
    have hP (z : F) : P (T z) = P z := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (QuotientAddGroup.eq_zero_iff (T z-z)).mpr ⟨z,rfl⟩
    have hnpj (z : F) (hz : ∀ x, difference T x ≠ z) : P z ≠ 0 := by
      intro e
      obtain ⟨w,hw⟩ := (QuotientAddGroup.eq_zero_iff z).mp e
      exact hz w hw
    have hfix (z : F) (hz : ∀ x, difference T x ≠ z) (x : F) : (affine T z).run x ≠ x := by
      intro he
      change T x + z = x at he
      apply hz (-x)
      simp only [difference,map_neg]
      calc
        _ = x-T x := by abel
        _ = (T x+z)-T x := congrArg (fun w => w-T x) he.symm
        _ = z := by abel
    obtain ⟨x,hi⟩ := avoid_active_targets_two T (P a) (P b) (fun j : Fin 3 => [((1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b)),((1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)))][j]) (fun j : Fin 3 => [((1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b)),((1 : ℤ) • (T a) + (1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b))][j]) ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)))
      (hnpj a pa) r1 r2 ho hc (b-a) (sub_ne_zero.mpr hne)
    exact nonzero_norm_c32_generic T P a b x hc hP hne half.1 nb
      (hnpj a pa) (hnpj b pb) (quotient_difference_no_two T half)
      (hfix a pa) (hfix b pb) hn hi


#print axioms nonzero_norm_b_dyadic_nonopposite
end OrderTwoSlit

