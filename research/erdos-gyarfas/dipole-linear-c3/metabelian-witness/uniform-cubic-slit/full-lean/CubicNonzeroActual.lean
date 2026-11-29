import CubicNonzeroTape
import CubicZeroNormActual
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace OrderTwoSlit

variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem quotient_difference_no_two
    (half : Function.Bijective (fun z : F => z+z)) :
    Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z) := by
  let J := (differenceHom T).range
  let P := QuotientAddGroup.mk' J
  intro x y hxy
  have hrep (z : F ⧸ J) : ∃ w, P w = z := QuotientAddGroup.mk_surjective z
  obtain ⟨a, rfl⟩ := hrep x
  obtain ⟨b, rfl⟩ := hrep y
  change P a + P a = P b + P b at hxy
  have hz : P ((a-b)+(a-b)) = 0 := by
    simp only [map_add,map_sub]
    rw [show P a - P b + (P a - P b) = (P a+P a)-(P b+P b) by abel, hxy, sub_self]
  obtain ⟨r,hr⟩ := (QuotientAddGroup.eq_zero_iff ((a-b)+(a-b))).mp hz
  change difference T r = (a-b)+(a-b) at hr
  obtain ⟨s,hs⟩ := half.2 r
  change s+s = r at hs
  have hrs : difference T s + difference T s = (a-b)+(a-b) := by
    change (differenceHom T) s + (differenceHom T) s = _
    rw [← map_add,hs]
    exact hr
  have hm : P (a-b) = 0 := (QuotientAddGroup.eq_zero_iff (a-b)).mpr ⟨s,half.1 hrs⟩
  exact sub_eq_zero.mp (by simpa only [map_sub] using hm)

theorem nonzero_norm_b_dyadic_eight_image
    (a b : F)
    (hc : ∀ z, cub T z = z)
    (nb : b + T b + T (T b) ≠ 0)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Bijective (fun z : F => z+z))
    (start : Fin 8 → F) (hstart : Function.Injective (fun i => difference T (start i))) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases hn : HasCycle (affine T a) (affine T b) 4
  · exact Or.inl hn
  · right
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
    have hfix (z : F) (hz : ∀ x, difference T x ≠ z) (x : F) : (affine T z).run x ≠ x := by
      intro he
      change T x + z = x at he
      apply hz (-x)
      simp only [difference,map_neg]
      calc
        _ = x-T x := by abel
        _ = (T x+z)-T x := congrArg (fun w => w-T x) he.symm
        _ = z := by abel
    obtain ⟨i,hi⟩ := avoid_active_targets T (P a) (P b) (fun j : Fin 3 => [((1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b)),((1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)))][j]) (fun j : Fin 3 => [((1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b)),((1 : ℤ) • (T a) + (1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b))][j]) ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)))
      (hnpj a pa) (quotient_difference_no_two T half) hc start hstart
    exact nonzero_norm_c32_generic T P a b (start i) hc hP hne half.1 nb
      (hnpj a pa) (hnpj b pb) (quotient_difference_no_two T half)
      (hfix a pa) (hfix b pb) hn hi

#print axioms quotient_difference_no_two
#print axioms nonzero_norm_b_dyadic_eight_image
end OrderTwoSlit
