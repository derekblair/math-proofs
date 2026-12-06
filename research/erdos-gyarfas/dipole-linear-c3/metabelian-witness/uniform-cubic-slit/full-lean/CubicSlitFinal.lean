import CubicThreeActual
import CubicZeroAnyImage

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem cubic_dyadic_any_image (a b : F)
    (hc : ∀ z, cub T z = z)
    (pa : ∀ z, difference T z ≠ a) (pb : ∀ z, difference T z ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Bijective (fun z : F => z+z)) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  have hj : difference T (b-a) ≠ 0 := sub_ne_zero.mpr hne
  by_cases hn : norm3 T a = 0 ∧ norm3 T b = 0
  · rcases SmallCubicModels.zero_norm_any_image T a b half.1 hc pa pb hn.1 hn.2 hj with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have hnorm : norm3 T a ≠ 0 ∨ norm3 T b ≠ 0 := by
    by_cases ha : norm3 T a = 0
    · exact Or.inr (fun hb => hn ⟨ha,hb⟩)
    · exact Or.inl ha
  by_cases small : ∀ z, difference T z=0 ∨ difference T z=difference T (b-a) ∨
      difference T z= -difference T (b-a)
  · exact small_cubic_nonzero_norm T a b (difference T (b-a)) hc hj ⟨b-a,rfl⟩
      small pa pb hne half hnorm
  · push_neg at small
    obtain ⟨x,hx0,hx1,hx2⟩ := small
    obtain ⟨start,hstart⟩ := SmallCubicModels.five_from_other T x (b-a) half.1 hj hx0 hx1 hx2
    rcases cubic_dyadic_five_image T a b hc pa pb hne half start hstart with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

theorem origin_dyadic_any_image {a b s : F}
    (half : Function.Bijective (fun z : F => z+z))
    (hd : cub T (b-a) = b-a)
    (hs : dev T a = T (dev T s) - dev T s)
    (ha : ∀ z, difference T z ≠ a) (hb : ∀ z, difference T z ≠ b)
    (hne : T (b-a) ≠ b-a) :
    ∃ n, (n=4 ∨ n=8 ∨ n=16 ∨ n=32) ∧ HasCycle (affine T a) (affine T b) n := by
  apply restrict_origin_cycle T half hd hs ha hb hne
  intro a' b' hj hc hap hbp hnf
  rcases cubic_dyadic_any_image (restrictT T) a' b' hc hap hbp hnf hj with h | h | h | h
  · exact ⟨4,Or.inl rfl,h⟩
  · exact ⟨8,Or.inr (Or.inl rfl),h⟩
  · exact ⟨16,Or.inr (Or.inr (Or.inl rfl)),h⟩
  · exact ⟨32,Or.inr (Or.inr (Or.inr rfl)),h⟩

#print axioms cubic_dyadic_any_image
#print axioms origin_dyadic_any_image
end OrderTwoSlit
