import CubicThreeOpposite
import CubicNonopposite

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

private theorem three_with_right_norm (a b j : F)
    (hc : ∀ z, cub T z = z)
    (hj : j ≠ 0) (jmem : ∃ w, difference T w = j)
    (small : ∀ w, difference T w=0 ∨ difference T w=j ∨ difference T w= -j)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a) (half : Function.Bijective (fun z : F => z+z))
    (nb : norm3 T b ≠ 0) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases ho : qdiff T a = -qdiff T b
  · have ho' : qdiff T b = -qdiff T a := by
      simpa using (congrArg Neg.neg ho).symm
    rcases opposite_three_image_cycle T a b j hc hj jmem small pa hne half ho' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases nonzero_norm_b_dyadic_nonopposite T a b hc nb pa pb hne half ho with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

theorem small_cubic_nonzero_norm (a b j : F)
    (hc : ∀ z, cub T z = z)
    (hj : j ≠ 0) (jmem : ∃ w, difference T w = j)
    (small : ∀ w, difference T w=0 ∨ difference T w=j ∨ difference T w= -j)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a) (half : Function.Bijective (fun z : F => z+z))
    (nonzero : norm3 T a ≠ 0 ∨ norm3 T b ≠ 0) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 := by
  rcases nonzero with ha | hb
  · have h3 (z : F) : T (T (T z)) = z := hc z
    have hs (z : F) : T.symm z = T (T z) := by
      apply T.injective
      rw [T.apply_symm_apply,h3]
    have hsc (z : F) : cub T.symm z = z := by simp only [cub,hs,h3]
    have hdif (z : F) : difference T.symm z = -(T.symm (difference T z)) := by
      simp only [difference,map_sub,T.symm_apply_apply]; abel
    have negEinj : Function.Injective (fun z => -(T.symm z)) :=
      neg_injective.comp T.symm.injective
    have hproper (z : F) (hz : ∀ x, difference T x ≠ z) (x : F) :
        difference T.symm x ≠ -T.symm z := by
      rw [hdif]
      exact fun hh => hz x (negEinj hh)
    have hswap : (-T.symm a)-(-T.symm b) = T.symm (b-a) := by
      rw [map_sub]; abel
    have hnonfix : T.symm ((-T.symm a)-(-T.symm b)) ≠ (-T.symm a)-(-T.symm b) := by
      rw [hswap]
      intro e
      have e1 := T.symm.injective e
      apply hne
      exact (congrArg T e1).symm.trans (T.apply_symm_apply _)
    have hinv (z : F) : norm3 T.symm (-T.symm z) = -(norm3 T z) := by
      simp only [norm3,map_neg,hs,h3]; abel
    have hn : norm3 T.symm (-T.symm a) ≠ 0 := by
      rw [hinv]
      exact neg_ne_zero.mpr ha
    have hj' : -(T.symm j) ≠ 0 := fun he => hj (negEinj (by simpa using he))
    have mem' : ∃ w, difference T.symm w = -(T.symm j) := by
      obtain ⟨w,hw⟩ := jmem
      exact ⟨w,by rw [hdif,hw]⟩
    have small' (w : F) : difference T.symm w=0 ∨
        difference T.symm w= -(T.symm j) ∨ difference T.symm w= -(-(T.symm j)) := by
      rw [hdif]
      rcases small w with h | h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by simp [h]))
    rcases three_with_right_norm T.symm (-T.symm b) (-T.symm a) (-T.symm j)
      hsc hj' mem' small' (hproper b pb) (hproper a pa) hnonfix half hn with h | h | h | h
    · exact Or.inl (mirror_affine_cycle T a b h)
    · exact Or.inr (Or.inl (mirror_affine_cycle T a b h))
    · exact Or.inr (Or.inr (Or.inl (mirror_affine_cycle T a b h)))
    · exact Or.inr (Or.inr (Or.inr (mirror_affine_cycle T a b h)))
  · exact three_with_right_norm T a b j hc hj jmem small pa pb hne half hb

#print axioms small_cubic_nonzero_norm
end OrderTwoSlit
