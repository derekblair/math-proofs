import CubicRatioActual
import CubicBudgetFive
import CubicLargeActual

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem nonzero_norm_b_dyadic_five_image
    (a b : F)
    (hc : ∀ z, cub T z = z)
    (nb : b + T b + T (T b) ≠ 0)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Bijective (fun z : F => z+z))
    (start : Fin 5 → F) (hstart : Function.Injective (fun i => difference T (start i))) :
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
    obtain ⟨i,hi⟩ := avoid_active_targets_five T (P a) (P b) (fun j : Fin 3 => [((1 : ℤ) • (T a) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b)),((1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b)))][j]) (fun j : Fin 3 => [((1 : ℤ) • (T (T a)) + (1 : ℤ) • (T b)),((1 : ℤ) • (T a) + (1 : ℤ) • (T (T b))),((-1 : ℤ) • (a) + (1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (1 : ℤ) • (b))][j]) ((-2 : ℤ) • (a) + (1 : ℤ) • (b)) ((1 : ℤ) • (T a) + (1 : ℤ) • (T (T a)) + (-1 : ℤ) • (b) + (-1 : ℤ) • (T b) + (-1 : ℤ) • (T (T b))) ((-1 : ℤ) • (a) + (1 : ℤ) • (b) + (1 : ℤ) • (T b) + (1 : ℤ) • (T (T b)))
      (hnpj a pa) r1 r2 hc start hstart
    exact nonzero_norm_c32_generic T P a b (start i) hc hP hne half.1 nb
      (hnpj a pa) (hnpj b pb) (quotient_difference_no_two T half)
      (hfix a pa) (hfix b pb) hn hi


theorem cubic_dyadic_five_image
    (a b : F)
    (hc : ∀ z, cub T z = z)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Bijective (fun z : F => z+z))
    (start : Fin 5 → F) (hstart : Function.Injective (fun i => difference T (start i))) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases hb : norm3 T b = 0
  · by_cases ha : norm3 T a = 0
    · right; right
      have h0 (z : F) (h : norm3 T z = 0) : T (T z) = -(z+T z) := by
        change (z+T z)+T (T z) = 0 at h
        exact eq_neg_of_add_eq_zero_right h
      exact zero_norm_c32_five_image T a b hc (h0 a ha) (h0 b hb) pa pb hne half.1 start hstart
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
      have his : Function.Injective (fun i => difference T.symm (start i)) := by
        intro i j h
        apply hstart
        apply negEinj
        simpa only [hdif] using h
      rcases nonzero_norm_b_dyadic_five_image T.symm (-T.symm b) (-T.symm a)
        hsc hn (hproper b pb) (hproper a pa) hnonfix half start his with h | h | h
      · exact Or.inl (mirror_affine_cycle T a b h)
      · exact Or.inr (Or.inl (mirror_affine_cycle T a b h))
      · exact Or.inr (Or.inr (mirror_affine_cycle T a b h))
  · exact nonzero_norm_b_dyadic_five_image T a b hc hb pa pb hne half start hstart

theorem origin_dyadic_five_image {a b s : F}
    (half : Function.Bijective (fun x : F => x+x))
    (hd : cub T (b-a) = b-a)
    (hs : dev T a = T (dev T s) - dev T s)
    (ha : ∀ z, difference T z ≠ a) (hb : ∀ z, difference T z ≠ b)
    (hne : T (b-a) ≠ b-a)
    (start : Fin 5 → fixed T)
    (hstart : Function.Injective (fun i => difference (restrictT T) (start i))) :
    ∃ n, (n=4 ∨ n=8 ∨ n=16 ∨ n=32) ∧ HasCycle (affine T a) (affine T b) n := by
  apply restrict_origin_cycle T half hd hs ha hb hne
  intro a' b' hj hc hap hbp hnf
  rcases cubic_dyadic_five_image (restrictT T) a' b' hc hap hbp hnf hj start hstart with h | h | h
  · exact ⟨4,Or.inl rfl,h⟩
  · exact ⟨8,Or.inr (Or.inl rfl),h⟩
  · exact ⟨32,Or.inr (Or.inr (Or.inr rfl)),h⟩


#print axioms nonzero_norm_b_dyadic_five_image
#print axioms cubic_dyadic_five_image
#print axioms origin_dyadic_five_image
end OrderTwoSlit
