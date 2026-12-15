import CubicSlitFinal
import CubicInjectiveQuotient

namespace OrderTwoSlit.NoTwoTorsion
open OrderTwoRecover
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem restrict_origin_cycle {a b s : F}
    (half : Function.Injective (fun x : F => x+x))
    (hd : cub T (b-a) = b-a)
    (hs : dev T a = T (dev T s) - dev T s)
    (ha : ∀ x, T x - x ≠ a) (hb : ∀ x, T x - x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (cubic_case : ∀ a' b' : fixed T,
      Function.Injective (fun x : fixed T => x+x) →
      (∀ x : fixed T, cub (restrictT T) x = x) →
      (∀ x : fixed T, restrictT T x - x ≠ a') →
      (∀ x : fixed T, restrictT T x - x ≠ b') →
      restrictT T (b'-a') ≠ b'-a' →
      ∃ n, (n=4 ∨ n=8 ∨ n=16 ∨ n=32) ∧
        HasCycle (affine (restrictT T) a') (affine (restrictT T) b') n) :
    ∃ n, (n=4 ∨ n=8 ∨ n=16 ∨ n=32) ∧ HasCycle (affine T a) (affine T b) n := by
  obtain ⟨ma,mb⟩ := fixed_rebase T hd hs
  let o := -s
  let a' : fixed T := ⟨rebase T o a,ma⟩
  let b' : fixed T := ⟨rebase T o b,mb⟩
  have nonImage (c : F) (hc : ∀ x, T x-x ≠ c)
      (mc : rebase T o c ∈ fixed T) :
      ∀ x : fixed T, restrictT T x - x ≠ (⟨rebase T o c,mc⟩ : fixed T) := by
    intro x hx
    have hv : T (x : F) - x = rebase T o c := congrArg Subtype.val hx
    apply hc ((x : F)-o)
    simp only [map_sub, rebase] at *
    calc
      _ = (T (x : F) - x) - T o + o := by abel
      _ = _ := by rw [hv]; abel
  have hne' : restrictT T (b'-a') ≠ b'-a' := by
    intro e
    have ev : T (rebase T o b - rebase T o a) = rebase T o b - rebase T o a :=
      congrArg Subtype.val e
    have hsub : rebase T o b - rebase T o a = b-a := by simp only [rebase]; abel
    exact hne (hsub ▸ ev)
  obtain ⟨n,hn,h⟩ := cubic_case a' b' (fun _ _ e => Subtype.ext (half (congrArg Subtype.val e))) (cube_restrict T)
    (nonImage a ha ma) (nonImage b hb mb) hne'
  exact ⟨n,hn,lift_fixed_cycle T ma mb h⟩


theorem doubled_projection_left_c8
    (a b : F) (hc : ∀ z, cub T z = z)
    (half : Function.Injective (fun x : F => x+x))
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
    fun h => hn (cubic_quotient_difference_no_two T hc half (by simpa using h))
  exact ratio_1_tape T (qdiff T) a b hc (invariant_qdiff T) (T u) hr he hn h2

theorem doubled_projection_right_c8
    (a b : F) (hc : ∀ z, cub T z = z)
    (half : Function.Injective (fun x : F => x+x))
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
    fun h => hn (cubic_quotient_difference_no_two T hc half (by simpa using h))
  exact ratio_2_tape T (qdiff T) a b hc (invariant_qdiff T) (-u) hr he hn h2


theorem nonzero_norm_b_dyadic_five_image
    (a b : F)
    (hc : ∀ z, cub T z = z)
    (nb : b + T b + T (T b) ≠ 0)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Injective (fun z : F => z+z))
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
    exact nonzero_norm_c32_generic T P a b (start i) hc hP hne half nb
      (hnpj a pa) (hnpj b pb) (cubic_quotient_difference_no_two T hc half)
      (hfix a pa) (hfix b pb) hn hi


theorem cubic_dyadic_five_image
    (a b : F)
    (hc : ∀ z, cub T z = z)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Injective (fun z : F => z+z))
    (start : Fin 5 → F) (hstart : Function.Injective (fun i => difference T (start i))) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases hb : norm3 T b = 0
  · by_cases ha : norm3 T a = 0
    · right; right
      have h0 (z : F) (h : norm3 T z = 0) : T (T z) = -(z+T z) := by
        change (z+T z)+T (T z) = 0 at h
        exact eq_neg_of_add_eq_zero_right h
      exact zero_norm_c32_five_image T a b hc (h0 a ha) (h0 b hb) pa pb hne half start hstart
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


theorem nonzero_norm_b_dyadic_nonopposite
    (a b : F)
    (hc : ∀ z, cub T z = z)
    (nb : b + T b + T (T b) ≠ 0)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Injective (fun z : F => z+z))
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
    exact nonzero_norm_c32_generic T P a b x hc hP hne half nb
      (hnpj a pa) (hnpj b pb) (cubic_quotient_difference_no_two T hc half)
      (hfix a pa) (hfix b pb) hn hi



theorem opposite_three_image_cycle
    (a b j : F) (hc : ∀ z, cub T z = z)
    (hj : j ≠ 0) (jmem : ∃ w, difference T w = j)
    (small : ∀ w, difference T w=0 ∨ difference T w=j ∨ difference T w= -j)
    (pa : ∀ x, difference T x ≠ a)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Injective (fun z : F => z+z))
    (op : qdiff T b = -qdiff T a) :
    HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 16 := by
  classical
  by_cases ratio : qdiff T b = qdiff T a + qdiff T a
  · exact Or.inl (doubled_projection_left_c8 T a b hc half pa ratio)
  right
  let P := qdiff T
  have hPa : P a ≠ 0 := qdiff_nonzero_of_proper T a pa
  have hPa2 : P a+P a ≠ 0 := fun e => hPa (cubic_quotient_difference_no_two T hc half (by simpa using e))
  have hPa3 : P a + P a + P a ≠ 0 := by
    intro e
    apply ratio
    change P b = P a+P a
    change P b = -P a at op
    rw [op]
    exact (eq_neg_of_add_eq_zero_left e).symm
  have hjj : j ≠ -j := by
    intro eq
    apply hj
    apply half
    change j+j=0+0
    calc
      _ = j+(-j) := congrArg (j+·) eq
      _ = 0+0 := by simp
  obtain ⟨w,hw⟩ := jmem
  have comm (x : F) : difference T (T x) = T (difference T x) := by simp [difference,map_sub]
  have tj : T j=j := by
    rcases small (T w) with h | h | h
    · rw [comm,hw] at h
      exact False.elim (hj (T.injective (h.trans (map_zero T).symm)))
    · rwa [comm,hw] at h
    · rw [comm,hw] at h
      have h2 : T (T j) = j := (congrArg T h).trans (by rw [map_neg,h,neg_neg])
      have h3 : T (T (T j))=j := hc j
      exact False.elim (hjj (h3.symm.trans ((congrArg T h2).trans h)))
  have fix (x : F) : T (difference T x) = difference T x := by
    rcases small x with h | h | h
    · simp [h]
    · simp [h,tj]
    · simp [h,tj]
  let e := difference T a
  have ab0 : P (a+b)=0 := by
    change P b = -P a at op
    simp [map_add,op]
  obtain ⟨v,hv⟩ := (QuotientAddGroup.eq_zero_iff (a+b)).mp ab0
  change difference T v = a+b at hv
  have fixab : T (a+b)=a+b := hv ▸ fix v
  have en : e ≠ 0 := by
    intro hz
    have ea : T a=a := sub_eq_zero.mp hz
    have eb0 : a + T b = a + b := by simpa only [map_add,ea] using fixab
    have eb : T b=b := add_left_cancel eb0
    exact hne (by simp [map_sub,ea,eb])
  have te : T e=e := fix a
  have ma : T a = a+e := by simp only [e,difference]; abel
  have pe : P e = 0 := (QuotientAddGroup.eq_zero_iff e).mpr ⟨a,rfl⟩
  have e3 : (3 : ℤ) • e=0 := by
    have h : norm3 T e=0 := by
      have ha3 : T (T (T a))=a := hc a
      simp only [e,difference,norm3,map_sub,ha3]
      abel
    simp only [norm3,te] at h
    calc
      _ = e+e+e := by abel
      _ = _ := h
  have sep (k : ℤ) (lo : 0 < |k|) (hi : |k| ≤ 3) : k • P a ≠ 0 := by
    obtain ⟨ll,rr⟩ := abs_le.mp hi
    have nz : k ≠ 0 := by
      intro hk
      simpa [hk] using lo
    have cases : k = -3 ∨ k = -2 ∨ k = -1 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    have ne1 : (1 : ℤ) • P a ≠ 0 := by simpa using hPa
    have ne2 : (2 : ℤ) • P a ≠ 0 := by simpa [two_zsmul] using hPa2
    have ne3 : (3 : ℤ) • P a ≠ 0 := by
      intro eq; apply hPa3
      calc _ = (3 : ℤ) • P a := by abel
           _ = _ := eq
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [neg_zsmul,neg_ne_zero] using ne3
    · simpa only [neg_zsmul,neg_ne_zero] using ne2
    · simpa only [neg_zsmul,neg_ne_zero] using ne1
    · exact ne1
    · exact ne2
    · exact ne3
  have triple (x : F) : difference T x=0 ∨ difference T x=e ∨ difference T x= -e := by
    rcases small a with ea | ea | ea
    · exact False.elim (en ea)
    · simpa only [show e=j from ea] using small x
    · rcases small x with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (by simpa [show e= -j from ea] using h))
      · exact Or.inr (Or.inl (by simpa [show e= -j from ea] using h))
  rcases triple v with f | f | f
  · have fb : b = -a + (0 : ℤ) • e := by
      calc _ = -a+(a+b) := by abel
           _ = _ := by rw [← hv,f,zero_zsmul]
    rw [fb]
    exact opposite_three_tape_0 T P a e ma te pe e3 en sep
  · have fb : b = -a + (1 : ℤ) • e := by
      calc _ = -a+(a+b) := by abel
           _ = _ := by rw [← hv,f,one_zsmul]
    rw [fb]
    exact opposite_three_tape_1 T P a e ma te pe e3 en sep
  · have e2 : -e = (2 : ℤ) • e := by
      symm
      apply eq_neg_of_add_eq_zero_left
      calc _ = (3 : ℤ) • e := by abel
           _ = _ := e3
    have fb : b = -a + (2 : ℤ) • e := by
      calc _ = -a+(a+b) := by abel
           _ = _ := by rw [← hv,f,e2]
    rw [fb]
    exact opposite_three_tape_2 T P a e ma te pe e3 en sep


private theorem three_with_right_norm (a b j : F)
    (hc : ∀ z, cub T z = z)
    (hj : j ≠ 0) (jmem : ∃ w, difference T w = j)
    (small : ∀ w, difference T w=0 ∨ difference T w=j ∨ difference T w= -j)
    (pa : ∀ x, difference T x ≠ a) (pb : ∀ x, difference T x ≠ b)
    (hne : T (b-a) ≠ b-a) (half : Function.Injective (fun z : F => z+z))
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
    (hne : T (b-a) ≠ b-a) (half : Function.Injective (fun z : F => z+z))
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


theorem cubic_dyadic_any_image (a b : F)
    (hc : ∀ z, cub T z = z)
    (pa : ∀ z, difference T z ≠ a) (pb : ∀ z, difference T z ≠ b)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Injective (fun z : F => z+z)) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  have hj : difference T (b-a) ≠ 0 := sub_ne_zero.mpr hne
  by_cases hn : norm3 T a = 0 ∧ norm3 T b = 0
  · rcases SmallCubicModels.zero_norm_any_image T a b half hc pa pb hn.1 hn.2 hj with h | h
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
    obtain ⟨start,hstart⟩ := SmallCubicModels.five_from_other T x (b-a) half hj hx0 hx1 hx2
    rcases cubic_dyadic_five_image T a b hc pa pb hne half start hstart with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

theorem origin_dyadic_any_image {a b s : F}
    (half : Function.Injective (fun z : F => z+z))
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
end OrderTwoSlit.NoTwoTorsion
