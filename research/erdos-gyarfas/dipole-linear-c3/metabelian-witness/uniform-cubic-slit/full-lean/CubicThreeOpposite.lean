import CubicThreeTapes
import CubicFiveActual

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem opposite_three_image_cycle
    (a b j : F) (hc : ∀ z, cub T z = z)
    (hj : j ≠ 0) (jmem : ∃ w, difference T w = j)
    (small : ∀ w, difference T w=0 ∨ difference T w=j ∨ difference T w= -j)
    (pa : ∀ x, difference T x ≠ a)
    (hne : T (b-a) ≠ b-a)
    (half : Function.Bijective (fun z : F => z+z))
    (op : qdiff T b = -qdiff T a) :
    HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 16 := by
  classical
  by_cases ratio : qdiff T b = qdiff T a + qdiff T a
  · exact Or.inl (doubled_projection_left_c8 T a b hc half pa ratio)
  right
  let P := qdiff T
  have hPa : P a ≠ 0 := qdiff_nonzero_of_proper T a pa
  have hPa2 : P a+P a ≠ 0 := fun e => hPa (quotient_difference_no_two T half (by simpa using e))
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
    apply half.1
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

#print axioms opposite_three_image_cycle
end OrderTwoSlit
