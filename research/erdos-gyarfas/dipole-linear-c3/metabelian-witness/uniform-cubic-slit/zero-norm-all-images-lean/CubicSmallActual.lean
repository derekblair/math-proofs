import CubicSmallTransfer

open OrderTwoRecover
namespace OrderTwoSlit.SmallCubicModels
variable {F : Type*} [AddCommGroup F]

theorem small_image_actual (T : F ≃+ F) (a b : F)
    (hd : Function.Injective (fun z : F => z+z))
    (hc : ∀ z, cub T z = z)
    (ha : ∀ z, difference T z ≠ a) (hb : ∀ z, difference T z ≠ b)
    (hNa : a+T a+T (T a)=0) (hNb : b+T b+T (T b)=0)
    (hne : difference T (b-a) ≠ 0)
    (hJ : ∀ z, difference T z = 0 ∨ difference T z = difference T (b-a) ∨
      difference T z = -difference T (b-a)) :
    HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  let j := difference T (b-a)
  have hj : j ≠ 0 := hne
  have hjEq : difference T (b-a) = j := rfl
  obtain ⟨Tj,h3j⟩ := cubic_image_three_basic T j (b-a) hjEq hj hd hc hJ
  have h3a := (t_cubic_norm_of_small T Tj h3j (hJ a)).symm.trans hNa
  have h3b := (t_cubic_norm_of_small T Tj h3j (hJ b)).symm.trans hNb
  have rep (z : F) : ∃ i : Fin 3, difference T z = bit3 j i := by
    rcases hJ z with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have proper (u : F) (hu : ∀ z, difference T z ≠ u) : ∀ i, u ≠ bit3 j i := by
    intro i eq
    fin_cases i
    · exact hu 0 (by simpa [difference] using eq.symm)
    · exact hu (b-a) eq.symm
    · exact hu (-(b-a)) (by rw [shift_diff_neg,hjEq]; exact eq.symm)
  have dfix (i : Fin 3) : difference T (bit3 j i) = 0 := by
    simp only [difference,bit3_map,Tj,sub_self]
  have relation : difference T b - difference T a = j := by
    simpa only [sub_eq_add_neg,shift_diff_add,shift_diff_neg] using hjEq
  have app (x : F) : T x = x+difference T x := by simp [difference]
  by_cases hex : ∃ c d : Fin 3, b=bit3 a c + bit3 j d
  · obtain ⟨c,d,e⟩ := hex
    have hline : b=-a+bit3 j d := by
      fin_cases c
      · change b=0+bit3 j d at e
        exact False.elim (proper b hb d (by simpa only [zero_add] using e))
      · change b=a+bit3 j d at e
        have ed : b-a=bit3 j d := by rw [e]; abel
        exact False.elim (hj (by rw [← hjEq,ed,dfix]))
      · exact e
    have hrel : difference T b = -difference T a := by
      rw [hline,shift_diff_add,shift_diff_neg,dfix,add_zero]
    have e3 : difference T a + difference T a + difference T a = 0 := by
      obtain ⟨s,es⟩ := rep a
      rw [es]
      fin_cases s
      · change (0:F)+0+0=0; simp
      · exact h3j
      · change -j+-j+-j=0
        rw [← neg_add,← neg_add,h3j,neg_zero]
    have h2 : difference T a + difference T a = -difference T a :=
      eq_neg_of_add_eq_zero_left e3
    have eN : difference T a = j := by
      calc
        _ = -(difference T a + difference T a) := by rw [h2, neg_neg]
        _ = difference T b - difference T a := by rw [hrel]; abel
        _ = j := relation
    apply Or.inl
    apply line_lift T a b j d ((app a).trans (congrArg (a+·) eN)) Tj h3a h3j hline
    exact coord2_injective a j hj h3a h3j hd (proper a ha)
  · have hind : ∀ c d, b ≠ bit3 a c + bit3 j d := fun c d e => hex ⟨c,d,e⟩
    obtain ⟨s,es⟩ := rep a
    have eb : difference T b = bit3 j (s+1) := by
      calc
        _ = (difference T b - difference T a) + difference T a := by abel
        _ = bit3 j s + j := by rw [relation,es,add_comm]
        _ = _ := by rw [bit3_add j h3j, bit3_one]
    apply Or.inr
    apply plane_lift T a b j s ((app a).trans (congrArg (a+·) es))
      ((app b).trans (congrArg (b+·) eb)) Tj h3a h3b h3j
    exact coord3_injective a b j hj h3a h3b h3j hd (proper a ha) hind

#print axioms small_image_actual
end OrderTwoSlit.SmallCubicModels
