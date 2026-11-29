import LaurentSupport

namespace OrderTwoSlit.General
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]

private theorem three_not_pair (a b c p q : F) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : a=p ∨ a=q) (hb : b=p ∨ b=q) (hc : c=p ∨ c=q) : False := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  all_goals first
    | exact hab (ha.trans hb.symm)
    | exact hac (ha.trans hc.symm)
    | exact hbc (hb.trans hc.symm)

theorem avoid_parallelogram_in_coset (P : F →+ Q) (c d e x y z : F)
    (hd : P d≠0) (he : P e≠0)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (py : P y=P x) (pz : P z=P x) :
    ∃ w, (w=x ∨ w=y ∨ w=z) ∧ w ∉ [c,c+d,c+e,c+d+e] := by
  classical
  by_contra h
  push_neg at h
  have hx := h x (Or.inl rfl)
  have hy := h y (Or.inr (Or.inl rfl))
  have hz := h z (Or.inr (Or.inr rfl))
  have near (k : F) (hk : P k=P x) (hm : k ∈ [c,c+d,c+e,c+d+e]) :
      k=c ∨ k=c+d ∨ k=c+e ∨ k=c+d+e := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hm
  by_cases H : P x=P c ∨ P x=P (c+d+e)
  · have f (k : F) (hk : P k=P x) (hm : k ∈ [c,c+d,c+e,c+d+e]) :
        k=c ∨ k=c+d+e := by
      rcases near k hk hm with e₁ | e₂ | e₃ | e₄
      · exact Or.inl e₁
      · subst k
        exfalso
        rcases H with H | H
        · have eq : P c+P d=P c+0 := by simpa [map_add] using hk.trans H
          exact hd (add_left_cancel eq)
        · have eq : P c+P d+0=P c+P d+P e := by simpa [map_add] using hk.trans H
          exact he (add_left_cancel eq).symm
      · subst k
        exfalso
        rcases H with H | H
        · have eq : P c+P e=P c+0 := by simpa [map_add] using hk.trans H
          exact he (add_left_cancel eq)
        · have eq : P c+P e+0=P c+P e+P d := by
            simpa only [map_add,add_zero,add_right_comm] using hk.trans H
          exact hd (add_left_cancel eq).symm
      · exact Or.inr e₄
    exact three_not_pair x y z _ _ hxy hxz hyz (f x rfl hx) (f y py hy) (f z pz hz)
  · have f (k : F) (hk : P k=P x) (hm : k ∈ [c,c+d,c+e,c+d+e]) :
        k=c+d ∨ k=c+e := by
      rcases near k hk hm with rfl | h₁ | h₂ | rfl
      · exact False.elim (H (Or.inl hk.symm))
      · exact Or.inl h₁
      · exact Or.inr h₂
      · exact False.elim (H (Or.inr hk.symm))
    exact three_not_pair x y z _ _ hxy hxz hyz (f x rfl hx) (f y py hy) (f z pz hz)

#print axioms avoid_parallelogram_in_coset
end OrderTwoSlit.General
