namespace AgrawalIV1
open Real

def poissonRouteCheck (l e : ℕ) : List ℕ → Bool
  | [] => decide (l=e)
  | u::xs => decide (l < u ∧ u≤436*1024) && poissonIntervalCheck l u && poissonRouteCheck u e xs

theorem poissonRoute_append {l m e : ℕ} {xs ys : List ℕ}
    (hx : poissonRouteCheck l m xs = true) (hy : poissonRouteCheck m e ys = true) :
    poissonRouteCheck l e (xs++ys) = true := by
  induction xs generalizing l with
  | nil =>
    have he : l=m := of_decide_eq_true hx
    subst l
    exact hy
  | cons u xs ih =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.1 hx
    change ((decide (l < u ∧ u≤436*1024) && poissonIntervalCheck l u) && poissonRouteCheck u e (xs++ys)) = true
    exact Bool.and_eq_true_iff.2 ⟨h₀,ih h₁⟩

theorem poissonRoute_sound {l : ℕ} {xs : List ℕ} {q a : ℝ}
    (h : poissonRouteCheck l (436*1024) xs=true) (hL : (l:ℝ)/1024 < q)
    (hQ : q ≤ 436) (hq : 0 < q) (ha : 1/6 ≤ a) (ha1 : a ≤ 7/8) :
    ∃ u : ℝ, q ≤ u ∧ u ≤ 436 ∧ poissonTiltedHead q a ≤ coeff5600 u*rateBound a := by
  induction xs generalizing l with
  | nil =>
    have he : l=436*1024 := of_decide_eq_true h
    subst l
    norm_num at hL
    linarith
  | cons u xs ih =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨hh,hc⟩ := Bool.and_eq_true_iff.1 h₀
    have hgeom : l < u ∧ u≤436*1024 := of_decide_eq_true hh
    by_cases hU : q ≤ (u:ℝ)/1024
    · have hcU : (u:ℝ)/1024 ≤ 436 := by
        apply (div_le_iff₀ (by norm_num)).2
        exact_mod_cast hgeom.2
      exact ⟨(u:ℝ)/1024,hU,hcU,poissonIntervalCheck_sound hc hL.le hU hgeom.2 hq ha ha1⟩
    · exact ih h₁ (lt_of_not_ge hU)

theorem localPoisson5600_of_route {xs : List ℕ} (h : poissonRouteCheck 0 (436*1024) xs=true) :
    LocalPoisson5600Guard := by
  intro q a hq hQ ha ha1
  exact poissonRoute_sound h (by simpa using hq) hQ hq ha ha1

#print axioms localPoisson5600_of_route
end AgrawalIV1
