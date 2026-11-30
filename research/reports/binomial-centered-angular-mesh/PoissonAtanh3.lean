namespace AgrawalIV1
open Real Set

noncomputable def atanh3 (q : ℝ) : ℝ := q+q^3/3+q^5/5

private noncomputable def atanhCore (q : ℝ) : ℝ := (log (1+q)-log (1-q))/2

private theorem atanhDerivative {q : ℝ} (h0 : -1 < q) (h1 : q < 1) :
    HasDerivAt atanhCore (1/(1-q^2)) q := by
  have hp : 0 < 1+q := by linarith
  have hm : 0 < 1-q := by linarith
  have L := (hasDerivAt_log hp.ne').comp q ((hasDerivAt_id q).const_add 1)
  have R := (hasDerivAt_log hm.ne').comp q ((hasDerivAt_id q).const_sub 1)
  convert (L.sub R).div_const 2 using 1
  · rfl
  · have hsq : 1-q^2 ≠ 0 := by
      rw [show 1-q^2=(1-q)*(1+q) by ring]
      positivity
    field_simp [hp.ne',hm.ne',hsq]
    ring

private theorem atanh3Derivative (q : ℝ) :
    HasDerivAt atanh3 (1+q^2+q^4) q := by
  have h := hasDerivAt_id q
  convert (h.add ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5) using 1
  · rfl
  · simp [id_eq] <;> ring

private theorem atanhErrorDerivative {q : ℝ} (h0 : -1 < q) (h1 : q < 1) :
    HasDerivAt (fun t => atanhCore t-atanh3 t) (q^6/(1-q^2)) q := by
  have hz : 0 < 1-q^2 := by nlinarith
  convert (atanhDerivative h0 h1).sub (atanh3Derivative q) using 1
  field_simp [hz.ne']
  ring

private theorem derivative_nonneg_endpoint {f : ℝ → ℝ} {g : ℝ → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hd : ∀ t ∈ Icc 0 q, HasDerivAt f (g t) t) (hg : ∀ t ∈ Icc 0 q, 0 ≤ g t) :
    f 0 ≤ f q := by
  have h : MonotoneOn f (Icc 0 q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have he : t ∈ Icc 0 q := ⟨ht.1.le,ht.2.le⟩
      rw [(hd t he).deriv]
      exact hg _ he
  exact h ⟨le_rfl,hq⟩ ⟨hq,le_rfl⟩ hq

/-- Three atanh terms and a directed geometric remainder on the full interval. -/
theorem atanh3_bounds {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    atanh3 q ≤ (log (1+q)-log (1-q))/2 ∧
    (log (1+q)-log (1-q))/2 ≤ atanh3 q+q^7/(7*(1-q^2)) := by
  have hd (t) (ht : t ∈ Icc 0 q) : HasDerivAt (fun x => atanhCore x-atanh3 x)
      (t^6/(1-t^2)) t :=
    atanhErrorDerivative (by linarith [ht.1]) (ht.2.trans_lt h1)
  have hz (t) (ht : t ∈ Icc 0 q) : 0 < 1-t^2 := by
    have ht' : t < 1 := ht.2.trans_lt h1
    rw [show 1-t^2=(1-t)*(1+t) by ring]
    exact mul_pos (by linarith) (by linarith [ht.1])
  have hL := derivative_nonneg_endpoint h0 hd (fun t ht => div_nonneg (by positivity) (hz t ht).le)
  have hx : 0 < 1-q^2 := hz q ⟨h0,le_rfl⟩
  let F := fun t : ℝ => t^7/(7*(1-q^2))-(atanhCore t-atanh3 t)
  have hD (t) (ht : t ∈ Icc 0 q) :
      HasDerivAt F (t^6/(1-q^2)-t^6/(1-t^2)) t := by
    convert ((((hasDerivAt_id t).pow 7).div_const (7*(1-q^2))).sub (hd t ht)) using 1
    · rfl
    · simp [id_eq]
      field_simp [hx.ne']
  have hG (t) (ht : t ∈ Icc 0 q) : 0 ≤ t^6/(1-q^2)-t^6/(1-t^2) := by
    apply sub_nonneg.2
    apply div_le_div_of_nonneg_left (by positivity) hx
    have H := pow_le_pow_left₀ ht.1 ht.2 2
    linarith
  have hU := derivative_nonneg_endpoint h0 hD hG
  dsimp [F,atanhCore,atanh3] at hL hU ⊢
  norm_num at hL hU
  constructor <;> linarith only [hL,hU]

#print axioms atanh3_bounds
end AgrawalIV1
