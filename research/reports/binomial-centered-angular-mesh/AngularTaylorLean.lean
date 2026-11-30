namespace AgrawalIV1

open Real Set BigOperators

noncomputable def negExpTrunc (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), ((-1:ℝ)^j*t^j/(j.factorial:ℝ))

private theorem negExpTrunc_zero_argument (n : ℕ) : negExpTrunc n 0=1 := by
  unfold negExpTrunc
  rw [Finset.sum_range_succ']
  have h : (∑ k ∈ Finset.range n, ((-1:ℝ)^(k+1)*0^(k+1)/((k+1).factorial:ℝ)))=0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp
  simp [h]

private theorem negExpTrunc_deriv_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (negExpTrunc (n+1)) (-negExpTrunc n t) t := by
  have hEq : negExpTrunc (n+1) =
      fun x => 1+ ∑ j ∈ Finset.range (n+1), ((-1:ℝ)^(j+1)*x^(j+1)/((j+1).factorial:ℝ)) := by
    funext x
    unfold negExpTrunc
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hD (j : ℕ) :
      HasDerivAt (fun x => (-1:ℝ)^(j+1)*x^(j+1)/((j+1).factorial:ℝ))
        (-((-1:ℝ)^j*t^j/(j.factorial:ℝ))) t := by
    have h := (((hasDerivAt_id t).pow (j+1)).const_mul ((-1:ℝ)^(j+1))).div_const
      ((j+1).factorial:ℝ)
    convert h using 1
    · rfl
    · simp only [pow_succ (-1:ℝ) j,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,
        Nat.cast_succ,id_eq,mul_one]
      have h1 : ((j:ℝ)+1) ≠ 0 := by positivity
      have h2 : (j.factorial:ℝ) ≠ 0 := by positivity
      field_simp [h1,h2]
      <;> ring
  rw [hEq]
  convert (HasDerivAt.fun_sum (u:=Finset.range (n+1)) (fun j _ => hD j)).const_add 1 using 1
  rw [negExpTrunc,Finset.sum_neg_distrib]

/-- The signed Taylor remainder is nonnegative on the positive real axis.
The induction uses only the derivative relation between consecutive truncations. -/
theorem negExpTrunc_signed {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ (-1:ℝ)^n*(negExpTrunc n t-exp (-t)) := by
  induction n generalizing t with
  | zero =>
    simp only [negExpTrunc,Nat.zero_add,Finset.sum_range_one,pow_zero,Nat.factorial_zero,
      Nat.cast_one,mul_one,div_one,one_mul,sub_nonneg]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  | succ n ih =>
    let F : ℝ → ℝ := fun x => (-1:ℝ)^(n+1)*(negExpTrunc (n+1) x-exp (-x))
    have hD (x : ℝ) : HasDerivAt F ((-1:ℝ)^n*(negExpTrunc n x-exp (-x))) x := by
      convert ((negExpTrunc_deriv_succ n x).sub ((hasDerivAt_id x).neg.exp)).const_mul
        ((-1:ℝ)^(n+1)) using 1
      · rfl
      · simp [pow_succ,id_eq]
        ring
    have hmono := interval_mono_of_derivative_nonneg (a:=0) (b:=t)
      (fun x _ => hD x) (fun x hx => ih hx.1)
    have h := hmono ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
    simpa [F,negExpTrunc_zero_argument] using h

theorem exp_neg_le_even_trunc {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : Even n) :
    exp (-t) ≤ negExpTrunc n t := by
  have h := negExpTrunc_signed ht n
  have h1 : (-1:ℝ)^n=1 := hn.neg_one_pow
  rw [h1,one_mul,sub_nonneg] at h
  exact h

#print axioms exp_neg_le_even_trunc

end AgrawalIV1
