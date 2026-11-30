import Mathlib

open Real Set BigOperators

namespace AgrawalIV1

noncomputable def poissonPoint (j : ℕ) (q : ℝ) : ℝ :=
  exp (-q) * q^j / (j.factorial:ℝ)

noncomputable def poissonPrefix (m : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, poissonPoint j q

theorem poissonPoint_pos {q : ℝ} (hq : 0 < q) (j : ℕ) : 0 < poissonPoint j q := by
  unfold poissonPoint
  positivity

private theorem poissonPoint_succ_mul (j : ℕ) (q : ℝ) :
    ((j:ℝ)+1)*poissonPoint (j+1) q = q*poissonPoint j q := by
  unfold poissonPoint
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have h1 : 0 < (j:ℝ)+1 := by positivity
  have h2 : 0 < (j.factorial:ℝ) := by positivity
  field_simp [h1.ne',h2.ne']
  <;> ring

private theorem poissonPoint_zero_deriv (q : ℝ) :
    HasDerivAt (poissonPoint 0) (-poissonPoint 0 q) q := by
  have he : poissonPoint 0 = (fun x => exp (-x)) := by funext x; simp [poissonPoint]
  rw [he]
  simpa [id_eq] using (hasDerivAt_id q).neg.exp

private theorem poissonPoint_succ_deriv (j : ℕ) (q : ℝ) :
    HasDerivAt (poissonPoint (j+1)) (poissonPoint j q-poissonPoint (j+1) q) q := by
  convert (((hasDerivAt_id q).neg.exp).mul ((hasDerivAt_id q).pow (j+1))).div_const
    ((j+1).factorial:ℝ) using 1
  · rfl
  · simp only [poissonPoint,id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, pow_succ]
    have h1 : 0 < (j:ℝ)+1 := by positivity
    have h2 : 0 < (j.factorial:ℝ) := by positivity
    field_simp [h1.ne',h2.ne']
    <;> simp [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring

private theorem poissonPrefix_succ_deriv (j : ℕ) (q : ℝ) :
    HasDerivAt (poissonPrefix (j+1)) (-poissonPoint j q) q := by
  induction j with
  | zero =>
    have he : poissonPrefix (0+1) = poissonPoint 0 := by funext x; simp [poissonPrefix]
    rw [he]
    exact poissonPoint_zero_deriv q
  | succ j ih =>
    have hEq : poissonPrefix (j+1+1) =
        fun x => poissonPrefix (j+1) x + poissonPoint (j+1) x := by
      funext x
      exact Finset.sum_range_succ _ _
    rw [hEq]
    convert ih.add (poissonPoint_succ_deriv j q) using 1
    ring

/-- Closed form for the normalized cubic on the interval [m,m+1]. -/
noncomputable def poissonCubicWindow (m : ℕ) (q : ℝ) : ℝ :=
  let d := q-(m:ℝ)
  (2-(2*d-d^2)/q)*poissonPoint m q - poissonPrefix m q/q

theorem poissonCubicWindow_deriv (j : ℕ) {q : ℝ} (hq : 0 < q) :
    let m := j+1
    let d := q-(m:ℝ)
    HasDerivAt (poissonCubicWindow m)
      ((poissonPrefix m q - ((m:ℝ)-d^2*(1-d))*poissonPoint m q)/q^2) q := by
  let m := j+1
  let d := q-(m:ℝ)
  have hP : poissonPoint j q = (m:ℝ)*poissonPoint m q/q := by
    apply (eq_div_iff hq.ne').2
    have H := poissonPoint_succ_mul j q
    simpa [m,mul_comm] using H.symm
  have hC : HasDerivAt (fun x : ℝ => 2-(2*(x-(m:ℝ))-(x-(m:ℝ))^2)/x)
      (-(((2-2*d)*q)-(2*d-d^2))/q^2) q := by
    have hd := (hasDerivAt_id q).sub_const (m:ℝ)
    convert ((((hd.const_mul 2).sub (hd.pow 2)).div (hasDerivAt_id q) hq.ne').const_sub 2)
      using 1
    · rfl
    · simp [d,id_eq]
      ring
  change HasDerivAt (poissonCubicWindow m)
    ((poissonPrefix m q - ((m:ℝ)-d^2*(1-d))*poissonPoint m q)/q^2) q
  have hg := (hC.mul (poissonPoint_succ_deriv j q)).sub
    ((poissonPrefix_succ_deriv j q).div (hasDerivAt_id q) hq.ne')
  convert hg using 1
  · rfl
  · simp only [id_eq]
    rw [hP]
    dsimp only [d,m]
    field_simp [hq.ne']
    <;> ring

private theorem poissonPoint_mono_up_to {m : ℕ} {q : ℝ} (hq : 0 < q) (hm : (m:ℝ) ≤ q)
    {i : ℕ} (hi : i ≤ m) : poissonPoint i q ≤ poissonPoint m q := by
  have h (j : ℕ) (hij : i ≤ j) : j ≤ m → poissonPoint i q ≤ poissonPoint j q := by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih =>
      intro hj
      have hjq : (j:ℝ)+1 ≤ q := by
        have h := (show ((j+1:ℕ):ℝ) ≤ (m:ℝ) by exact_mod_cast hj).trans hm
        simpa using h
      apply (ih (Nat.le_of_succ_le hj)).trans
      apply (le_of_mul_le_mul_left _ hq)
      rw [← poissonPoint_succ_mul]
      exact mul_le_mul_of_nonneg_right hjq (poissonPoint_pos hq _).le
  exact h m hi le_rfl

private theorem poissonPrefix_deficit {m : ℕ} {q : ℝ} (hm : 2 ≤ m) (hq : (m:ℝ) ≤ q) :
    poissonPrefix m q ≤ ((m:ℝ)-1/2)*poissonPoint m q := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hqp : 0 < q := by linarith
  have hp0 : poissonPoint 0 q ≤ poissonPoint m q/2 := by
    have hh := poissonPoint_succ_mul 0 q
    norm_num at hh
    have hm0 := poissonPoint_mono_up_to hqp hq (show 1 ≤ m by omega)
    have hh' := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ q by linarith)
      (poissonPoint_pos hqp 0).le
    linarith
  have hv : poissonPrefix m q ≤
      ∑ i ∈ Finset.range m, (if i=0 then poissonPoint m q/2 else poissonPoint m q) := by
    apply Finset.sum_le_sum
    intro i hi
    split_ifs with h
    · rw [h]; exact hp0
    · exact poissonPoint_mono_up_to hqp hq (le_of_lt (Finset.mem_range.mp hi))
  have hsum : (∑ i ∈ Finset.range m, (if i=0 then poissonPoint m q/2 else poissonPoint m q)) =
      ((m:ℝ)-1/2)*poissonPoint m q := by
    have hsplit (i : ℕ) : (if i=0 then poissonPoint m q/2 else poissonPoint m q) =
        poissonPoint m q - if i=0 then poissonPoint m q/2 else 0 := by
      by_cases h : i=0 <;> simp [h] <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (show 0 < m by omega))]
    ring
  exact hv.trans_eq hsum

/-- The cubic closed form decreases on every unit Poisson mean interval
starting at a positive integer; no finite mesh or numerical oracle is used. -/
theorem poissonCubicWindow_antitone {m : ℕ} (hm : 0 < m) :
    AntitoneOn (poissonCubicWindow m) (Icc (m:ℝ) ((m:ℝ)+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hj : (0:ℝ) < (j+1:ℕ) := by positivity
  have hd (q : ℝ) (hq : (j+1:ℕ) ≤ q) := poissonCubicWindow_deriv j (hj.trans_le hq)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro q hq
    exact (hd q hq.1).continuousAt.continuousWithinAt
  · intro q hq
    exact (hd q (interior_subset hq).1).differentiableAt.differentiableWithinAt
  · intro q hq
    have hmem : q ∈ Icc (((j+1:ℕ):ℝ)) (((j+1:ℕ):ℝ)+1) := interior_subset hq
    rw [(hd q hmem.1).deriv]
    let d : ℝ := q-((j+1:ℕ):ℝ)
    have hd0 : 0 ≤ d := sub_nonneg.mpr hmem.1
    have hd1 : d ≤ 1 := by dsimp [d]; linarith [hmem.2]
    have he0 : 0 ≤ d*(1-d) := mul_nonneg hd0 (by linarith)
    have he1 : d*(1-d) ≤ 1/4 := by nlinarith [sq_nonneg (d-1/2)]
    have hE : d^2*(1-d) ≤ 1/4 := by
      nlinarith only [mul_le_mul hd1 he1 he0 zero_le_one]
    have hqp := hj.trans_le hmem.1
    have hineq : poissonPrefix (j+1) q ≤
        (((j+1:ℕ):ℝ)-d^2*(1-d))*poissonPoint (j+1) q := by
      by_cases hz : j=0
      · subst j
        have ht : poissonPrefix 1 q = poissonPoint 1 q/q := by
          apply (eq_div_iff hqp.ne').2
          simpa [poissonPrefix,mul_comm] using (poissonPoint_succ_mul 0 q).symm
        have hqeq : q=1+d := by dsimp [d]; norm_num
        have hx : d^2*(1-d)*q ≤ d := by
          rw [hqeq]
          nlinarith only [sq_nonneg (d^2), mul_nonneg (show 0 ≤ 1-d by linarith) hd0]
        rw [ht]
        norm_num only [Nat.zero_add,Nat.cast_one]
        change poissonPoint 1 q/q ≤ (1-d^2*(1-d))*poissonPoint 1 q
        apply (div_le_iff₀ hqp).2
        have hY : (1:ℝ) ≤ (1-d^2*(1-d))*q := by nlinarith only [hx,hqeq]
        calc
          poissonPoint 1 q ≤ ((1-d^2*(1-d))*q)*poissonPoint 1 q := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hY (poissonPoint_pos hqp 1).le
          _ = _ := by ring
      · exact (poissonPrefix_deficit (show 2 ≤ j+1 by omega) hmem.1).trans
          (mul_le_mul_of_nonneg_right (by linarith) (poissonPoint_pos hqp _).le)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hineq) (sq_nonneg _)

private theorem poissonCubicWindow_next (m : ℕ) :
    poissonCubicWindow (m+1) ((m:ℝ)+1) = poissonCubicWindow m ((m:ℝ)+1) := by
  have hp : poissonPoint (m+1) ((m:ℝ)+1) = poissonPoint m ((m:ℝ)+1) := by
    exact mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0) (poissonPoint_succ_mul m _)
  have H : poissonPrefix (m+1) ((m:ℝ)+1) =
      poissonPrefix m ((m:ℝ)+1) + poissonPoint m ((m:ℝ)+1) :=
    Finset.sum_range_succ _ _
  unfold poissonCubicWindow
  rw [hp,H,Nat.cast_add,Nat.cast_one]
  ring

private theorem poissonCubicWindow_integer_le (j : ℕ) :
    poissonCubicWindow (j+1) ((j:ℝ)+1) ≤ exp (-1) := by
  induction j with
  | zero =>
    norm_num [poissonCubicWindow,poissonPrefix,poissonPoint]
    linarith
  | succ j ih =>
    rw [Nat.cast_succ]
    have h1 := poissonCubicWindow_next (j+1)
    rw [Nat.cast_succ] at h1
    rw [h1]
    have hmon := poissonCubicWindow_antitone (m:=j+1) (by omega)
    have H : poissonCubicWindow (j+1) (((j+1:ℕ):ℝ)+1) ≤
        poissonCubicWindow (j+1) ((j+1:ℕ):ℝ) :=
      hmon ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
    push_cast at H
    exact H.trans ih

/-- The lower cubic cap follows from the unique maximum at Poisson mean one. -/
theorem poissonCubicWindow_le_exp_neg_one {m : ℕ} {q : ℝ} (hq : 0 < q)
    (hm : (m:ℝ) ≤ q) (hm' : q ≤ (m:ℝ)+1) :
    poissonCubicWindow m q ≤ exp (-1) := by
  cases m with
  | zero =>
    have hq1 : q ≤ 1 := by simpa using hm'
    have hEq : poissonCubicWindow 0 q = q*exp (-q) := by
      simp [poissonCubicWindow,poissonPrefix,poissonPoint]
      field_simp
      <;> ring
    rw [hEq]
    have haux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (q-1)) (exp_nonneg (-q))
    rw [← exp_add,show q-1 + -q = -1 by ring] at haux
    linarith
  | succ j =>
    have H : poissonCubicWindow (j+1) q ≤ poissonCubicWindow (j+1) ((j+1:ℕ):ℝ) :=
      poissonCubicWindow_antitone (m:=j+1) (by omega)
        ⟨le_rfl,by linarith⟩ ⟨hm,hm'⟩ hm
    exact H.trans (by simpa using poissonCubicWindow_integer_le j)

theorem exp_neg_one_le_cubic_cap : exp (-1:ℝ) ≤ 37/100 := by
  have hex := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hex
  rw [exp_neg, ← one_div]
  apply (div_le_iff₀ (exp_pos _)).2
  linarith

#print axioms poissonCubicWindow_le_exp_neg_one
#print axioms exp_neg_one_le_cubic_cap
#print axioms poissonCubicWindow_deriv
#print axioms poissonCubicWindow_antitone

end AgrawalIV1

namespace AgrawalIV1

open Real Set BigOperators

private theorem poisson_finite_shift (q : ℝ) (H : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), ((i:ℝ)*poissonPoint i q*H i)) =
      q*(∑ i ∈ Finset.range m, (poissonPoint i q*H (i+1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m.succ+1=(m+1)+1 by omega, Finset.sum_range_succ,ih]
    rw [Finset.sum_range_succ,Nat.cast_add,Nat.cast_one,
      poissonPoint_succ_mul]
    ring

private theorem poisson_finite_center (q : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (poissonPoint i q*(q-(i:ℝ)))) = q*poissonPoint m q := by
  calc
    _ = q*(∑ i ∈ Finset.range (m+1), poissonPoint i q) -
        ∑ i ∈ Finset.range (m+1), ((i:ℝ)*poissonPoint i q*(1:ℝ)) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [poisson_finite_shift q (fun _ => 1) m,Finset.sum_range_succ]
      simp only [mul_one]
      ring

/-- Exact finite summation-by-parts identity for the normalized lower cubic.
For q in [m,m+1] these are all the positive summands of the Poisson moment. -/
theorem poissonCubicWindow_eq_finite {q : ℝ} (hq : 0 < q) (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), (poissonPoint j q*(q-(j:ℝ))^3))/q^2 =
      poissonCubicWindow m q := by
  let d := q-(m:ℝ)
  let H : ℕ → ℝ := fun i => (q-(i:ℝ))^2
  have hcube : (∑ i ∈ Finset.range (m+1), (poissonPoint i q*(q-(i:ℝ))^3)) =
      q*((∑ i ∈ Finset.range (m+1), (poissonPoint i q*H i)) -
        ∑ i ∈ Finset.range m, (poissonPoint i q*H (i+1))) := by
    calc
      _ = q*(∑ i ∈ Finset.range (m+1), (poissonPoint i q*H i)) -
          ∑ i ∈ Finset.range (m+1), ((i:ℝ)*poissonPoint i q*H i) := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [H]
        ring
      _ = _ := by rw [poisson_finite_shift]; ring
  have hdif : ((∑ i ∈ Finset.range (m+1), (poissonPoint i q*H i)) -
        ∑ i ∈ Finset.range m, (poissonPoint i q*H (i+1))) =
      (∑ i ∈ Finset.range m, (poissonPoint i q*(2*(q-(i:ℝ))-1))) + poissonPoint m q*d^2 := by
    rw [Finset.sum_range_succ,add_sub_right_comm,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [H]
    push_cast
    ring
  have hcenter := poisson_finite_center q m
  rw [Finset.sum_range_succ] at hcenter
  have ht : (∑ i ∈ Finset.range m, (poissonPoint i q*(2*(q-(i:ℝ))-1))) =
      2*(q*poissonPoint m q - poissonPoint m q*d) - poissonPrefix m q := by
    have hE : (∑ i ∈ Finset.range m, (poissonPoint i q*(2*(q-(i:ℝ))-1))) =
        2*(∑ i ∈ Finset.range m, (poissonPoint i q*(q-(i:ℝ)))) - poissonPrefix m q := by
      unfold poissonPrefix
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hE]
    dsimp [d]
    linarith only [hcenter]
  rw [hcube,hdif,ht]
  unfold poissonCubicWindow
  dsimp [d]
  field_simp [hq.ne']
  <;> ring

theorem poisson_lower_cubic_finite_cap {q : ℝ} (hq : 0 < q) {m : ℕ}
    (hm : (m:ℝ) ≤ q) (hm' : q ≤ (m:ℝ)+1) :
    (∑ j ∈ Finset.range (m+1), (poissonPoint j q*(q-(j:ℝ))^3))/q^2 ≤ 37/100 := by
  rw [poissonCubicWindow_eq_finite hq]
  exact (poissonCubicWindow_le_exp_neg_one hq hm hm').trans exp_neg_one_le_cubic_cap

/-- Sharp analytic bound on the actual Poisson cubic, with all means
and all natural counts included. The sum has finite support. -/
theorem poisson_lower_cubic_sharp {q : ℝ} (hq : 0 < q) :
    (∑' j : ℕ, poissonPoint j q*(max 0 (q-(j:ℝ)))^3)/q^2 ≤ exp (-1) := by
  let m := ⌊q⌋₊
  have hm : (m:ℝ) ≤ q := Nat.floor_le hq.le
  have hm' : q < (m:ℝ)+1 := Nat.lt_floor_add_one q
  rw [tsum_eq_sum (s:=Finset.range (m+1))]
  · have he : (∑ j ∈ Finset.range (m+1), (poissonPoint j q*(max 0 (q-(j:ℝ)))^3)) =
        ∑ j ∈ Finset.range (m+1), (poissonPoint j q*(q-(j:ℝ))^3) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      have hjq : (j:ℝ) ≤ q := (show (j:ℝ) ≤ (m:ℝ) by exact_mod_cast hjm).trans hm
      rw [max_eq_right (sub_nonneg.mpr hjq)]
    rw [he,poissonCubicWindow_eq_finite hq]
    exact poissonCubicWindow_le_exp_neg_one hq hm hm'.le
  · intro j hj
    have hjm : m+1 ≤ j := by simpa only [Finset.mem_range,not_lt] using hj
    have hjq : q ≤ (j:ℝ) := hm'.le.trans (by exact_mod_cast hjm)
    simp [max_eq_left (sub_nonpos.mpr hjq)]

#print axioms poisson_lower_cubic_sharp
#print axioms poissonCubicWindow_eq_finite
#print axioms poisson_lower_cubic_finite_cap

end AgrawalIV1
