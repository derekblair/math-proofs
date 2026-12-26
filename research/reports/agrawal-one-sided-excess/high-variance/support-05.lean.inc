    1+(87/100:ℝ)*x+(139/75:ℝ)*x^2 ≤ 2/sqrt (1-x)-1 := by
  let p := 1+x/2+3*x^2/8+5*x^3/16
  have h1 : 0 < 1-x := by linarith
  have hs : 0 < sqrt (1-x) := sqrt_pos.2 h1
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hsq : p^2*(1-x) ≤ 1 := by
    have he : p^2*(1-x) =
        1-(35*x^4/64+7*x^5/32+35*x^6/256+25*x^7/256) := by dsimp [p]; ring
    rw [he]
    exact sub_le_self _ (by positivity)
  have hpS : p*sqrt (1-x) ≤ 1 := by
    have h := show (p*sqrt (1-x))^2 ≤ 1 by rwa [mul_pow,sq_sqrt h1.le]
    nlinarith only [h, mul_nonneg hp hs.le]
  have htarget : 2*p-1 ≤ 2/sqrt (1-x)-1 := by
    apply sub_le_sub_right _ 1
    apply (le_div_iff₀ hs).2
    linarith only [hpS,show (2*p)*sqrt (1-x)=2*(p*sqrt (1-x)) by ring]
  have hQ : 0 ≤ 13/100-(139/75-3/4)*x+5*x^2/8 := by
    have hz : 0 ≤ (1/8-x)*((139/75-3/4)-(5/8)*(x+1/8)) :=
      mul_nonneg (sub_nonneg.mpr hx') (by linarith)
    nlinarith only [hz]
  apply le_trans _ htarget
  dsimp [p]
  nlinarith only [mul_nonneg hx hQ]

/-- Small-tilt IV.1 from just the mean bound and one anchor MGF bound.
Works for every finite probability mass function. -/
theorem small_tilt_of_mean_anchor {ι : Type*} (S : Finset ι) {w Y : ι → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/8)
    (hw : ∀ k ∈ S, 0 ≤ w k) (hY : ∀ k ∈ S, 0 ≤ Y k)
    (hmass : ∑ k ∈ S, w k = 1)
    (hmean : ∑ k ∈ S, w k*Y k ≤ 87/100)
    (hanchor : ∑ k ∈ S, w k*exp (Y k/4) ≤ 4/3) :
    (∑ k ∈ S, w k*exp (x*Y k)) ≤ 2/sqrt (1-x)-1 := by
  have hcoef : 0 ≤ x-4*x^2 := by
    nlinarith only [mul_nonneg hx (show 0 ≤ 1-4*x by linarith)]
  have hpt (k : ι) (hk : k ∈ S) :
      w k*exp (x*Y k) ≤
        w k + (x-4*x^2)*(w k*Y k) + (16*x^2)*(w k*exp (Y k/4)-w k) := by
    have h := exp_remainder_scale (r:=4*x) (t:=Y k/4)
      (by positivity) (by linarith) (by exact div_nonneg (hY k hk) (by norm_num))
    rw [show 4*x*(Y k/4)=x*Y k by ring] at h
    have h0 : exp (x*Y k) ≤ 1+(x-4*x^2)*Y k + (16*x^2)*(exp (Y k/4)-1) := by
      nlinarith only [h]
    have h1 := mul_le_mul_of_nonneg_left h0 (hw k hk)
    convert h1 using 1
    ring
  have H := Finset.sum_le_sum hpt
  repeat rw [Finset.sum_add_distrib] at H
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hmass] at H
  have hm := mul_le_mul_of_nonneg_left hmean hcoef
  have ha := mul_le_mul_of_nonneg_left (sub_le_sub_right hanchor 1)
    (show 0 ≤ 16*x^2 by positivity)
  have h : (∑ k ∈ S, w k*exp (x*Y k)) ≤ 1+(87/100:ℝ)*x+(139/75:ℝ)*x^2 := by
    nlinarith only [H,hm,ha]
  exact h.trans (small_tilt_target hx hx')




end AgrawalIV1


open Real Set

namespace AgrawalIV1

noncomputable def entropyAtom (z : ℝ) : ℝ := z*log z-z+1

private theorem entropyAtom_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt entropyAtom (log z) z := by
  have h := hasDerivAt_id z
  convert ((h.mul (hasDerivAt_log hz.ne')).sub h).add_const 1 using 1
  · rfl
  · simp [id_eq, hz.ne']

private theorem log_Rat_upper {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    log z ≤ 2*(z-1)/(z+1) := by
  let F : ℝ → ℝ := fun u => log u - (2*(u-1)/(u+1))
  have hD (u : ℝ) (hu : 0 < u) :
      HasDerivAt F ((u-1)^2/(u*(u+1)^2)) u := by
    have h := hasDerivAt_id u
    have hu1 : u+1 ≠ 0 := by positivity
    convert (hasDerivAt_log hu.ne').sub
      ((((h.sub_const 1).const_mul 2).div (h.add_const 1) hu1)) using 1
    · rfl
    · simp only [id_eq]
      field_simp [hu.ne',hu1]
      <;> ring
  have hmono : MonotoneOn F (Icc z 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u hu => (hD u (hz.trans_le hu.1)).continuousAt.continuousWithinAt
    · intro u hu
      have h' : u ∈ Icc z 1 := interior_subset hu
      exact (hD u (hz.trans_le h'.1)).differentiableAt.differentiableWithinAt
    · intro u hu
      have h' : u ∈ Icc z 1 := interior_subset hu
      have h := hz.trans_le h'.1
      rw [(hD u h).deriv]
      positivity
  have hh := hmono (show z ∈ Icc z 1 from ⟨le_rfl,hz'⟩)
    (show (1:ℝ) ∈ Icc z 1 from ⟨hz',le_rfl⟩) hz'
  dsimp [F] at hh
  norm_num at hh
  linarith

/-- Pointwise quadratic-plus-negative-cubic entropy estimate including z = 0. -/
theorem entropyAtom_le_quadratic_cubic {z : ℝ} (hz : 0 ≤ z) :
    entropyAtom z ≤ (z-1)^2/2 + (max 0 (1-z))^3/2 := by
  rcases eq_or_lt_of_le hz with hzero | hz0
  · rw [← hzero]
    norm_num [entropyAtom]
  rcases le_total z 1 with h1 | h1
  · have hs := mul_le_mul_of_nonneg_left (log_Rat_upper hz0 h1) hz
    have hfrac : 1/(z+1) ≤ 1-z/2 := by
      apply (div_le_iff₀ (by positivity : 0 < z+1)).2
      nlinarith only [mul_nonneg hz (sub_nonneg.mpr h1)]
    calc
      entropyAtom z ≤ z*(2*(z-1)/(z+1))-z+1 := by unfold entropyAtom; linarith
      _ = (z-1)^2*(1/(z+1)) := by field_simp; ring
      _ ≤ (z-1)^2*(1-z/2) := mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
      _ = _ := by rw [max_eq_right (sub_nonneg.mpr h1)]; ring
  · let F : ℝ → ℝ := fun u => (u-1)^2/2-entropyAtom u
    have hD (u : ℝ) (hu : 0 < u) : HasDerivAt F (u-1-log u) u := by
      convert ((((hasDerivAt_id u).sub_const 1).pow 2).div_const 2).sub
        (entropyAtom_hasDerivAt hu) using 1
      · rfl
      · simp [id_eq]
    have hM : MonotoneOn F (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · intro u hu
        have hu' : 1 ≤ u := hu
        exact (hD u (by linarith)).continuousAt.continuousWithinAt
      · intro u hu
        have h' : u ∈ Ici (1:ℝ) := interior_subset hu
        have h'' : 1 ≤ u := h'
        exact (hD u (by linarith)).differentiableAt.differentiableWithinAt
      · intro u hu
        have h' : u ∈ Ici (1:ℝ) := interior_subset hu
        have h'' : 1 ≤ u := h'
        have hpos : 0 < u := by linarith
        rw [(hD u hpos).deriv]
        exact sub_nonneg.mpr (log_le_sub_one_of_pos hpos)
    have hh := hM (show (1:ℝ) ∈ Ici 1 from mem_Ici.mpr le_rfl) (mem_Ici.mpr h1) h1
    dsimp [F] at hh
    norm_num [entropyAtom] at hh
    simpa [entropyAtom,max_eq_left (sub_nonpos.mpr h1)] using hh


end AgrawalIV1

namespace AgrawalIV1

open Real Set BigOperators

theorem poissonPoint_hasSum (p : ℝ) : HasSum (fun j : ℕ => poissonPoint j p) 1 := by
  have h := (real_exp_hasSum p).mul_left (exp (-p))
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  convert h using 1
  funext j
  unfold poissonPoint
  ring

theorem poissonPoint_mean_hasSum (p : ℝ) :
    HasSum (fun j : ℕ => (j:ℝ)*poissonPoint j p) p := by
  have h := (poissonPoint_hasSum p).mul_left p
  rw [mul_one] at h
  have hs : HasSum (fun j : ℕ => ((j+1:ℕ):ℝ)*poissonPoint (j+1) p) p := by
    simpa only [Nat.cast_add,Nat.cast_one,poissonPoint_succ_mul] using h
  have H := (hasSum_nat_add_iff (f:=fun j : ℕ => (j:ℝ)*poissonPoint j p) 1).1 hs
  simpa using H

/-- An affine support on nonnegative integer offsets from discrete convexity. -/
theorem discreteConvex_affine_support {g : ℕ → ℝ}
    (hg : ∀ j, g (j+1)-g j ≤ g (j+2)-g (j+1)) (a j : ℕ) :
    g a+(j:ℝ)*(g (a+1)-g a) ≤ g (a+j) := by
  have hm : Monotone (fun k : ℕ => g (k+1)-g k) := monotone_nat_of_le_succ hg
  induction j with
  | zero => simp
  | succ j ih =>
    have hΔ := hm (show a ≤ a+j by omega)
    change g (a+1)-g a ≤ g (a+j+1)-g (a+j) at hΔ
    push_cast
    exact (show g a+((j:ℝ)+1)*(g (a+1)-g a) ≤ g (a+j+1) from by nlinarith only [ih,hΔ])

/-- A single Bernoulli draw is dominated by the Poisson of equal mean under
a finite-support discrete convex test, including tests evaluated at a fixed offset. -/
theorem bernoulli_le_poisson_of_discreteConvex {p : ℝ} (hp : 0 ≤ p)
    {g : ℕ → ℝ} (hg : ∀ j, g (j+1)-g j ≤ g (j+2)-g (j+1))
    {K : ℕ} (hK : ∀ ⦃j⦄, K ≤ j → g j=0) (a : ℕ) :
    (1-p)*g a+p*g (a+1) ≤ ∑' j : ℕ, poissonPoint j p*g (a+j) := by
  let A : ℕ → ℝ := fun j => poissonPoint j p*(g a+(j:ℝ)*(g (a+1)-g a))
  let B : ℕ → ℝ := fun j => poissonPoint j p*g (a+j)
  have hA : HasSum A ((1-p)*g a+p*g (a+1)) := by
    have hh := ((poissonPoint_hasSum p).mul_right (g a)).add
      ((poissonPoint_mean_hasSum p).mul_right (g (a+1)-g a))
    convert hh using 1
    · funext j
      dsimp [A]
      ring
    · ring
  have hB : Summable B := by
    apply summable_of_ne_finset_zero (s:=Finset.range K)
    intro j hj
    have h : K ≤ j := le_of_not_gt (fun hj' => hj (Finset.mem_range.2 hj'))
    unfold B
    rw [hK (show K ≤ a+j by omega),mul_zero]
  have H := Summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (discreteConvex_affine_support hg a j)
      (show 0 ≤ poissonPoint j p by unfold poissonPoint; positivity)) hA.summable hB
  rw [hA.tsum_eq] at H
  exact H

noncomputable def lowerCubicTest (q : ℝ) (j : ℕ) : ℝ := (max 0 (q-(j:ℝ)))^3

theorem lowerCubicTest_discreteConvex (q : ℝ) (j : ℕ) :
    lowerCubicTest q (j+1)-lowerCubicTest q j ≤
      lowerCubicTest q (j+2)-lowerCubicTest q (j+1) := by
  let a := max 0 (q-(j:ℝ))
  let b := max 0 (q-((j:ℝ)+1))
  let c := max 0 (q-((j:ℝ)+2))
  have ha : 0 ≤ a := le_max_left _ _
  have hb : 0 ≤ b := le_max_left _ _
  have hc : 0 ≤ c := le_max_left _ _
  have hab : q-(j:ℝ) ≤ a := le_max_right _ _
  have hcb : q-((j:ℝ)+2) ≤ c := le_max_right _ _
  have hb' : b ≤ (a+c)/2 := max_le (by positivity) (by linarith)
  have hh := pow_le_pow_left₀ hb hb' 3
  have hJ : 2*((a+c)/2)^3 ≤ a^3+c^3 := by
    nlinarith only [mul_nonneg (add_nonneg ha hc) (sq_nonneg (a-c))]
  unfold lowerCubicTest
  push_cast
  change b^3-a^3 ≤ c^3-b^3
  linarith only [hh,hJ]

theorem lowerCubicTest_eventually_zero (q : ℝ) (j : ℕ) (hj : ⌈q⌉₊ ≤ j) :
    lowerCubicTest q j = 0 := by
  have H : q ≤ (j:ℝ) := (Nat.le_ceil q).trans (by exact_mod_cast hj)
  simp [lowerCubicTest,max_eq_left (sub_nonpos.mpr H)]




end AgrawalIV1

namespace AgrawalIV1

open Real BigOperators

/-- Poisson convolution at a fixed total count, checked by the finite binomial expansion. -/
theorem poissonPoint_add (a b : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (poissonPoint k a*poissonPoint (n-k) b)) =
      poissonPoint n (a+b) := by
  unfold poissonPoint
  rw [show -(a+b)= -a + -b by ring,exp_add,add_pow,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have hc : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ) = (n.factorial:ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have h0 : (n.factorial:ℝ) ≠ 0 := by positivity
  have h1 : (k.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((n-k).factorial:ℝ) ≠ 0 := by positivity
  have hc1 : (n.choose k:ℝ)/(n.factorial:ℝ) =
      1/((k.factorial:ℝ)*((n-k).factorial:ℝ)) := by
    field_simp
    exact hc
  rw [show exp (-a)*exp (-b)*(a^k*b^(n-k)*(n.choose k:ℝ))/(n.factorial:ℝ) =
      exp (-a)*exp (-b)*(a^k*b^(n-k))*((n.choose k:ℝ)/(n.factorial:ℝ)) by ring,
    hc1]
  field_simp
  <;> ring

private theorem anchor_target_le_four_thirds :
    2/sqrt (3/4:ℝ)-1 ≤ 4/3 := by
  have h : (6/7:ℝ) ≤ sqrt (3/4) := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 6/7)]
    exact sqrt_le_sqrt (by norm_num)
  have h2 : 2/sqrt (3/4:ℝ) ≤ 7/3 := by
    apply (div_le_iff₀ (by positivity : 0 < sqrt (3/4:ℝ))).2
    linarith
  linarith

/-- Once IV.1 is checked at x=1/4, the small-tilt proof needs only the mean bound.
This avoids importing an unformalized reference for the anchor MGF estimate. -/
theorem small_tilt_of_mean_midpoint {ι : Type*} (S : Finset ι) {w Y : ι → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/8)
    (hw : ∀ k ∈ S, 0 ≤ w k) (hY : ∀ k ∈ S, 0 ≤ Y k)
    (hmass : ∑ k ∈ S, w k = 1)
    (hmean : ∑ k ∈ S, w k*Y k ≤ 87/100)
    (hanchor : ∑ k ∈ S, w k*exp (Y k/4) ≤ 2/sqrt (3/4)-1) :
    (∑ k ∈ S, w k*exp (x*Y k)) ≤ 2/sqrt (1-x)-1 :=
  small_tilt_of_mean_anchor S hx hx' hw hY hmass hmean (hanchor.trans anchor_target_le_four_thirds)




end AgrawalIV1

namespace AgrawalIV1

open Real BigOperators

noncomputable def poissonTest (K : ℕ) (p : ℝ) (g : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, (poissonPoint j p*g (a+j))

theorem poissonTest_eq_tsum {K : ℕ} {g : ℕ → ℝ} (hK : ∀ ⦃j⦄, K ≤ j → g j=0)
    (p : ℝ) (a : ℕ) :
    poissonTest K p g a = ∑' j : ℕ, poissonPoint j p*g (a+j) := by
  symm
  apply tsum_eq_sum
  intro j hj
  have h : K ≤ j := le_of_not_gt (fun hj' => hj (Finset.mem_range.2 hj'))
  rw [hK (show K ≤ a+j by omega),mul_zero]

/-- Exact Poisson addition on an arbitrary finite-support test. The
rectangular sum is grouped by the sum of its two count indices. -/
theorem poissonTest_compose {K : ℕ} {g : ℕ → ℝ} (hK : ∀ ⦃j⦄, K ≤ j → g j=0)
    (p q : ℝ) (a : ℕ) :
    poissonTest K p (poissonTest K q g) a = poissonTest K (p+q) g a := by
  let Z := Finset.range K ×ˢ Finset.range K
  let T := Z.filter (fun ij : ℕ × ℕ => ij.1+ij.2<K)
  let f : ℕ × ℕ → ℝ := fun ij => poissonPoint ij.1 p*poissonPoint ij.2 q*g (a+(ij.1+ij.2))
  have hrect : poissonTest K p (poissonTest K q g) a = ∑ ij ∈ Z, f ij := by
    unfold poissonTest
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    rw [Nat.add_assoc,mul_assoc]
  have htrim : (∑ ij ∈ T, f ij) = ∑ ij ∈ Z, f ij := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ij hiz hit
    have h : K ≤ ij.1+ij.2 := le_of_not_gt (fun h => hit (Finset.mem_filter.2 ⟨hiz,h⟩))
    dsimp only [f]
    rw [hK (show K ≤ a+(ij.1+ij.2) by omega),mul_zero]
  have hgroup := Finset.sum_fiberwise_of_maps_to (s:=T) (t:=Finset.range K)
    (g:=fun ij : ℕ × ℕ => ij.1+ij.2)
    (fun ij hij => Finset.mem_range.2 ((Finset.mem_filter.1 hij).2)) f
  rw [hrect,← htrim,← hgroup]
  unfold poissonTest
  apply Finset.sum_congr rfl
  intro k hk
  have hkK := Finset.mem_range.1 hk
  have hfiber : (∑ i ∈ Finset.range (k+1), (poissonPoint i p*poissonPoint (k-i) q*g (a+k))) =
      ∑ ij ∈ T.filter (fun ij : ℕ × ℕ => ij.1+ij.2=k), f ij := by
    apply Finset.sum_bij (fun i _ => (i,k-i))
    · intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      have hEq : i+(k-i)=k := by omega
      refine Finset.mem_filter.2 ⟨?_,hEq⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega),Finset.mem_range.2 (by omega)⟩,by simpa only [hEq]⟩
    · intro i _ j _ hij
      exact congrArg Prod.fst hij
    · intro ij hij
      have hi := (Finset.mem_filter.1 hij).2
      refine ⟨ij.1,Finset.mem_range.2 (by omega),Prod.ext rfl (by dsimp; omega)⟩
    · intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      have he : i+(k-i)=k := by omega
      simp only [f,he]
  rw [← hfiber,← Finset.sum_mul,poissonPoint_add]



end AgrawalIV1

namespace AgrawalIV1

open Real BigOperators

noncomputable def bernStep (p : ℝ) (g : ℕ → ℝ) (a : ℕ) : ℝ :=
  (1-p)*g a+p*g (a+1)

noncomputable def bernRepeat (p : ℝ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | n+1 => bernStep p (bernRepeat p g n)

private theorem bernRepeat_convex_support {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {K : ℕ} {g : ℕ → ℝ} (hK : ∀ ⦃j⦄, K ≤ j → g j=0)
    (hg : ∀ j, g (j+1)-g j ≤ g (j+2)-g (j+1)) (n : ℕ) :
    (∀ j, bernRepeat p g n (j+1)-bernRepeat p g n j ≤
      bernRepeat p g n (j+2)-bernRepeat p g n (j+1)) ∧
      (∀ j ≥ K, bernRepeat p g n j=0) := by
  induction n with
  | zero => exact ⟨hg,fun _ hj => hK hj⟩
  | succ n ih =>
    constructor
    · intro j
      simp only [bernRepeat,bernStep]
      have h1 := mul_le_mul_of_nonneg_left (ih.1 j) (sub_nonneg.mpr hp')
      have h2 := mul_le_mul_of_nonneg_left (ih.1 (j+1)) hp
      nlinarith only [h1,h2]
    · intro j hj
      simp only [bernRepeat,bernStep,ih.2 j hj,ih.2 (j+1) (by omega),mul_zero,add_zero]

private theorem poissonTest_zero {K : ℕ} {g : ℕ → ℝ} (hK : ∀ ⦃j⦄, K ≤ j → g j=0) (a : ℕ) :
    poissonTest K 0 g a = g a := by
  rw [poissonTest_eq_tsum hK,tsum_eq_single 0]
  · norm_num [poissonPoint]
  · intro j hj
    simp only [poissonPoint,neg_zero,exp_zero,zero_pow hj,one_mul,zero_div,zero_mul]

/-- Iterating the discrete convex comparison replaces all Bernoulli
draws by one Poisson mean, on every finite-support discrete convex test. -/
theorem bernRepeat_le_poisson {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {K : ℕ} {g : ℕ → ℝ} (hK : ∀ ⦃j⦄, K ≤ j → g j=0)
    (hg : ∀ j, g (j+1)-g j ≤ g (j+2)-g (j+1)) (n a : ℕ) :
    bernRepeat p g n a ≤ poissonTest K ((n:ℝ)*p) g a := by
  induction n generalizing a with
  | zero =>
    simpa [bernRepeat,poissonTest_zero hK]
  | succ n ih =>
    have h := bernRepeat_convex_support hp hp' hK hg n
    have hs := bernoulli_le_poisson_of_discreteConvex hp h.1 (fun _ hj => h.2 _ hj) a
    rw [← poissonTest_eq_tsum (fun _ hj => h.2 _ hj)] at hs
    calc
      _ ≤ poissonTest K p (bernRepeat p g n) a := hs
      _ ≤ poissonTest K p (poissonTest K ((n:ℝ)*p) g) a := by
        unfold poissonTest
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (ih (a+j)) (by unfold poissonPoint; positivity)
      _ = _ := by
        rw [poissonTest_compose hK]
        congr 2
        push_cast
        ring


end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

noncomputable def binomialProb (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k:ℝ)*p^k*(1-p)^(n-k)

private theorem binomialProb_eq_countMass {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    binomialProb n p k = countMass n p k := by
  unfold binomialProb countMass binMass
  rw [Nat.add_sub_of_le hk]

private theorem binomialProb_zero (p : ℝ) (n : ℕ) :
    binomialProb (n+1) p 0 = (1-p)*binomialProb n p 0 := by
  simp [binomialProb,pow_succ,mul_comm]

private theorem binomialProb_succ (p : ℝ) {n k : ℕ} (hk : k ≤ n) :
    binomialProb (n+1) p (k+1) =
      (1-p)*binomialProb n p (k+1)+p*binomialProb n p k := by
  rcases eq_or_lt_of_le hk with he | hk'
  · subst k
    have hz : n.choose (n+1)=0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
    simp [binomialProb,hz,pow_succ,mul_comm]
  · unfold binomialProb
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add,
      show n-k=(n-(k+1))+1 by omega, pow_succ p, pow_succ (1-p)]
    ring

/-- Derive the actual count law of the Bernoulli operator from Pascal's recurrence. -/
theorem bernRepeat_eq_binomial_counts (p : ℝ) (g : ℕ → ℝ) (n a : ℕ) :
    bernRepeat p g n a = ∑ k ∈ Finset.range (n+1), (countMass n p k*g (a+k)) := by
  have H (n a : ℕ) :
      bernRepeat p g n a = ∑ k ∈ Finset.range (n+1), (binomialProb n p k*g (a+k)) := by
    induction n generalizing a with
    | zero => simp [bernRepeat,binomialProb]
    | succ n ih =>
      simp only [bernRepeat,bernStep,ih]
      rw [Finset.sum_range_succ' (fun k => binomialProb (n+1) p k*g (a+k)) (n+1)]
      simp only [binomialProb_zero]
      have hstep : (∑ k ∈ Finset.range (n+1), (binomialProb (n+1) p (k+1)*g (a+(k+1)))) =
          (1-p)*(∑ k ∈ Finset.range (n+1), (binomialProb n p (k+1)*g (a+(k+1))))+
          p*(∑ k ∈ Finset.range (n+1), (binomialProb n p k*g (a+1+k))) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [binomialProb_succ p (Nat.le_of_lt_succ (Finset.mem_range.1 hk)),
          show a+1+k=a+(k+1) by omega]
        ring
      rw [hstep]
      have hz : binomialProb n p (n+1)=0 := by
        unfold binomialProb
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),Nat.cast_zero,zero_mul,zero_mul]
      have he : (∑ k ∈ Finset.range (n+1), (binomialProb n p (k+1)*g (a+(k+1)))) +
          binomialProb n p 0*g a =
          ∑ k ∈ Finset.range (n+1), (binomialProb n p k*g (a+k)) := by
        rw [Finset.sum_range_succ,hz,zero_mul,add_zero]
        rw [Finset.sum_range_succ']
        simp [Nat.add_zero,add_comm,Nat.add_comm]
      rw [show a+0=a by omega]
      rw [← he]
      ring
  rw [H]
  apply Finset.sum_congr rfl
  intro k hk
  rw [binomialProb_eq_countMass (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) p]

/-- The finite binomial centered second moment. -/
theorem binomial_count_variance (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*((k:ℝ)-(n:ℝ)*p)^2)) =
      (n:ℝ)*p*(1-p) := by
  have H (n a : ℕ) (q : ℝ) : bernRepeat p (fun k : ℕ => ((k:ℝ)-q)^2) n a =
      ((a:ℝ)+(n:ℝ)*p-q)^2+(n:ℝ)*p*(1-p) := by
    induction n generalizing a with
    | zero => simp [bernRepeat]
    | succ n ih => simp only [bernRepeat,bernStep,ih,Nat.cast_succ]; push_cast; ring
  have h := H n 0 ((n:ℝ)*p)
  rw [bernRepeat_eq_binomial_counts] at h
  simpa using h

/-- Binomial lower cubic inherits the sharp Poisson cap. -/
theorem binomial_count_cubic_le {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) (hp' : p ≤ 1) :
    let q := (n:ℝ)*p
    (∑ k ∈ Finset.range (n+1), (countMass n p k*(max 0 (q-(k:ℝ)))^3))/q^2 ≤ 37/100 := by
  let q := (n:ℝ)*p
  have hqr : 0 < q := mul_pos (by exact_mod_cast hn) hp
  have hK : ∀ ⦃j⦄, ⌈q⌉₊ ≤ j → lowerCubicTest q j=0 := fun _ hj =>
    lowerCubicTest_eventually_zero q _ hj
  have H := bernRepeat_le_poisson hp.le hp' hK (lowerCubicTest_discreteConvex q) n 0
  rw [bernRepeat_eq_binomial_counts,poissonTest_eq_tsum hK] at H
  simp only [Nat.zero_add,lowerCubicTest] at H
  exact (div_le_div_of_nonneg_right H (sq_nonneg q)).trans
    ((poisson_lower_cubic_sharp hqr).trans exp_neg_one_le_cubic_cap)




end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

private theorem entropyAtom_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ entropyAtom z := by
  rcases eq_or_lt_of_le hz with hzero | h
  · rw [← hzero]
    norm_num [entropyAtom]
  have hlog := log_le_sub_one_of_pos (inv_pos.2 h)
  rw [Real.log_inv] at hlog
  have HH := mul_le_mul_of_nonneg_left hlog hz
  rw [mul_sub,mul_inv_cancel₀ h.ne',mul_one] at HH
  unfold entropyAtom
  nlinarith only [HH]

private theorem entropyAtom_scaled_le {q k : ℝ} (hq : 0 < q) (hk : 0 ≤ k) :
    q*entropyAtom (k/q) ≤ (k-q)^2/(2*q)+(max 0 (q-k))^3/(2*q^2) := by
  apply (mul_le_mul_of_nonneg_left (entropyAtom_le_quadratic_cubic (div_nonneg hk hq.le))
    hq.le).trans_eq
  have he : max 0 (1-k/q) = (max 0 (q-k))/q := by
    rcases le_total k q with h | h
    · have H : 0 ≤ 1-k/q := sub_nonneg.2 ((div_le_one hq).2 h)
      rw [max_eq_right H,max_eq_right (sub_nonneg.2 h)]
      field_simp
    · have H : 1 ≤ k/q := (le_div_iff₀ hq).2 (by linarith)
      rw [max_eq_left (sub_nonpos.2 H),max_eq_left (sub_nonpos.2 h),zero_div]
  rw [he]
  field_simp [hq.ne']
  <;> ring

private theorem count_mean_entropy_atom_le {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) (hp' : p ≤ 1) :
    let q := (n:ℝ)*p
    (∑ k ∈ Finset.range (n+1), (countMass n p k*(q*entropyAtom ((k:ℝ)/q)))) ≤
      (1-p)/2+37/200 := by
  let q := (n:ℝ)*p
  have hq : 0 < q := mul_pos (by exact_mod_cast hn) hp
  change (∑ k ∈ Finset.range (n+1), (countMass n p k*(q*entropyAtom ((k:ℝ)/q)))) ≤ _
  have H := Finset.sum_le_sum (s:=Finset.range (n+1))
    (fun k _ => mul_le_mul_of_nonneg_left (entropyAtom_scaled_le hq (Nat.cast_nonneg k))
      (countMass_nonneg n k hp.le hp'))
  simp_rw [mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div] at H
  have hV : (∑ k ∈ Finset.range (n+1), (countMass n p k*((k:ℝ)-q)^2)) / (2*q) = (1-p)/2 := by
    rw [binomial_count_variance]
    change q*(1-p)/(2*q)=(1-p)/2
    field_simp
  have hK := binomial_count_cubic_le hn hp hp'
  change (∑ k ∈ Finset.range (n+1), (countMass n p k*(max 0 (q-(k:ℝ)))^3))/q^2 ≤ 37/100 at hK
  have hK' : (∑ k ∈ Finset.range (n+1), (countMass n p k*(max 0 (q-(k:ℝ)))^3))/(2*q^2) ≤ 37/200 := by
    rw [show 2*q^2=q^2*2 by ring,← div_div]
    linarith only [hK]
  rw [hV] at H
  exact H.trans (add_le_add_right hK' _)

private theorem countKL_entropy_atoms {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1)
    (k : ℕ) :
    let N : ℝ := n
    let q := N*p
    let r := N*(1-p)
    N*bernKL ((k:ℝ)/N) p = q*entropyAtom ((k:ℝ)/q)+r*entropyAtom ((N-(k:ℝ))/r) := by
  let N : ℝ := n
  let q := N*p
  let r := N*(1-p)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hq : 0 < q := mul_pos hN hp
  have hr : 0 < r := mul_pos hN (sub_pos.mpr hp1)
  have h1 : ((k:ℝ)/N)/p=(k:ℝ)/q := by dsimp [q]; rw [div_div]
  have h2 : (1-(k:ℝ)/N)/(1-p)=(N-(k:ℝ))/r := by
    dsimp [r]
    field_simp [hN.ne', (sub_pos.mpr hp1).ne']
  have hq0 : q*((k:ℝ)/q) = (k:ℝ) := by field_simp
  have hr0 : r*((N-(k:ℝ))/r) = N-(k:ℝ) := by field_simp
  have hNk : N*((k:ℝ)/N)=(k:ℝ) := by field_simp
  have hNl : N*(1-(k:ℝ)/N)=N-(k:ℝ) := by linarith [hNk]
  change N*bernKL ((k:ℝ)/N) p = q*entropyAtom ((k:ℝ)/q)+r*entropyAtom ((N-(k:ℝ))/r)
  have e1 : q*entropyAtom ((k:ℝ)/q) = (k:ℝ)*log ((k:ℝ)/q)-(k:ℝ)+q := by
    unfold entropyAtom
    rw [mul_add,mul_sub,←mul_assoc,hq0,mul_one]
  have e2 : r*entropyAtom ((N-(k:ℝ))/r) = (N-(k:ℝ))*log ((N-(k:ℝ))/r)-(N-(k:ℝ))+r := by
    unfold entropyAtom
    rw [mul_add,mul_sub,←mul_assoc,hr0,mul_one]
  rw [e1,e2]
  unfold bernKL
  rw [h1,h2,mul_add,←mul_assoc,hNk,←mul_assoc,hNl]
  have hS : q+r=N := by dsimp [q,r]; ring
  linarith only [hS]

/-- Uniform mean bound for the literal binomial KL deviance. -/
theorem binomial_mean_KL_le {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))) ≤ 87/100 := by
  let q := (n:ℝ)*p
  let r := (n:ℝ)*(1-p)
  have Hq := count_mean_entropy_atom_le hn hp hp1.le
  have Hr := count_mean_entropy_atom_le hn (sub_pos.mpr hp1) (show 1-p ≤ 1 by linarith)
  have hr : (∑ k ∈ Finset.range (n+1), (countMass n p k*(r*entropyAtom (((n:ℝ)-(k:ℝ))/r)))) ≤
      p/2+37/200 := by
    have hr1 : (∑ k ∈ Finset.range (n+1), (countMass n p k*(r*entropyAtom (((n:ℝ)-(k:ℝ))/r)))) =
        ∑ k ∈ Finset.range (n+1), (countMass n (1-p) k*(r*entropyAtom ((k:ℝ)/r))) := by
      rw [← Finset.sum_range_reflect (fun k => countMass n (1-p) k*(r*entropyAtom ((k:ℝ)/r)))]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      rw [Nat.add_sub_cancel,countMass_reflect hk',Nat.cast_sub hk']
    rw [hr1]
    exact Hr.trans_eq (by ring)
  simp_rw [countKL_entropy_atoms hn hp hp1,mul_add,Finset.sum_add_distrib]
  linarith only [Hq,hr]

/-- Complete small-tilt reduction to the single stronger anchor at x=1/4.
No moment or distributional comparison is left as a hypothesis. -/
theorem agrawal_IV1_small_from_midpoint {n : ℕ} {p x : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) (hx' : x ≤ 1/8)
    (hmid : (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)/4))) ≤ 2/sqrt (3/4)-1) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)))) ≤ 2/sqrt (1-x)-1 := by
  apply small_tilt_of_mean_midpoint (Finset.range (n+1)) hx hx'
  · exact fun k _ => countMass_nonneg n k hp.le hp1.le
  · intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have hkN : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hkn
    have hN : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : 0 ≤ (k:ℝ)/((n:ℝ)*p) := by positivity
    have h2 : 0 ≤ ((n:ℝ)-(k:ℝ))/((n:ℝ)*(1-p)) :=
      div_nonneg (sub_nonneg.2 hkN) (mul_nonneg hN.le (sub_nonneg.2 hp1.le))
    rw [countKL_entropy_atoms hn hp hp1]
    exact add_nonneg (mul_nonneg (by positivity) (entropyAtom_nonneg h1))
      (mul_nonneg (by positivity) (entropyAtom_nonneg h2))
  · exact countMass_sum n p
  · exact binomial_mean_KL_le hn hp hp1
  · exact hmid



end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

/-- The deterministic endpoints are exactly one at every tilt. -/
theorem binomial_mgf_deterministic {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p=0 ∨ p=1) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)))) = 1 := by
  rcases hp with rfl | rfl
  · rw [Finset.sum_eq_single 0]
    · simp [countMass,binMass,bernKL]
    · intro k _ hk
      simp [countMass,binMass,zero_pow hk]
    · intro h
      exact False.elim (h (Finset.mem_range.2 (by omega)))
  · rw [Finset.sum_eq_single n]
    · have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [countMass,binMass,bernKL,hN]
    · intro k hk hkn
      have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hkn
      have hn0 : n-k ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
      simp [countMass,binMass,zero_pow hn0]
    · intro h
      exact False.elim (h (Finset.mem_range.2 (by omega)))

theorem agrawal_IV1_deterministic {n : ℕ} (hn : 0 < n) {p x : ℝ} (hp : p=0 ∨ p=1)
    (hx : 0 ≤ x) (hx' : x < 1) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)))) ≤ 2/sqrt (1-x)-1 := by
  rw [binomial_mgf_deterministic hn hp]
  have hs : 0 < sqrt (1-x) := sqrt_pos.2 (by linarith)
  have h : sqrt (1-x) ≤ 1 := by
    simpa only [sqrt_one] using sqrt_le_sqrt (show 1-x ≤ (1:ℝ) by linarith)
  have h2 : (2:ℝ) ≤ 2/sqrt (1-x) := (le_div_iff₀ hs).2 (by linarith)
  linarith


end AgrawalIV1

namespace AgrawalIV1
open Real BinomialAngularKL BigOperators

/-- The high-variance two-sided conjecture through tilt 5/6, including
zero and the small-tilt interval. The normal theorem supplies its own anchor. -/
theorem agrawal_IV1_normal_through_five_sixths {n : ℕ} {p x : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) (hx' : x ≤ 5/6)
    (hσ : 20 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)))) ≤ 2/sqrt (1-x)-1 := by
  by_cases h : x ≤ 1/8
  · apply agrawal_IV1_small_from_midpoint hn hp hp1 hx h
    have H := agrawal_IV1_normal (x:=1/4) hp.le hp1.le (by norm_num) (by norm_num) hσ
    have he (v : ℝ) : (1/4:ℝ)*v=v/4 := by ring
    simpa only [he,show (1-1/4:ℝ)=3/4 by norm_num] using H
  · exact agrawal_IV1_normal hp.le hp1.le (le_of_not_ge h) hx' hσ



end AgrawalIV1


namespace AgrawalIV1
open Real Set
open scoped BigOperators

private theorem normalGauss_even (b y : ℝ) : normalGauss b (-y)=normalGauss b y := by
  unfold normalGauss
  rw [neg_sq]

private theorem normalGauss_centered_sum (b h : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n+1), normalGauss b (-(n:ℝ)*h+(i:ℝ)*h)) =
      2*(∑ i ∈ Finset.range (n+1), normalGauss b ((i:ℝ)*h))-1 := by
  let g (j : ℕ) := normalGauss b ((j:ℝ)*h)
  let F (j : ℕ) := normalGauss b (-(n:ℝ)*h+(j:ℝ)*h)
  change (∑ i ∈ Finset.range (2*n+1), F i) = 2*(∑ i ∈ Finset.range (n+1), g i)-1
  have hL : (∑ i ∈ Finset.range n, F i) = ∑ j ∈ Finset.range n, g (j+1) := by
    rw [← Finset.sum_range_reflect F n]
    apply Finset.sum_congr rfl
    intro i hi
    have hin := Finset.mem_range.mp hi
    unfold F g
    have he : -(n:ℝ)*h+(↑(n-1-i:ℕ):ℝ)*h = -(((i:ℝ)+1)*h) := by
      rw [Nat.cast_sub (show i≤n-1 by omega),Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
      ring
    rw [he,normalGauss_even,Nat.cast_succ]
  have hR : (∑ i ∈ Finset.range (n+1), F (n+i)) = ∑ i ∈ Finset.range (n+1), g i := by
    apply Finset.sum_congr rfl
    intro i _
    unfold F g
    rw [Nat.cast_add]
    congr 1
    ring
  have hG0 : g 0=1 := by simp [g,normalGauss]
  have hG := Finset.sum_range_succ' g n
  rw [hG0] at hG
  rw [show 2*n+1=n+(n+1) by omega,Finset.sum_range_add,hL,hR]
  linarith

theorem normalGauss_half_regular {b h : ℝ} {n : ℕ} (hb : 0<b) (hh : 0≤h) :
    (sqrt b*h/sqrt (2*π))*(∑ i ∈ Finset.range (n+1), normalGauss b ((i:ℝ)*h))
      ≤ 1/2 + b*h^2/10 + (sqrt b*h/sqrt (2*π))/2 := by
  have H := gaussian_midpoint_grid_normalized (n:=2*n+1) (a:=-(n:ℝ)*h-h/2) hb hh
  simp_rw [show ∀ i : ℕ, -(n:ℝ)*h-h/2+(i:ℝ)*h+h/2=-(n:ℝ)*h+(i:ℝ)*h by intro; ring] at H
  rw [normalGauss_centered_sum] at H
  let z := sqrt b*h/sqrt (2*π)
  let X := ∑ i ∈ Finset.range (n+1), normalGauss b ((i:ℝ)*h)
  have he : sqrt b*(h*(2*X-1))/sqrt (2*π)=2*(z*X)-z := by unfold z; ring
  change sqrt b*(h*(2*X-1))/sqrt (2*π)≤_ at H
  rw [he] at H
  change z*X≤_
  linarith only [H]


end AgrawalIV1


namespace AgrawalIV1
open Real Set
open scoped BigOperators

theorem normalGauss_shifted_positive {b h a : ℝ} {n : ℕ} (hb : 0<b) (hh : 0 ≤ h) :
    (sqrt b*h/sqrt (2*π))*
      (∑ i  ∈  (Finset.range (n+1)).filter (fun i : ℕ => 0 ≤ a+(i:ℝ)*h),
        normalGauss b (a+(i:ℝ)*h))  ≤ 
      1/2 + b*h^2/10 + (sqrt b*h/sqrt (2*π))/2 := by
  classical
  let S := (Finset.range (n+1)).filter (fun i : ℕ => 0 ≤ a+(i:ℝ)*h)
  let g (i : ℕ) := normalGauss b ((i:ℝ)*h)
  let D := sqrt b*h/sqrt (2*π)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG (i : ℕ) : 0 ≤ g i := exp_nonneg _
  change D*(∑ i  ∈  S, normalGauss b (a+(i:ℝ)*h))  ≤  1/2+b*h^2/10+D/2
  refine le_trans ?_ (normalGauss_half_regular (n:=n) hb hh)
  apply mul_le_mul_of_nonneg_left _ hD
  change _  ≤  ∑ i  ∈  Finset.range (n+1), g i
  by_cases hs : S.Nonempty
  · let j := S.min' hs
    have hj : j ∈ S := Finset.min'_mem S hs
    have hAj : 0 ≤ a+(j:ℝ)*h := (Finset.mem_filter.1 hj).2
    have hJ (i : ℕ) (hi : i ∈ S) : j ≤ i := Finset.min'_le S i hi
    calc
      _  ≤  ∑ i  ∈  S, g (i-j) := by
        apply Finset.sum_le_sum
        intro i hi
        have hn : ((i-j:ℕ):ℝ)=(i:ℝ)-j := Nat.cast_sub (hJ i hi)
        have hg0 : 0 ≤ ((i-j:ℕ):ℝ)*h := by positivity
        have he : ((i-j:ℕ):ℝ)*h  ≤  a+(i:ℝ)*h := by rw [hn]; linarith
        unfold g normalGauss
        apply exp_le_exp.mpr
        have ht := pow_le_pow_left₀ hg0 he 2
        have hneg := mul_le_mul_of_nonpos_left ht (show -b ≤ 0 by linarith)
        linarith only [hneg]
      _ = ∑ t  ∈  S.image (fun i => i-j), g t := by
        rw [Finset.sum_image]
        intro i hi k hk h
        change i-j=k-j at h
        have e₁ := hJ i hi
        have e₂ := hJ k hk
        omega
      _  ≤  _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hG k)
        intro t ht
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 ht
        have hIn : i < n+1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        exact Finset.mem_range.2 (lt_of_le_of_lt (Nat.sub_le _ _) hIn)
  · have hEmpty : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [hEmpty,Finset.sum_empty]
    exact Finset.sum_nonneg (fun i _ => hG i)


end AgrawalIV1


namespace AgrawalIV1
open Real Set
open scoped BigOperators

theorem normalGauss_shifted_negative {b h a : ℝ} {n : ℕ} (hb : 0<b) (hh : 0≤h) :
    (sqrt b*h/sqrt (2*π))*
      (∑ i ∈ (Finset.range (n+1)).filter (fun i : ℕ => a+(i:ℝ)*h≤0),
        normalGauss b (a+(i:ℝ)*h)) ≤
      1/2 + b*h^2/10 + (sqrt b*h/sqrt (2*π))/2 := by
  classical
  let a' := -a-(n:ℝ)*h
  let g (i : ℕ) := if 0≤a'+(i:ℝ)*h then normalGauss b (a'+(i:ℝ)*h) else 0
  have hG :
      (∑ i ∈ (Finset.range (n+1)).filter (fun i : ℕ => a+(i:ℝ)*h≤0),
        normalGauss b (a+(i:ℝ)*h)) = ∑ i ∈ Finset.range (n+1), g i := by
    rw [Finset.sum_filter, ← Finset.sum_range_reflect g (n+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hI : i≤n := by have := Finset.mem_range.1 hi; omega
    have hsub : n+1-1-i=n-i := by omega
    rw [show n+1-1-i=n-i by omega]
    unfold g
    have he : a'+((n-i:ℕ):ℝ)*h = -(a+(i:ℝ)*h) := by
      dsimp [a']; rw [Nat.cast_sub hI]; ring
    rw [he,normalGauss_even]
    simp only [neg_nonneg]
  rw [hG]
  have h := normalGauss_shifted_positive (n:=n) (a:=a') hb hh
  rw [Finset.sum_filter] at h
  exact h


end AgrawalIV1

