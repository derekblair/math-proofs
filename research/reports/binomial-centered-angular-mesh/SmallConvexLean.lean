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

#print axioms bernoulli_le_poisson_of_discreteConvex
#print axioms lowerCubicTest_discreteConvex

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

#print axioms poissonPoint_add
#print axioms small_tilt_of_mean_midpoint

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

#print axioms poissonTest_compose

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

#print axioms bernRepeat_le_poisson
end AgrawalIV1
