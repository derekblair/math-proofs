import Mathlib

namespace BinomialAngularKL

open Real

noncomputable def binMass (p : ℝ) (k l : ℕ) : ℝ :=
  ((k+l).choose k : ℝ)*p^k*(1-p)^l

noncomputable def bernKL (q p : ℝ) : ℝ :=
  q*log (q/p)+(1-q)*log ((1-q)/(1-p))

private theorem exp_nat_log_of_pos_or_zero (r : ℝ) (k : ℕ) (h : k=0 ∨ 0<r) :
    exp ((k:ℝ)*log r) = r^k := by
  rcases h with rfl | hr
  · simp
  · rw [← log_pow, exp_log (pow_pos hr _)]

/-- Exact tilt from a binomial likelihood at p to its self-mode likelihood
at the observed frequency q=k/(k+l), including either endpoint count. -/
theorem binomial_tilt (p x : ℝ) (k l : ℕ) (hp : 0 < p) (hp' : p < 1)
    (hn : 0 < k+l) :
    let n : ℝ := (k:ℝ)+l
    let q : ℝ := (k:ℝ)/n
    binMass p k l * exp (x*n*bernKL q p) =
      binMass q k l * exp (-(1-x)*n*bernKL q p) := by
  let n : ℝ := (k:ℝ)+l
  let q : ℝ := (k:ℝ)/n
  have hnp : 0<n := by dsimp [n]; exact_mod_cast hn
  have hq : n*q=k := by dsimp [q]; field_simp [hnp.ne']
  have hq' : n*(1-q)=l := by dsimp [n] at *; linarith
  have hq0 : k=0 ∨ 0<q/p := by
    by_cases hk : k=0
    · exact Or.inl hk
    · exact Or.inr (div_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hnp) hp)
  have hq1 : l=0 ∨ 0<(1-q)/(1-p) := by
    by_cases hl : l=0
    · exact Or.inl hl
    · refine Or.inr (div_pos ?_ (sub_pos.mpr hp'))
      exact (mul_pos_iff_of_pos_left hnp).1 (hq' ▸ (by exact_mod_cast Nat.pos_of_ne_zero hl))
  have hprod : binMass p k l * exp (n*bernKL q p) = binMass q k l := by
    have hsplit : n*bernKL q p = (k:ℝ)*log (q/p)+(l:ℝ)*log ((1-q)/(1-p)) := by
      unfold bernKL
      rw [mul_add,←mul_assoc, hq,←mul_assoc, hq']
    rw [hsplit, exp_add, exp_nat_log_of_pos_or_zero _ _ hq0,
      exp_nat_log_of_pos_or_zero _ _ hq1]
    unfold binMass
    simp only [div_pow]
    field_simp [hp.ne', (sub_pos.mpr hp').ne']
  change binMass p k l * exp (x*n*bernKL q p) =
      binMass q k l * exp (-(1-x)*n*bernKL q p)
  rw [show x*n*bernKL q p = n*bernKL q p + (-(1-x)*n*bernKL q p) by ring,
    exp_add, ←mul_assoc, hprod]


end BinomialAngularKL


namespace BinomialAngularKL

open Real BigOperators
noncomputable def countMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := binMass p k (n-k)

theorem countMass_nonneg (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ countMass n p k := by
  unfold countMass binMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp₁) _)

theorem countMass_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n+1), countMass n p k = 1 := by
  have hs := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring, one_pow] at hs
  calc
    _ = ∑ k ∈ Finset.range (n+1), p^k*(1-p)^(n-k)*(n.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold countMass binMass
      rw [Nat.add_sub_of_le hkn]
      ring
    _ = 1 := hs.symm

private theorem ratio_positive_powers {A B : ℝ} (hA : 0 ≤ A) (hA₁ : A ≤ 1)
    (hB : 1 ≤ B) {n j k : ℕ} (hjk : j ≤ k) :
    A^k * B^(n-k) ≤ A^j * B^(n-j) := by
  have ha : A^k ≤ A^j := pow_le_pow_of_le_one hA hA₁ hjk
  have hb : B^(n-k) ≤ B^(n-j) := pow_le_pow_right₀ hB (Nat.sub_le_sub_left hjk n)
  exact mul_le_mul ha hb (pow_nonneg (by linarith) _) (pow_nonneg hA _)

private theorem countMass_change (n k : ℕ) {p q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) :
    countMass n p k =
      countMass n q k * ((p/q)^k * ((1-p)/(1-q))^(n-k)) := by
  unfold countMass binMass
  simp only [div_pow]
  field_simp [(pow_pos hq k).ne', (pow_pos (sub_pos.mpr hq₁) (n-k)).ne']

/-- Exact count-level change of measure for an upper-tail threshold strictly
inside the sample range. The threshold intensity is j/n, not a fitted
parameter supplied as a premise. -/
theorem binomial_upper_count_tail {n j : ℕ} {p : ℝ}
    (hj : 0 < j) (hjn : j < n) (hp : 0 < p) (hfit : p ≤ (j:ℝ)/(n:ℝ)) :
    ∑ k ∈ (Finset.range (n+1)).filter (fun k ↦ j ≤ k), countMass n p k ≤
      exp (-(n:ℝ)*bernKL ((j:ℝ)/(n:ℝ)) p) := by
  let q : ℝ := (j:ℝ)/(n:ℝ)
  have hn : 0 < n := hj.trans hjn
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hjr : 0 < (j:ℝ) := by exact_mod_cast hj
  have hjnr : (j:ℝ) < n := by exact_mod_cast hjn
  have hq : 0 < q := div_pos hjr hnr
  have hq₁ : q < 1 := (div_lt_one hnr).2 hjnr
  have hp₁ : p < 1 := hfit.trans_lt hq₁
  let R := (p/q)^j * ((1-p)/(1-q))^(n-j)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hratio : R = exp (-(n:ℝ)*bernKL q p) := by
    have hnat : j+(n-j)=n := Nat.add_sub_of_le hjn.le
    have hcast : (j:ℝ)+(↑(n-j):ℝ)=(n:ℝ) := by exact_mod_cast hnat
    have t := binomial_tilt p 0 j (n-j) hp hp₁ (by rwa [hnat])
    dsimp only at t
    rw [hcast] at t
    change countMass n p j * exp (0*(n:ℝ)*bernKL q p) =
      countMass n q j * exp (-(1-0)*(n:ℝ)*bernKL q p) at t
    simp only [zero_mul, exp_zero, mul_one, sub_zero, neg_mul, one_mul] at t
    have he := countMass_change n j (p:=p) hq hq₁
    change countMass n p j = countMass n q j * R at he
    have hm : 0 < countMass n q j := by
      unfold countMass binMass
      have hf : (j+(n-j)).choose j > 0 := Nat.choose_pos (by omega)
      have hc : (0:ℝ)<((j+(n-j)).choose j : ℝ) := by exact_mod_cast hf
      exact mul_pos (mul_pos hc (pow_pos hq _)) (pow_pos (sub_pos.mpr hq₁) _)
    rw [he] at t
    exact mul_left_cancel₀ hm.ne' (by simpa only [neg_mul] using t)
  have hA : 0 ≤ p/q := div_nonneg hp.le hq.le
  have hA₁ : p/q ≤ 1 := (div_le_one hq).2 hfit
  have hB : 1 ≤ (1-p)/(1-q) := (one_le_div (sub_pos.mpr hq₁)).2 (by linarith)
  calc
    _ ≤ ∑ k ∈ (Finset.range (n+1)).filter (fun k ↦ j ≤ k), countMass n q k * R := by
      apply Finset.sum_le_sum
      intro k hk
      rw [countMass_change n k hq hq₁]
      exact mul_le_mul_of_nonneg_left
        (ratio_positive_powers hA hA₁ hB (Finset.mem_filter.mp hk).2)
        (countMass_nonneg n k hq.le hq₁.le)
    _ ≤ ∑ k ∈ Finset.range (n+1), countMass n q k * R := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k _ _ ↦ mul_nonneg (countMass_nonneg n k hq.le hq₁.le) hR)
    _ = _ := by rw [← Finset.sum_mul, countMass_sum, one_mul, hratio]




/-- Upper-tail Chernoff bound at every positive count threshold, including
the all-success endpoint. -/
theorem binomial_upper_count_tail_closed {n j : ℕ} {p : ℝ}
    (hj : 0 < j) (hjn : j ≤ n) (hp : 0 < p)
    (hfit : p ≤ (j:ℝ)/(n:ℝ)) :
    ∑ k ∈ (Finset.range (n+1)).filter (fun k ↦ j ≤ k), countMass n p k ≤
      exp (-(n:ℝ)*bernKL ((j:ℝ)/(n:ℝ)) p) := by
  rcases hjn.lt_or_eq with h | h
  · exact binomial_upper_count_tail hj h hp hfit
  subst j
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hset : (Finset.range (n+1)).filter (fun k ↦ n ≤ k) = {n} := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    omega
  rw [hset,Finset.sum_singleton,div_self hnr]
  have hd : bernKL 1 p = -log p := by
    simp [bernKL, one_div, Real.log_inv]
  rw [hd, show -(n:ℝ)*(-log p)=(n:ℝ)*log p by ring, ← Real.log_pow,
    exp_log (pow_pos hp _)]
  simp [countMass,binMass]

/-- The upper-deviation portion of the binary likelihood-ratio tail:
a discrete threshold witness gives the exact Chernoff exponent. -/
theorem binomial_upper_deviance_tail {n : ℕ} {p t : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ ↦
      p ≤ (k:ℝ)/(n:ℝ) ∧ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p), countMass n p k ≤
      exp (-t) := by
  let S := (Finset.range (n+1)).filter (fun k : ℕ ↦
    p ≤ (k:ℝ)/(n:ℝ) ∧ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)
  change ∑ k ∈ S, countMass n p k ≤ _
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]
    exact (exp_pos _).le
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun k ↦ k) hne
  obtain ⟨hjrange,hfit,ht⟩ := Finset.mem_filter.mp hj
  have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjrange)
  have hjpos : 0 < j := by
    by_contra! hj0
    have hj0' : j=0 := by omega
    subst j
    simp only [Nat.cast_zero,zero_div] at hfit
    linarith
  have hsub : S ⊆ (Finset.range (n+1)).filter (fun k ↦ j ≤ k) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,hmin k hk⟩
  calc
    _ ≤ ∑ k ∈ (Finset.range (n+1)).filter (fun k ↦ j ≤ k), countMass n p k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ countMass_nonneg n k hp.le hp₁.le)
    _ ≤ exp (-(n:ℝ)*bernKL ((j:ℝ)/(n:ℝ)) p) :=
      binomial_upper_count_tail_closed hjpos hjn hp hfit
    _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg ht)




private theorem reflect_frequency {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((↑(n-k):ℝ)/(n:ℝ)) = 1-(k:ℝ)/(n:ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_sub hk]
  field_simp [hn']

private theorem bernKL_reflect (q p : ℝ) : bernKL (1-q) (1-p) = bernKL q p := by
  unfold bernKL
  rw [show 1-(1-q)=q by ring, show 1-(1-p)=p by ring]
  ring

private theorem countMass_reflect {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    countMass n (1-p) (n-k) = countMass n p k := by
  unfold countMass binMass
  rw [show n-(n-k)=k by omega]
  rw [show n-k+k=n by omega,show k+(n-k)=n by omega, Nat.choose_symm hk]
  rw [show 1-(1-p)=p by ring]
  ring

/-- The lower tail is obtained exactly by complementing the counts. -/
theorem binomial_lower_deviance_tail {n : ℕ} {p t : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp₁ : p < 1) :
    ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ ↦
      (k:ℝ)/(n:ℝ) ≤ p ∧ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p), countMass n p k ≤
      exp (-t) := by
  let S := (Finset.range (n+1)).filter (fun k : ℕ ↦
    (k:ℝ)/(n:ℝ) ≤ p ∧ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)
  let T := (Finset.range (n+1)).filter (fun k : ℕ ↦
    1-p ≤ (k:ℝ)/(n:ℝ) ∧ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) (1-p))
  change ∑ k ∈ S, countMass n p k ≤ _
  have hST : ∀ k ∈ S, n-k ∈ T := by
    intro k hk
    obtain ⟨hk',hfit,hdev⟩ := Finset.mem_filter.mp hk
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    have hfreq := reflect_frequency hn hkn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · rw [hfreq]
      linarith
    · rw [hfreq,bernKL_reflect]
      exact hdev
  have hTS : ∀ k ∈ T, n-k ∈ S := by
    intro k hk
    obtain ⟨hk',hfit,hdev⟩ := Finset.mem_filter.mp hk
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    have hfreq := reflect_frequency hn hkn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · rw [hfreq]
      linarith
    · rw [hfreq, ← show 1-(1-p)=p by ring, bernKL_reflect]
      exact hdev
  have he : ∑ k ∈ S, countMass n p k = ∑ k ∈ T, countMass n (1-p) k := by
    refine Finset.sum_bij (fun k _ ↦ n-k) hST ?_ ?_ ?_
    · intro k hk l hl hh
      have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have hln := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
      omega
    · intro k hk
      obtain ⟨hk',_,_⟩ := Finset.mem_filter.mp hk
      have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
      exact ⟨n-k, hTS k hk, by omega⟩
    · intro k hk
      have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      exact (countMass_reflect hkn p).symm
  rw [he]
  exact binomial_upper_deviance_tail (sub_pos.mpr hp₁) (by linarith)

/-- Optimized two-sided Chernoff bound for every literal binomial deviance
threshold, as a finite sum of binomial masses. -/
theorem binomial_deviance_tail {n : ℕ} {p t : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp₁ : p < 1) :
    ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ ↦ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p),
      countMass n p k ≤ 2*exp (-t) := by
  let S := (Finset.range (n+1)).filter (fun k : ℕ ↦
    (k:ℝ)/(n:ℝ) ≤ p ∧ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)
  let T := (Finset.range (n+1)).filter (fun k : ℕ ↦
    p ≤ (k:ℝ)/(n:ℝ) ∧ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)
  have hset : (Finset.range (n+1)).filter
      (fun k : ℕ ↦ t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) = S∪T := by
    ext k
    simp only [S,T,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨hk,ht⟩
      rcases le_total ((k:ℝ)/(n:ℝ)) p with h | h
      · exact Or.inl ⟨hk,h,ht⟩
      · exact Or.inr ⟨hk,h,ht⟩
    · rintro (⟨hk,_,ht⟩|⟨hk,_,ht⟩) <;> exact ⟨hk,ht⟩
  have hnon : 0 ≤ ∑ k ∈ S∩T, countMass n p k :=
    Finset.sum_nonneg (fun k _ ↦ countMass_nonneg n k hp.le hp₁.le)
  have h := Finset.sum_union_inter (s₁:=S) (s₂:=T) (f:=countMass n p)
  have hS := binomial_lower_deviance_tail (t:=t) hn hp hp₁
  have hT := binomial_upper_deviance_tail (n:=n) (t:=t) hp hp₁
  change ∑ k ∈ S, countMass n p k ≤ _ at hS
  change ∑ k ∈ T, countMass n p k ≤ _ at hT
  rw [hset]
  linarith



end BinomialAngularKL


namespace AgrawalIV1
open Real BigOperators

/-- A single interval of the finite integration-by-parts argument. -/
theorem exp_increment_tail_le {a u v : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (exp ((1-a)*v) - exp ((1-a)*u)) * exp (-v) ≤
      ((1-a)/a) * (exp (-a*u) - exp (-a*v)) := by
  have h₁ : 1-exp (-(1-a)*(v-u)) ≤ (1-a)*(v-u) := by
    linarith [Real.add_one_le_exp (-(1-a)*(v-u))]
  have h₂ : a*(v-u) ≤ exp (a*(v-u))-1 := by
    linarith [Real.add_one_le_exp (a*(v-u))]
  have hd : 0 ≤ (1-a)/a := div_nonneg (sub_nonneg.mpr ha₁) ha.le
  have ht : 1-exp (-(1-a)*(v-u)) ≤ ((1-a)/a)*(exp (a*(v-u))-1) := by
    refine h₁.trans ?_
    calc
      _ = ((1-a)/a)*(a*(v-u)) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hd
  have hL : (exp ((1-a)*v) - exp ((1-a)*u)) * exp (-v) =
      (1-exp (-(1-a)*(v-u)))*exp (-a*v) := by
    calc
      _ = exp ((1-a)*v + -v) - exp ((1-a)*u + -v) := by
        rw [sub_mul, exp_add, exp_add]
      _ = exp (-a*v) - exp (-(1-a)*(v-u) + -a*v) := by
        rw [show (1-a)*v + -v = -a*v by ring,
          show (1-a)*u + -v = -(1-a)*(v-u) + -a*v by ring]
      _ = _ := by rw [exp_add, sub_mul, one_mul]
  have hR : ((1-a)/a) * (exp (-a*u) - exp (-a*v)) =
      (((1-a)/a)*(exp (a*(v-u))-1))* exp (-a*v) := by
    rw [show -a*u = a*(v-u)+ -a*v by ring, exp_add, mul_assoc, sub_mul, one_mul]
  rw [hL,hR]
  exact mul_le_mul_of_nonneg_right ht (exp_pos _).le

section
variable {ι : Type*}
variable (w Y : ι → ℝ)

/-- With all retained observations above the base threshold, a
Chernoff tail envelope bounds their total tilted excess. The proof
erases a smallest level and telescopes; no integrals are required. -/
theorem finite_excess_le (s : Finset ι) {a C : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) :
    ∀ L : ℝ, (∀ i ∈ s, L ≤ Y i) →
      (∀ t : ℝ, L ≤ t → ∑ i ∈ s.filter (fun i ↦ t ≤ Y i), w i ≤ C*exp (-t)) →
      ∑ i ∈ s, w i * (exp ((1-a)*Y i) - exp ((1-a)*L)) ≤
        C*((1-a)/a)*exp (-a*L) := by
  classical
  refine Finset.eraseInduction (p := fun S ↦ ∀ L : ℝ, (∀ i ∈ S, L ≤ Y i) →
    (∀ t : ℝ, L ≤ t → ∑ i ∈ S.filter (fun i ↦ t ≤ Y i), w i ≤ C*exp (-t)) →
    ∑ i ∈ S, w i * (exp ((1-a)*Y i) - exp ((1-a)*L)) ≤
      C*((1-a)/a)*exp (-a*L)) ?_ s
  intro s ih L hY htail
  rcases s.eq_empty_or_nonempty with he | hs
  · subst s
    simp only [Finset.sum_empty]
    positivity
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image Y hs
  let m := Y i
  have hLm : L ≤ m := hY i hi
  have hsub (t : ℝ) :
      (s.erase i).filter (fun j ↦ t ≤ Y j) ⊆ s.filter (fun j ↦ t ≤ Y j) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).2,
      (Finset.mem_filter.mp hj).2⟩
  have htail' (t : ℝ) (ht : m ≤ t) :
      ∑ j ∈ (s.erase i).filter (fun j ↦ t ≤ Y j), w j ≤ C*exp (-t) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (hsub t) (fun j _ _ ↦ hw j)).trans
      (htail t (hLm.trans ht))
  have hrest := ih i hi m
    (fun j hj ↦ hmin j (Finset.mem_erase.mp hj).2) htail'
  have hsum : ∑ j ∈ s, w j ≤ C*exp (-m) := by
    have hfilter : s.filter (fun j ↦ m ≤ Y j) = s :=
      Finset.filter_eq_self.mpr (fun j hj ↦ hmin j hj)
    have ht := htail m hLm
    rwa [hfilter] at ht
  let d := exp ((1-a)*m) - exp ((1-a)*L)
  have hd : 0 ≤ d := sub_nonneg.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLm (sub_nonneg.mpr ha₁)))
  have hsplit :
      ∑ j ∈ s, w j * (exp ((1-a)*Y j) - exp ((1-a)*L)) =
        (∑ j ∈ s.erase i, w j * (exp ((1-a)*Y j) - exp ((1-a)*m))) +
          d * ∑ j ∈ s, w j := by
    have hz : w i * (exp ((1-a)*Y i) - exp ((1-a)*m)) = 0 := by simp [m]
    have hErase := Finset.sum_erase_add s
      (fun j ↦ w j * (exp ((1-a)*Y j) - exp ((1-a)*m))) hi
    rw [hz, add_zero] at hErase
    rw [hErase, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [d]
    ring
  have hstep := mul_le_mul_of_nonneg_left (exp_increment_tail_le (u:=L) (v:=m) ha ha₁) hC
  have hterm := mul_le_mul_of_nonneg_left hsum hd
  rw [hsplit]
  dsimp [d] at hterm
  calc
    _ ≤ C*((1-a)/a)*exp (-a*m) +
        (exp ((1-a)*m) - exp ((1-a)*L)) * (C*exp (-m)) :=
      add_le_add hrest hterm
    _ ≤ _ := by
      change C * ((exp ((1-a)*m) - exp ((1-a)*L)) * exp (-m)) ≤
        C * (((1-a)/a) * (exp (-a*L) - exp (-a*m))) at hstep
      linarith only [hstep]

/-- A full finite tilted tail bound from a Chernoff envelope.
This includes repeated levels and weak threshold inequalities. -/
theorem finite_tilt_tail_le (s : Finset ι) {a C L : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i)
    (htail : ∀ t : ℝ, L ≤ t → ∑ i ∈ s.filter (fun i ↦ t ≤ Y i), w i ≤ C*exp (-t)) :
    ∑ i ∈ s.filter (fun i ↦ L ≤ Y i), w i * exp ((1-a)*Y i) ≤
      (C/a)*exp (-a*L) := by
  classical
  let S := s.filter (fun i ↦ L ≤ Y i)
  have htail' (t : ℝ) (ht : L ≤ t) :
      ∑ i ∈ S.filter (fun i ↦ t ≤ Y i), w i ≤ C*exp (-t) := by
    have he : S.filter (fun i ↦ t ≤ Y i) = s.filter (fun i ↦ t ≤ Y i) := by
      ext i
      simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hi,_⟩,hty⟩
        exact ⟨hi,hty⟩
      · rintro ⟨hi,hty⟩
        exact ⟨⟨hi,ht.trans hty⟩,hty⟩
    rw [he]
    exact htail t ht
  have hex := finite_excess_le w Y S ha ha₁ hC hw L
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) htail'
  have hp := mul_le_mul_of_nonneg_left (htail L le_rfl) (exp_pos ((1-a)*L)).le
  change exp ((1-a)*L) * (∑ i ∈ S, w i) ≤ _ at hp
  rw [← mul_assoc, mul_comm (exp ((1-a)*L)) C, mul_assoc, ← exp_add,
      show (1-a)*L + -L = -a*L by ring] at hp
  have he : C*((1-a)/a)+C = C/a := by field_simp [ha.ne']; ring
  change ∑ i ∈ S, w i * exp ((1-a)*Y i) ≤ _
  calc
    _ = (∑ i ∈ S, w i * (exp ((1-a)*Y i) - exp ((1-a)*L))) +
        exp ((1-a)*L) * ∑ i ∈ S, w i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have h := add_le_add hex hp
      rw [← add_mul, he] at h
      exact h

end




end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

/-- The complete finite two-sided tilted tail at an arbitrary deviance
threshold. This links the generic telescoping bound to literal binomial
masses and the exact binary relative entropy. -/
theorem binomial_tilt_tail_le {n : ℕ} {p a L : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp₁ : p < 1) (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∑ k ∈ (Finset.range (n+1)).filter
      (fun k : ℕ ↦ L ≤ (n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p),
      BinomialAngularKL.countMass n p k *
        exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) ≤
      (2/a)*exp (-a*L) := by
  exact finite_tilt_tail_le (BinomialAngularKL.countMass n p)
    (fun k : ℕ ↦ (n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)
    (Finset.range (n+1)) ha ha₁ (by norm_num)
    (fun k ↦ BinomialAngularKL.countMass_nonneg n k hp.le hp₁.le)
    (fun _ _ ↦ BinomialAngularKL.binomial_deviance_tail hn hp hp₁)

/-- The rate portion of the finite sparse certificate's tail bound. -/
theorem middle_tail_rate {a : ℝ} (ha : 1/6 ≤ a) :
    (2/a)*exp (-a*300) < (1/2:ℝ)^64 := by
  have hpos : 0 < a := by linarith
  have hc : (2:ℝ)/a ≤ 12 := (div_le_iff₀ hpos).2 (by linarith)
  have hd : exp (-a*300) ≤ exp (-(50:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hle : (2/a)*exp (-a*300) ≤ 12*exp (-(50:ℝ)) :=
    mul_le_mul hc hd (exp_pos _).le (by norm_num)
  refine hle.trans_lt ?_
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_lt_iff₀ (exp_pos _)).2
  have hh : (27/10:ℝ)^50 ≤ (exp 1)^50 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have he : exp (50:ℝ) = (exp 1)^50 := by
    simp [← Real.exp_nat_mul]
  rw [he]
  exact (by norm_num : (12:ℝ) < (1/2:ℝ)^64 * (27/10:ℝ)^50).trans_le
    (mul_le_mul_of_nonneg_left hh (by positivity))



end AgrawalIV1


namespace AgrawalIV1
open Real

/-- Poisson deviance with the continuous convention at zero observation. -/
noncomputable def poissonDev (y m : ℝ) : ℝ := y * log (y / m) - y + m

/-- Adding the same nonnegative intensity and count cannot increase deviance.
This is convexity of u log u, including the zero-count endpoint. -/
theorem poissonDev_add_same_le {y m d : ℝ} (hy : 0 ≤ y) (hm : 0 < m) (hd : 0 ≤ d) :
    poissonDev (y + d) (m + d) ≤ poissonDev y m := by
  have hm' : 0 < m + d := by linarith
  let a := m / (m + d)
  let b := d / (m + d)
  have ha : 0 ≤ a := div_nonneg hm.le hm'.le
  have hb : 0 ≤ b := div_nonneg hd hm'.le
  have hab : a + b = 1 := by dsimp [a,b]; rw [← add_div, div_self hm'.ne']
  have hmix : a * (y / m) + b * 1 = (y + d) / (m + d) := by
    dsimp [a,b]
    field_simp [hm.ne', hm'.ne']

  have hj := Real.convexOn_mul_log.2
    (show y / m ∈ Set.Ici (0 : ℝ) from div_nonneg hy hm.le)
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr (by norm_num)) ha hb hab
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hj
  rw [hmix] at hj
  have h := mul_le_mul_of_nonneg_left hj hm'.le
  have hleft : (m+d) * ((y+d)/(m+d)) = y+d := by
    field_simp [hm'.ne']
  have hright : (m+d) * (a * (y/m)) = y := by
    dsimp [a]
    field_simp [hm.ne', hm'.ne']
  have he : (m+d) * (a * ((y/m) * log (y/m))) = y * log (y/m) := by
    calc
      _ = ((m+d)*(a*(y/m))) * log (y/m) := by ring
      _ = _ := by rw [hright]
  rw [he, ← mul_assoc, hleft] at h
  unfold poissonDev
  linarith

theorem poissonDev_nonneg {y m : ℝ} (hy : 0 ≤ y) (hm : 0 < m) :
    0 ≤ poissonDev y m := by
  rcases hy.eq_or_lt with he | hy
  · simp [poissonDev, ← he, hm.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hm hy)
  have he : log (m / y) = -log (y / m) := by
    rw [Real.log_div hm.ne' hy.ne', Real.log_div hy.ne' hm.ne']
    ring
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left h hy.le
  have hmul : y * (m / y) = m := by field_simp [hy.ne']
  rw [mul_sub, mul_one, hmul] at hh
  unfold poissonDev
  linarith

/-- The exact two-cell likelihood-ratio statistic in count coordinates. -/
noncomputable def countKL (n k l : ℝ) : ℝ :=
  poissonDev k l + poissonDev (n-k) (n-l)

theorem poissonDev_le_countKL {n k l : ℝ} (hk : k ≤ n) (hl : l < n) :
    poissonDev k l ≤ countKL n k l := by
  exact le_add_of_nonneg_right (poissonDev_nonneg (sub_nonneg.mpr hk) (sub_pos.mpr hl))

/-- Increasing the sample size at fixed count and rate lowers the tilt exponent,
including a sample whose observed count is its sample size. -/
theorem countKL_antitone_size {n N k l : ℝ} (hk : k ≤ n) (hl : l < n) (hn : n ≤ N) :
    countKL N k l ≤ countKL n k l := by
  have h := poissonDev_add_same_le (sub_nonneg.mpr hk) (sub_pos.mpr hl) (sub_nonneg.mpr hn)
  rw [show n-k+(N-n) = N-k by ring, show n-l+(N-n) = N-l by ring] at h
  unfold countKL
  linarith

theorem countKL_eq_bernKL_formula {n k l : ℝ} (hn : 0 < n) :
    countKL n k l =
      n * ((k/n)*log ((k/n)/(l/n)) + (1-k/n)*log ((1-k/n)/(1-l/n))) := by
  have h₁ : (k/n)/(l/n)=k/l := by rw [div_div_div_cancel_right₀ hn.ne']
  have h₂ : 1-k/n=(n-k)/n := by field_simp [hn.ne']
  have h₃ : 1-l/n=(n-l)/n := by field_simp [hn.ne']
  rw [h₁,h₂,h₃,div_div_div_cancel_right₀ hn.ne']
  unfold countKL poissonDev
  field_simp [hn.ne']
  ring






private theorem obsLog_move {k m M : ℝ} (hk : 0 ≤ k) (hm : 0 < m) (hM : 0 < M) :
    k * log (k/M) - k * log (k/m) ≤ k*(m/M - 1) := by
  by_cases hz : k = 0
  · simp [hz]
  rw [← mul_sub]
  have he : log (k/M) - log (k/m) = log (m/M) := by
    rw [Real.log_div hz hM.ne', Real.log_div hz hm.ne', Real.log_div hm.ne' hM.ne']
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hM)) hk

/-- The likelihood-ratio statistic falls as the fitted intensity moves toward
the observation from below. -/
theorem countKL_antitone_left {n k l u : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (hl : 0 < l) (hlu : l ≤ u) (huk : u ≤ k) (hun : u < n) :
    countKL n k u ≤ countKL n k l := by
  have hu : 0 < u := lt_of_lt_of_le hl hlu
  have hnu : 0 < n-u := sub_pos.mpr hun
  have hnl : 0 < n-l := by linarith
  have h₁ := obsLog_move hk hl hu
  have h₂ := obsLog_move (sub_nonneg.mpr hkn) hnl hnu
  have hsum :
      k*(l/u-1) + (n-k)*((n-l)/(n-u)-1) =
        (u-l)*(n*(u-k)/(u*(n-u))) := by
    field_simp [hu.ne', hnu.ne']
    ring
  have hnon : (u-l)*(n*(u-k)/(u*(n-u))) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlu)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr huk))
      (mul_nonneg hu.le hnu.le)
  unfold countKL poissonDev
  linarith

/-- The statistic rises as the fitted intensity moves away from the
observation on its right. -/
theorem countKL_monotone_right {n k l u : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (hl : 0 < l) (hkl : k ≤ l) (hlu : l ≤ u) (hun : u < n) :
    countKL n k l ≤ countKL n k u := by
  have h := countKL_antitone_left (sub_nonneg.mpr hkn)
    (show n-k ≤ n by linarith) (sub_pos.mpr hun)
    (show n-u ≤ n-l by linarith) (show n-l ≤ n-k by linarith)
    (show n-l < n by linarith)
  unfold countKL at *
  rw [show n-(n-k)=k by ring, show n-(n-l)=l by ring, show n-(n-u)=u by ring] at h
  linarith

private theorem poissonDev_self (y : ℝ) : poissonDev y y = 0 := by
  by_cases h : y=0
  · simp [h, poissonDev]
  · simp [poissonDev,div_self h]

/-- The clamped count minimizes deviance on an intensity box. The box may
start at zero; an actual fitted intensity is kept in the open domain. -/
theorem countKL_clamp_min {n k l u p : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (hul : u < n) (hp : 0 < p) (hlp : l ≤ p) (hpu : p ≤ u) :
    countKL n k (max l (min k u)) ≤ countKL n k p := by
  by_cases hkl : k < l
  · have hlu : l ≤ u := le_trans hlp hpu
    rw [min_eq_left (by linarith), max_eq_left hkl.le]
    exact countKL_monotone_right hk hkn (by linarith) hkl.le hlp (by linarith)
  by_cases huk : u < k
  · rw [min_eq_right huk.le, max_eq_right (le_trans hlp hpu)]
    exact countKL_antitone_left hk hkn hp hpu huk.le hul
  rw [min_eq_left (le_of_not_gt huk), max_eq_right (le_of_not_gt hkl)]
  simp only [countKL, poissonDev_self, add_zero]
  exact add_nonneg (poissonDev_nonneg hk hp)
    (poissonDev_nonneg (sub_nonneg.mpr hkn) (by linarith))





/-- A variance cap yields the three intensity caps of the compact census. -/
theorem sparse_intensity_caps {n l : ℝ} (hn : 0 < n) (hl : 0 ≤ l)
    (hhalf : l ≤ n/2) (hvar : l*(1-l/n) ≤ 400) :
    l ≤ 800 ∧ l ≤ 400 + 640000/n := by
  have h₁ : l/n ≤ 1/2 := (div_le_iff₀ hn).2 (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-l/n by linarith) hl
  have hcap : l ≤ 800 := by linarith
  refine ⟨hcap, ?_⟩
  have hsq : l*l ≤ 640000 := by
    have h := mul_le_mul hcap hcap hl (by norm_num : (0:ℝ) ≤ 800)
    norm_num at h
    exact h
  have hdiv := div_le_div_of_nonneg_right hsq hn.le
  have he : l*(1-l/n) = l - (l*l)/n := by ring
  linarith

/-- One finite term is bounded by the upper block size, clamped intensity
and lower tilt rate. No differentiability at a deterministic endpoint
is required. -/
theorem clamped_tilt_le {n N k l u p a a₀ : ℝ}
    (hk : 0 ≤ k) (hkn : k ≤ n) (hn : n ≤ N)
    (hp : 0 < p) (hpn : p < n) (hlu : l ≤ p) (hpu : p ≤ u)
    (huN : u < N) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) :
    exp (-a * countKL n k p) ≤
      exp (-a₀ * countKL N k (max l (min k u))) := by
  have hy : 0 ≤ countKL n k p := by
    exact add_nonneg (poissonDev_nonneg hk hp)
      (poissonDev_nonneg (sub_nonneg.mpr hkn) (sub_pos.mpr hpn))
  have hz := le_trans (countKL_clamp_min hk (le_trans hkn hn) huN hp hlu hpu)
    (countKL_antitone_size hkn hpn hn)
  have ht := le_trans (mul_le_mul_of_nonneg_left hz ha₀)
    (mul_le_mul_of_nonneg_right ha hy)
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul] using neg_le_neg ht



end AgrawalIV1


namespace AgrawalIV1
open Real

/-- The binomial probability at the empirically fitted parameter. -/
noncomputable def selfMode (k l : ℕ) : ℝ :=
  ((k+l).choose k : ℝ) * ((k:ℝ)/((k+l : ℕ):ℝ))^k *
    ((l:ℝ)/((k+l : ℕ):ℝ))^l

private theorem selfMode_nonneg (k l : ℕ) : 0 ≤ selfMode k l := by
  unfold selfMode
  positivity

private theorem growth_mono {l n : ℕ} (hl : 0 < l) (hln : l ≤ n) :
    ((1+1/(l:ℝ))^l : ℝ) ≤ (1+1/(n:ℝ))^n := by
  have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le hl hln)
  have hle : (l:ℝ) ≤ n := by exact_mod_cast hln
  let a : ℝ := l/(n:ℝ)
  have ha : 0 ≤ a := div_nonneg hlr.le hnr.le
  have ha' : a ≤ 1 := (div_le_one hnr).2 hle
  have hs : a+(1-a)=1 := by ring
  have hL : 0 < 1+1/(l:ℝ) := by positivity
  have hN : 0 < 1+1/(n:ℝ) := by positivity
  have hm : a*(1+1/(l:ℝ)) + (1-a)*1 = 1+1/(n:ℝ) := by
    dsimp [a]
    field_simp [hlr.ne',hnr.ne']; ring
  have hj := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hL)
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr one_pos)
    ha (sub_nonneg.mpr ha') hs
  simp only [smul_eq_mul, log_one, mul_zero, add_zero] at hj
  rw [hm] at hj
  have h := mul_le_mul_of_nonneg_left hj hnr.le
  have he : (n:ℝ)*a=l := by dsimp [a]; field_simp [hnr.ne']
  rw [← mul_assoc, he] at h
  apply (Real.log_le_log_iff (pow_pos hL _) (pow_pos hN _)).1
  rwa [Real.log_pow, Real.log_pow]

/-- At fixed observed success count, an extra observation decreases the
self-mode probability. Includes the two deterministic mode cases. -/
theorem selfMode_succ_le (k l : ℕ) : selfMode k (l+1) ≤ selfMode k l := by
  by_cases hk : k=0
  · subst k
    cases l with
    | zero => simp [selfMode]
    | succ l =>
      have hl : (l:ℝ)+1 ≠ 0 := by positivity
      have hl' : (l:ℝ)+1+1 ≠ 0 := by positivity
      simp [selfMode, Nat.cast_succ, hl, hl']
  by_cases hl : l=0
  · subst l
    have hkr : 0 < (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
    have hd : 0 < (k:ℝ)+1 := by positivity
    have he : ((k:ℝ)+1) * ((k:ℝ)/((k:ℝ)+1))^k * (1/((k:ℝ)+1)) =
        ((k:ℝ)/((k:ℝ)+1))^k := by field_simp [hd.ne']
    simp only [selfMode, Nat.add_zero, Nat.choose_self, Nat.cast_one, div_self hkr.ne',
       one_pow, mul_one, pow_zero, Nat.choose_succ_self_right, Nat.cast_add]
    simp only [Nat.cast_zero, zero_add, pow_one]
    rw [he]
    exact pow_le_one₀ (by positivity) ((div_le_one hd).2 (by linarith))
  let n := k+l
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have hnr' : 0 < (n:ℝ)+1 := by positivity
  have hlr : 0 < (l:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hl)
  have hlr' : 0 < (l:ℝ)+1 := by positivity
  have hnv : k+(l+1)=n+1 := by dsimp [n]; omega
  have hc : (n.choose k : ℝ)*((n:ℝ)+1) = ((n+1).choose k : ℝ)*((l:ℝ)+1) := by
    have h := Nat.choose_mul_succ_eq n k
    rw [show n+1-k=l+1 by dsimp [n]; omega] at h
    exact_mod_cast h
  have hce : ((n+1).choose k : ℝ) = (n.choose k : ℝ)*((n:ℝ)+1)/((l:ℝ)+1) :=
    (eq_div_iff hlr'.ne').2 hc.symm
  have hr : selfMode k (l+1) * (((n:ℝ)+1)/(n:ℝ))^n =
      selfMode k l * (((l:ℝ)+1)/(l:ℝ))^l := by
    unfold selfMode
    rw [hnv]
    change ((n+1).choose k : ℝ) * ((k:ℝ)/((n+1:ℕ):ℝ))^k *
        (((l+1:ℕ):ℝ)/((n+1:ℕ):ℝ))^(l+1) * (((n:ℝ)+1)/(n:ℝ))^n =
      (n.choose k : ℝ) * ((k:ℝ)/(n:ℝ))^k * ((l:ℝ)/(n:ℝ))^l *
        (((l:ℝ)+1)/(l:ℝ))^l
    rw [hce]
    simp only [Nat.cast_add,Nat.cast_one,div_pow,pow_succ]
    have hnPow : ((n:ℝ)+1)^n = ((n:ℝ)+1)^k * ((n:ℝ)+1)^l := by
      change ((n:ℝ)+1)^(k+l) = _
      rw [pow_add]
    have hnPow' : (n:ℝ)^n = (n:ℝ)^k * (n:ℝ)^l := by
      change (n:ℝ)^(k+l) = _
      rw [pow_add]
    rw [hnPow,hnPow']
    field_simp [hnr.ne',hnr'.ne',hlr.ne',hlr'.ne']
  have h := growth_mono (Nat.pos_of_ne_zero hl)
    (show l ≤ n by dsimp [n]; omega)
  have hf (r : ℝ) (hr : r ≠ 0) : 1+1/r=(r+1)/r := by field_simp [hr]
  rw [hf _ hlr.ne',hf _ hnr.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h (selfMode_nonneg k l)
  rw [← hr] at hh
  exact le_of_mul_le_mul_right hh (pow_pos (div_pos hnr' hnr) n)

/-- Full sample-size monotonicity for a fixed observed count. -/
theorem selfMode_antitone (k : ℕ) : Antitone (selfMode k) :=
  antitone_nat_of_succ_le (selfMode_succ_le k)



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

theorem selfMode_zero (k : ℕ) : selfMode k 0 = 1 := by
  by_cases hk : k=0
  · simp [hk,selfMode]
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  simp [selfMode,div_self hkr]

/-- The sample-size block's self-mode envelope, including impossible counts
in its smaller members. -/
noncomputable def selfModeCap (L k : ℕ) : ℝ :=
  if k ≤ L then selfMode k (L-k) else 1

theorem selfModeCap_nonneg (L k : ℕ) : 0 ≤ selfModeCap L k := by
  unfold selfModeCap
  split_ifs
  · exact selfMode_nonneg _ _
  · norm_num

theorem selfMode_le_cap {n L k : ℕ} (hLn : L ≤ n) :
    selfMode k (n-k) ≤ selfModeCap L k := by
  unfold selfModeCap
  split_ifs
  · exact selfMode_antitone k (Nat.sub_le_sub_right hLn k)
  · simpa only [selfMode_zero] using selfMode_antitone k (Nat.zero_le (n-k))

/-- Exact inequality for the entire untruncated finite head in a box.
For a truncated head, use the same arbitrary cutoff B; the discarded
tails and directed numeral bounds are separate. -/
theorem finite_head_le_block {n L N B : ℕ} {l u p a a₀ : ℝ}
    (hL : L ≤ n) (hN : n ≤ N) (hp : 0 < p) (hpn : p < (n:ℝ))
    (hlp : l ≤ p) (hpu : p ≤ u) (huN : u < (N:ℝ)) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) :
    ∑ k ∈ Finset.range (min n B + 1),
      selfMode k (n-k) * exp (-a * countKL (n:ℝ) k p) ≤
    ∑ k ∈ Finset.range (min N B + 1),
      selfModeCap L k * exp (-a₀ * countKL (N:ℝ) k (max l (min (k:ℝ) u))) := by
  let f (k : ℕ) := selfModeCap L k * exp (-a₀ * countKL (N:ℝ) k (max l (min (k:ℝ) u)))
  have hf (k : ℕ) : 0 ≤ f k := by
    exact mul_nonneg (selfModeCap_nonneg _ _) (exp_pos _).le
  calc
    _ ≤ ∑ k ∈ Finset.range (min n B + 1), f k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n :=
        le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (min_le_left _ _)
      have hkr : (k:ℝ) ≤ n := by exact_mod_cast hkn
      have hNr : (n:ℝ) ≤ N := by exact_mod_cast hN
      exact mul_le_mul (selfMode_le_cap hL)
        (clamped_tilt_le (Nat.cast_nonneg k) hkr hNr hp hpn hlp hpu huN ha₀ ha)
        (exp_pos _).le (selfModeCap_nonneg _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_)
      · intro k _ _
        exact hf k
      · omega


end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

private theorem poissonDev_decreases_left {y m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hMy : M ≤ y) : poissonDev y M ≤ poissonDev y m := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hy : 0 < y := lt_of_lt_of_le hM hMy
  unfold poissonDev
  rw [Real.log_div hy.ne' hM.ne',Real.log_div hy.ne' hm.ne']
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hM)) hy.le
  rw [Real.log_div hm.ne' hM.ne'] at hh
  have he : y*(m/M-1)+M-m = (M-m)*(1-y/M) := by
    field_simp [hM.ne']
    ring
  have hyM : 1 ≤ y/M := (one_le_div hM).2 hMy
  have hnon : (M-m)*(1-y/M) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmM) (sub_nonpos.mpr hyM)
  linarith

private theorem poissonDev_increases_right {m y z : ℝ} (hm : 0 < m)
    (hmy : m ≤ y) (hyz : y ≤ z) : poissonDev y m ≤ poissonDev z m := by
  have hy : 0 < y := lt_of_lt_of_le hm hmy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have h₁ := poissonDev_nonneg hz.le hy
  have hlog : 0 ≤ log (y/m) := log_nonneg ((one_le_div hm).2 hmy)
  have h₂ := mul_nonneg (sub_nonneg.mpr hyz) hlog
  unfold poissonDev at *
  rw [Real.log_div hz.ne' hm.ne',Real.log_div hy.ne' hm.ne'] at *
  rw [Real.log_div hz.ne' hy.ne'] at h₁
  linarith

theorem sparse_poisson_large_count {k l : ℝ} (hk : 1600 ≤ k)
    (hl₀ : 0 < l) (hl : l ≤ 800) : 300 ≤ poissonDev k l := by
  have h₁ : poissonDev k 800 ≤ poissonDev k l :=
    poissonDev_decreases_left hl₀ hl (by linarith)
  have h₂ : poissonDev 1600 800 ≤ poissonDev k 800 :=
    poissonDev_increases_right (by norm_num) (by norm_num) hk
  suffices 300 ≤ poissonDev 1600 800 from this.trans (h₂.trans h₁)
  unfold poissonDev
  rw [show (1600:ℝ)/800=2 by norm_num]
  linarith [Real.log_two_gt_d9]

/-- Exact bound on the weight discarded by the finite middle-case census. -/
theorem binomial_sparse_index_tail {n : ℕ} {p a : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp₁ : p < 1) (hfit : (n:ℝ)*p ≤ 800)
    (ha : 1/6 ≤ a) (ha₁ : a ≤ 1) :
    ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ ↦ 1600 ≤ k),
      BinomialAngularKL.countMass n p k *
        exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) <
      (1/2:ℝ)^64 := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have ha₀ : 0 < a := by linarith
  have hpn : (n:ℝ)*p < n := by simpa using mul_lt_mul_of_pos_left hp₁ hnr
  have hs : (Finset.range (n+1)).filter (fun k : ℕ ↦ 1600 ≤ k) ⊆
      (Finset.range (n+1)).filter
        (fun k : ℕ ↦ 300 ≤ (n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p) := by
    intro k hk
    obtain ⟨hk',h1600⟩ := Finset.mem_filter.mp hk
    have hkn : (k:ℝ)≤n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    have hkr : (1600:ℝ)≤k := by exact_mod_cast h1600
    have h := (sparse_poisson_large_count hkr (mul_pos hnr hp) hfit).trans
      (poissonDev_le_countKL hkn hpn)
    have he := countKL_eq_bernKL_formula (k:=(k:ℝ)) (l:=(n:ℝ)*p) hnr
    have he' : (n:ℝ)*p/(n:ℝ)=p := by field_simp [hnr.ne']
    rw [he'] at he
    exact Finset.mem_filter.mpr ⟨hk', he ▸ h⟩
  have hmass (k : ℕ) : 0 ≤ BinomialAngularKL.countMass n p k *
        exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) :=
    mul_nonneg (BinomialAngularKL.countMass_nonneg n k hp.le hp₁.le) (exp_pos _).le
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ ↦ hmass k)).trans_lt ?_
  exact (binomial_tilt_tail_le (L:=300) hn hp hp₁ ha₀ ha₁).trans_lt (middle_tail_rate ha)



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators
open BinomialAngularKL

private theorem countMass_eq_mode_at_fit {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    countMass n ((k:ℝ)/(n:ℝ)) k = selfMode k (n-k) := by
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : 1-(k:ℝ)/(n:ℝ) = ((↑(n-k)):ℝ)/(n:ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp [hnr]
  unfold countMass binMass selfMode
  rw [Nat.add_sub_of_le hk,he]

private theorem tilted_count_eq_head {n k : ℕ} {p a : ℝ} (hn : 0 < n)
    (hk : k ≤ n) (hp : 0 < p) (hp₁ : p < 1) :
    countMass n p k * exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) =
      selfMode k (n-k) * exp (-a * countKL (n:ℝ) k ((n:ℝ)*p)) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hfit : (n:ℝ)*p/(n:ℝ)=p := by field_simp [hnr.ne']
  have hnat := Nat.add_sub_of_le hk
  have hcast : (k:ℝ)+(↑(n-k):ℝ)=(n:ℝ) := by exact_mod_cast hnat
  have h := binomial_tilt p (1-a) k (n-k) hp hp₁ (by rwa [hnat])
  dsimp only at h
  rw [hcast] at h
  change countMass n p k * exp ((1-a)*(n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) =
    countMass n ((k:ℝ)/(n:ℝ)) k * exp (-(1-(1-a))*(n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) at h
  rw [countMass_eq_mode_at_fit hn hk] at h
  have he := countKL_eq_bernKL_formula (k:=(k:ℝ)) (l:=(n:ℝ)*p) hnr
  rw [hfit] at he
  change countKL (n:ℝ) ↑k ((n:ℝ)*p) = (n:ℝ)*bernKL (↑k/(n:ℝ)) p at he
  rw [he,
    show (1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) =
      (1-a)*(n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p by ring,
    show -a*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) =
      -(1-(1-a))*(n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p by ring]
  exact h

/-- End-to-end finite-block estimate for the literal two-sided moment.
Only directed numerical evaluation of the right-hand side remains. -/
theorem binomial_middle_le_block {n L N : ℕ} {p a a₀ l u : ℝ}
    (hn : 0 < n) (hL : L ≤ n) (hN : n ≤ N) (hp : 0 < p) (hp₁ : p < 1)
    (hfit : (n:ℝ)*p ≤ 800) (hlp : l ≤ (n:ℝ)*p) (hpu : (n:ℝ)*p ≤ u) (huN : u < (N:ℝ))
    (ha₀ : 0 ≤ a₀) (hal : a₀ ≤ a) (ha : 1/6 ≤ a) (ha₁ : a ≤ 1) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤
    (∑ k ∈ Finset.range (min N 1599 + 1), selfModeCap L k *
      exp (-a₀ * countKL (N:ℝ) k (max l (min (k:ℝ) u)))) + (1/2:ℝ)^64 := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hpn : (n:ℝ)*p < n := by simpa using mul_lt_mul_of_pos_left hp₁ hnr
  let f (k : ℕ) := countMass n p k * exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))
  let S := Finset.range (n+1)
  have hS : S.filter (fun k : ℕ ↦ k < 1600) = Finset.range (min n 1599 + 1) := by
    ext k
    simp only [S,Finset.mem_filter,Finset.mem_range]
    omega
  have hneg : S.filter (fun k : ℕ ↦ ¬k<1600) = S.filter (fun k : ℕ ↦ 1600≤k) := by
    simp only [not_lt]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun k : ℕ ↦ k<1600) f
  rw [hS,hneg] at hsplit
  have hhead :
      ∑ k ∈ Finset.range (min n 1599 + 1), f k =
      ∑ k ∈ Finset.range (min n 1599 + 1),
        selfMode k (n-k) * exp (-a * countKL (n:ℝ) k ((n:ℝ)*p)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact tilted_count_eq_head hn (hkn.trans (min_le_left _ _)) hp hp₁
  have hb := finite_head_le_block (B:=1599) hL hN (mul_pos hnr hp) hpn hlp hpu huN ha₀ hal
  have ht := binomial_sparse_index_tail hn hp hp₁ hfit ha ha₁
  change ∑ k ∈ S.filter (fun k : ℕ ↦ 1600≤k), f k < _ at ht
  change ∑ k ∈ S, f k ≤ _
  rw [← hsplit,hhead]
  exact add_le_add hb ht.le


end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

/-- A rational odd-power logarithm expansion at r=(q-1)/(q+1). -/
def logPoly (r : ℚ) (N : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range N, r^(2*i+1)/(2*(i:ℚ)+1)

def logErr (r : ℚ) (N : ℕ) : ℚ :=
  2 * r^(2*N+1)/(1-r^2)

def logMantissa (q : ℚ) (N : ℕ) : ℚ × ℚ :=
  let r := (q-1)/(q+1)
  let l := logPoly r N
  (l, l+logErr r N)

/-- The mantissa interval uses only rational data; Mathlib's atanh
remainder makes its endpoints directional. -/
theorem logMantissa_sound {q : ℚ} (hq : 1 ≤ q) (N : ℕ) :
    ((logMantissa q N).1:ℝ) ≤ log (q:ℝ) ∧
      log (q:ℝ) ≤ ((logMantissa q N).2:ℝ) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  let r : ℝ := ((q:ℝ)-1)/((q:ℝ)+1)
  have hs : 0 < (q:ℝ)+1 := by linarith
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hq') hs.le
  have hr₁ : r < 1 := (div_lt_one hs).2 (by linarith)
  have he : (1+r)/(1-r)=(q:ℝ) := by
    have hz : 1-r ≠ 0 := (sub_pos.mpr hr₁).ne'
    apply (div_eq_iff hz).2
    dsimp [r]
    field_simp [hs.ne']
    ring
  have hl := Real.sum_range_le_log_div hr₀ hr₁ N
  have hu := Real.log_div_le_sum_range_add hr₀ hr₁ N
  rw [he] at hl hu
  unfold logMantissa
  dsimp
  push_cast [logPoly,logErr]
  change (2 * ∑ i ∈ Finset.range N, r^(2*i+1)/(2*(i:ℝ)+1) ≤ log (q:ℝ)) ∧
    (log (q:ℝ) ≤ 2 * (∑ i ∈ Finset.range N, r^(2*i+1)/(2*(i:ℝ)+1)) +
      2*r^(2*N+1)/(1-r^2))
  constructor
  · linarith
  · rw [show 2*r^(2*N+1)/(1-r^2) = 2*(r^(2*N+1)/(1-r^2)) by rw [mul_div_assoc]]
    linarith

/-- Logarithm enclosure from a signed, externally chosen, dyadic range
reduction. The checker may validate the mantissa and shift with rationals. -/
def logReduced (q : ℚ) (e : ℤ) (N : ℕ) : ℚ × ℚ :=
  let m := logMantissa q N
  let c := logMantissa 2 N
  if e ≥ 0 then (m.1+e*c.1,m.2+e*c.2) else (m.1+e*c.2,m.2+e*c.1)

theorem logReduced_sound {q : ℚ} (hq : 1 ≤ q) (e : ℤ) (N : ℕ) :
    ((logReduced q e N).1:ℝ) ≤ log ((q:ℝ)*(2:ℝ)^e) ∧
      log ((q:ℝ)*(2:ℝ)^e) ≤ ((logReduced q e N).2:ℝ) := by
  have hr : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by linarith)
  have hpow : 0 < (2:ℝ)^e := zpow_pos (by norm_num) _
  rw [Real.log_mul hr.ne' hpow.ne',Real.log_zpow]
  have hm := logMantissa_sound hq N
  have hc := logMantissa_sound (q:=2) (by norm_num) N
  norm_num at hc
  unfold logReduced
  split_ifs with hh
  · have hh' : (0:ℝ)≤(e:ℝ) := by exact_mod_cast hh
    push_cast
    exact ⟨add_le_add hm.1 (mul_le_mul_of_nonneg_left hc.1 hh'),
      add_le_add hm.2 (mul_le_mul_of_nonneg_left hc.2 hh')⟩
  · have hh' : (e:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hh)
    push_cast
    exact ⟨add_le_add hm.1 (mul_le_mul_of_nonpos_left hc.2 hh'),
      add_le_add hm.2 (mul_le_mul_of_nonpos_left hc.1 hh')⟩

/-- Rat arithmetic version for a log table whose exact argument is given. -/
theorem logReduced_value_sound {v q : ℚ} (hq : 1 ≤ q) {e : ℤ}
    (hv : v=q*(2:ℚ)^e) (N : ℕ) :
    ((logReduced q e N).1:ℝ) ≤ log (v:ℝ) ∧
      log (v:ℝ) ≤ ((logReduced q e N).2:ℝ) := by
  rw [hv]
  push_cast
  exact logReduced_sound hq e N

def expPoly (q : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, q^i/(i.factorial:ℚ)

/-- Repeated squaring after reduction can use two rational tail values. -/
def expNegReduced (q : ℚ) (d N : ℕ) : ℚ × ℚ :=
  let t := q/d
  let s := expPoly t N
  let r := t^N * ((N:ℚ)+1) / ((N.factorial:ℚ)*N)
  ((s+r)⁻¹^d, s⁻¹^d)

private theorem expPoly_pos {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) :
    0 < ∑ i ∈ Finset.range N, t^i/(i.factorial:ℝ) := by
  have h := Finset.single_le_sum
    (s:=Finset.range N) (f:=fun i : ℕ ↦ t^i/(i.factorial:ℝ))
    (fun i _ ↦ by positivity) (Finset.mem_range.mpr hN)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  linarith

/-- Numerically exact rational exp enclosure for 0≤q≤d. For the
finite-middle exp table d=32 is sufficient. -/
theorem expNegReduced_sound {q : ℚ} (hq : 0 ≤ q) {d N : ℕ}
    (hd : 0 < d) (hqd : q ≤ d) (hN : 0 < N) :
    ((expNegReduced q d N).1:ℝ) ≤ exp (-(q:ℝ)) ∧
      exp (-(q:ℝ)) ≤ ((expNegReduced q d N).2:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht₀ : 0 ≤ (q:ℝ)/(d:ℝ) := div_nonneg (by exact_mod_cast hq) hd'.le
  have ht₁ : (q:ℝ)/(d:ℝ) ≤ 1 := (div_le_one hd').2 (by exact_mod_cast hqd)
  let t : ℝ := (q:ℝ)/(d:ℝ)
  let S : ℝ := ∑ i ∈ Finset.range N, t^i/(i.factorial:ℝ)
  let R : ℝ := t^N * ((N:ℝ)+1) / ((N.factorial:ℝ)*N)
  have hS : 0 < S := expPoly_pos ht₀ hN
  have hl : S ≤ exp t := Real.sum_le_exp_of_nonneg ht₀ N
  have hu : exp t ≤ S+R := Real.exp_bound' ht₀ ht₁ hN
  have hie : exp (-t) = (exp t)⁻¹ := exp_neg _
  have hl' : (S+R)⁻¹ ≤ exp (-t) := by
    rw [hie]
    exact inv_le_inv₀ (lt_of_lt_of_le (exp_pos _) hu) (exp_pos _) |>.2 hu
  have hu' : exp (-t) ≤ S⁻¹ := by
    rw [hie]
    exact (inv_le_inv₀ (exp_pos _) hS).2 hl
  have hpow : (exp (-t))^d = exp (-(q:ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [t]
    field_simp [hd'.ne']
  have hl'' := pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le (exp_pos _) hu).le) hl' d
  have hu'' := pow_le_pow_left₀ (exp_pos _).le hu' d
  rw [hpow] at hl'' hu''
  unfold expNegReduced expPoly
  dsimp
  push_cast
  exact ⟨hl'',hu''⟩




/-- Ceiling division by a positive integer. -/
def ceilDivNat (u d : ℕ) : ℕ := (u+d-1)/d

theorem le_ceilDivNat_mul (u d : ℕ) (hd : 0<d) :
    u ≤ ceilDivNat u d * d := by
  have h := Nat.mod_add_div (u+d-1) d
  have hm := Nat.mod_lt (u+d-1) hd
  unfold ceilDivNat
  rw [Nat.mul_comm]
  omega

theorem ceilDivNat_le_of_le_mul {u d v : ℕ} (hd : 0<d) (hu : u ≤ v*d) :
    ceilDivNat u d ≤ v := by
  unfold ceilDivNat
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hd).2
  rw [Nat.succ_mul]
  omega

/-- A recurrence with one upward rounding on each exponential lattice step. -/
def expFixedUpper (s b : ℕ) : ℕ → ℕ
  | 0 => s
  | j+1 => ceilDivNat (expFixedUpper s b j * b) s

theorem expFixedUpper_sound {s b : ℕ} (hs : 0 < s) {δ : ℝ}
    (hb : exp (-δ) ≤ (b:ℝ)/(s:ℝ)) (j : ℕ) :
    exp (-(j:ℝ)*δ) ≤ ((expFixedUpper s b j : ℕ):ℝ)/(s:ℝ) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  induction j with
  | zero => simp [expFixedUpper,hs'.ne']
  | succ j ih =>
    have hh := le_ceilDivNat_mul (expFixedUpper s b j*b) s hs
    have hh' : ((expFixedUpper s b j:ℕ):ℝ)*(b:ℝ) ≤
        ((expFixedUpper s b (j+1):ℕ):ℝ)*(s:ℝ) := by exact_mod_cast hh
    have hd : (((expFixedUpper s b j:ℕ):ℝ)/(s:ℝ))*((b:ℝ)/(s:ℝ)) ≤
        ((expFixedUpper s b (j+1):ℕ):ℝ)/(s:ℝ) := by
      rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hs' hs') hs']
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh' hs'.le
    rw [Nat.cast_succ, show -(↑j+1)*δ=-(j:ℝ)*δ + -δ by ring, exp_add]
    exact (mul_le_mul ih hb (exp_pos _).le (by positivity)).trans hd

theorem expFixedUpper_le_scale {s b : ℕ} (hs : 0 < s) (hb : b ≤ s) (j : ℕ) :
    expFixedUpper s b j ≤ s := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact ceilDivNat_le_of_le_mul hs (Nat.mul_le_mul ih hb)

def klExpScale : ℕ := 2^56
def klExpStep : ℕ := 71987259642306560

theorem kl_exp_step_sound : exp (-(1/1024:ℝ)) ≤ (klExpStep:ℝ)/(klExpScale:ℝ) := by
  have h := (expNegReduced_sound (q:=1/1024) (by norm_num) (d:=1) (N:=8)
    (by decide) (by norm_num) (by decide)).2
  have hnum : (expNegReduced (1/1024) 1 8).2 ≤ (klExpStep:ℚ)/(klExpScale:ℚ) := by
    norm_num [expNegReduced,expPoly,Finset.sum_range_succ,klExpScale,klExpStep,Nat.factorial]
  have hnum' : ((expNegReduced (1/1024) 1 8).2:ℝ) ≤
      (klExpStep:ℝ)/(klExpScale:ℝ) := by
    have haux : ((expNegReduced (1/1024) 1 8).2:ℝ) ≤
        (((klExpStep:ℚ)/(klExpScale:ℚ):ℚ):ℝ) := Rat.cast_le.mpr hnum
    simpa only [Rat.cast_div,Rat.cast_natCast] using haux
  simpa using h.trans hnum'

/-- The table used by the finite census at precision 2^-40; generated
from a single verified step at precision 2^-56. -/
def klExpCeil40 (j : ℕ) : ℕ :=
  ceilDivNat (expFixedUpper klExpScale klExpStep j) (2^16)

theorem klExpCeil40_sound (j : ℕ) {z : ℝ} (hz : (j:ℝ)/1024 ≤ z) :
    exp (-z) ≤ ((klExpCeil40 j : ℕ):ℝ)/(2:ℝ)^40 := by
  have h := expFixedUpper_sound (s:=klExpScale) (b:=klExpStep)
    (by decide) kl_exp_step_sound j
  have hn := le_ceilDivNat_mul (expFixedUpper klExpScale klExpStep j) (2^16) (by decide)
  have hr : ((expFixedUpper klExpScale klExpStep j : ℕ):ℝ) ≤
      ((klExpCeil40 j : ℕ):ℝ)*(2:ℝ)^16 := by exact_mod_cast hn
  have hq : ((expFixedUpper klExpScale klExpStep j : ℕ):ℝ)/(klExpScale:ℝ) ≤
      ((klExpCeil40 j : ℕ):ℝ)/(2:ℝ)^40 := by
    norm_num [klExpScale] at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he : exp (-z) ≤ exp (-(j:ℝ)*(1/1024)) := by
    apply Real.exp_le_exp.mpr
    linarith
  exact he.trans (h.trans hq)

theorem klExpCeil40_le_one (j : ℕ) : klExpCeil40 j ≤ 2^40 := by
  apply ceilDivNat_le_of_le_mul (by decide)
  have h := expFixedUpper_le_scale (s:=klExpScale) (b:=klExpStep)
    (by decide) (by decide) j
  exact h.trans (by decide)





def logTermNum (s b i : ℕ) : ℕ := s*b^(2*i+1)
def logTermDen (d i : ℕ) : ℕ := (2*i+1)*d^(2*i+1)

def logFixedMantissa56 (b d : ℕ) : ℕ × ℕ :=
  (2 * ∑ i ∈ Finset.range 20, logTermNum klExpScale b i / logTermDen d i,
   2 * (∑ i ∈ Finset.range 20, ceilDivNat (logTermNum klExpScale b i) (logTermDen d i)) + 1)

private theorem logFixedTerm_sound (s b d i : ℕ) (hd : 0 < d) :
    (((logTermNum s b i / logTermDen d i : ℕ):ℝ)) ≤
      (s:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) ∧
    (s:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) ≤
      ((ceilDivNat (logTermNum s b i) (logTermDen d i) : ℕ):ℝ) := by
  have h := Nat.div_mul_le_self (logTermNum s b i) (logTermDen d i)
  have hd' : 0 < logTermDen d i := by unfold logTermDen; positivity
  have hc := le_ceilDivNat_mul (logTermNum s b i) (logTermDen d i) hd'
  have hden : 0 < (logTermDen d i:ℝ) := by exact_mod_cast hd'
  have ha : (s:ℝ)*(((b:ℝ)/(d:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) =
      ((logTermNum s b i:ℕ):ℝ)/((logTermDen d i:ℕ):ℝ) := by
    have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
    unfold logTermNum logTermDen
    push_cast
    rw [div_pow]
    field_simp [hdp.ne']
  rw [ha]
  constructor
  · apply (le_div_iff₀ hden).2
    exact_mod_cast h
  · apply (div_le_iff₀ hden).2
    exact_mod_cast hc

/-- Fixed-point mantissa log bounds. The exact input ratio b/d must
be in [0,1/3], as for b/d=(m-1)/(m+1) with 1≤m≤2. -/
theorem logFixedMantissa56_sound (b d : ℕ) (hd : 0 < d) (hb : 3*b ≤ d) :
    (((logFixedMantissa56 b d).1:ℕ):ℝ) ≤
      (klExpScale:ℝ)*log ((1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))) ∧
    (klExpScale:ℝ)*log ((1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))) ≤
      (((logFixedMantissa56 b d).2:ℕ):ℝ) := by
  let r : ℝ := (b:ℝ)/(d:ℝ)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hbr : 3*(b:ℝ) ≤ (d:ℝ) := by exact_mod_cast hb
  have hr : r ≤ 1/3 := (div_le_iff₀ hdp).2 (by linarith)
  have hr₁ : r < 1 := by linarith
  have hs : 0 < (klExpScale:ℝ) := by norm_num [klExpScale]
  let P : ℝ := ∑ i ∈ Finset.range 20, r^(2*i+1)/(2*(i:ℝ)+1)
  have hL : (∑ i ∈ Finset.range 20, ((logTermNum klExpScale b i /
      logTermDen d i : ℕ):ℝ)) ≤ (klExpScale:ℝ)*P := by
    dsimp [P]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (logFixedTerm_sound klExpScale b d i hd).1
  have hU : (klExpScale:ℝ)*P ≤ ∑ i ∈ Finset.range 20,
      ((ceilDivNat (logTermNum klExpScale b i) (logTermDen d i) : ℕ):ℝ) := by
    dsimp [P]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (logFixedTerm_sound klExpScale b d i hd).2
  have hl : P ≤ 1/2*log ((1+r)/(1-r)) := Real.sum_range_le_log_div hr₀ hr₁ 20
  have hu : 1/2*log ((1+r)/(1-r)) ≤ P+r^(2*20+1)/(1-r^2) :=
    Real.log_div_le_sum_range_add hr₀ hr₁ 20
  have hsq : r^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hr₀ hr 2
  have hpw : r^(41:ℕ) ≤ (1/3:ℝ)^41 := pow_le_pow_left₀ hr₀ hr 41
  have hrem : (klExpScale:ℝ)*(r^(41:ℕ)/(1-r^2)) ≤ 1/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by nlinarith : 0<1-r^2)).2
    calc
      _ ≤ (klExpScale:ℝ)*(1/3:ℝ)^41 := mul_le_mul_of_nonneg_left hpw hs.le
      _ ≤ 1/2*(8/9:ℝ) := by norm_num [klExpScale]
      _ ≤ _ := by nlinarith
  have hle := mul_le_mul_of_nonneg_left hl hs.le
  have hge := mul_le_mul_of_nonneg_left hu hs.le
  unfold logFixedMantissa56
  dsimp
  push_cast
  change _ ≤ (klExpScale:ℝ)*log ((1+r)/(1-r)) ∧
    (klExpScale:ℝ)*log ((1+r)/(1-r)) ≤ _
  exact ⟨by linarith only [hL,hle],by linarith only [hU,hge,hrem]⟩



/-- Signed dyadic range reduction of the directed integer mantissa bounds. -/
def logFixed56 (b d : ℕ) (e : ℤ) : ℤ × ℤ :=
  let M := logFixedMantissa56 b d
  let C := logFixedMantissa56 1 3
  if 0 ≤ e then ((M.1:ℤ)+e*C.1,(M.2:ℤ)+e*C.2)
  else ((M.1:ℤ)+e*C.2,(M.2:ℤ)+e*C.1)

theorem logFixed56_sound (b d : ℕ) (e : ℤ) (hd : 0 < d) (hb : 3*b ≤ d) :
    let q : ℝ := (1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))*(2:ℝ)^e
    ((logFixed56 b d e).1:ℝ) ≤ (klExpScale:ℝ)*log q ∧
      (klExpScale:ℝ)*log q ≤ ((logFixed56 b d e).2:ℝ) := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hbr : 3*(b:ℝ) ≤ (d:ℝ) := by exact_mod_cast hb
  have hr : (b:ℝ)/(d:ℝ) ≤ 1/3 := (div_le_iff₀ hdp).2 (by linarith)
  have hr₀ : 0 ≤ (b:ℝ)/(d:ℝ) := by positivity
  have hm : 0 < (1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ)) :=
    div_pos (by linarith) (by linarith)
  have hz : 0 < (2:ℝ)^e := zpow_pos (by norm_num) _
  dsimp only
  rw [Real.log_mul hm.ne' hz.ne',Real.log_zpow,mul_add,mul_left_comm (klExpScale:ℝ)]
  have hM := logFixedMantissa56_sound b d hd hb
  have hC := logFixedMantissa56_sound 1 3 (by decide) (by decide)
  have ht : (1+(1:ℝ)/3)/(1-(1:ℝ)/3)=2 := by norm_num
  rw [show ((1:ℕ):ℝ)=1 by norm_num,show ((3:ℕ):ℝ)=3 by norm_num,ht] at hC
  unfold logFixed56
  split_ifs with he
  · have he' : (0:ℝ)≤(e:ℝ) := by exact_mod_cast he
    push_cast
    exact ⟨add_le_add hM.1 (mul_le_mul_of_nonneg_left hC.1 he'),
      add_le_add hM.2 (mul_le_mul_of_nonneg_left hC.2 he')⟩
  · have he' : (e:ℝ)≤0 := by exact_mod_cast (le_of_not_ge he)
    push_cast
    exact ⟨add_le_add hM.1 (mul_le_mul_of_nonpos_left hC.2 he'),
      add_le_add hM.2 (mul_le_mul_of_nonpos_left hC.1 he')⟩

def logFixed40 (b d : ℕ) (e : ℤ) : ℤ × ℤ :=
  let a := logFixed56 b d e
  (a.1/(2^16), -((-a.2)/(2^16)))

/-- Full directed log lattice enclosure, including negative log values. -/
theorem logFixed40_sound (b d : ℕ) (e : ℤ) (hd : 0 < d) (hb : 3*b ≤ d) :
    let q : ℝ := (1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))*(2:ℝ)^e
    ((logFixed40 b d e).1:ℝ) ≤ (2:ℝ)^40*log q ∧
      (2:ℝ)^40*log q ≤ ((logFixed40 b d e).2:ℝ) := by
  let a := logFixed56 b d e
  let q : ℝ := (1+(b:ℝ)/(d:ℝ))/(1-(b:ℝ)/(d:ℝ))*(2:ℝ)^e
  have ht : (a.1:ℝ) ≤ (klExpScale:ℝ)*log q ∧
      (klExpScale:ℝ)*log q ≤ (a.2:ℝ) := logFixed56_sound b d e hd hb
  have hn : (2^16:ℤ) ≠ 0 := by norm_num
  have h₁ := Int.ediv_mul_le a.1 hn
  have h₂ := Int.ediv_mul_le (-a.2) hn
  have hL : ((a.1/(2^16):ℤ):ℝ)*(2:ℝ)^16 ≤ (a.1:ℝ) := by exact_mod_cast h₁
  have hU : -(a.2:ℝ) ≥ (((-a.2)/(2^16):ℤ):ℝ)*(2:ℝ)^16 := by exact_mod_cast h₂
  change ((a.1/(2^16):ℤ):ℝ) ≤ (2:ℝ)^40*log q ∧
      (2:ℝ)^40*log q ≤ ((-((-a.2)/(2^16)):ℤ):ℝ)
  push_cast
  norm_num [klExpScale] at hL hU ht ⊢
  constructor <;> linarith [ht.1,ht.2]


end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

def blockLo : ℕ → ℕ
  | 0 => 1
  | i+1 => min 54999 (blockLo i + blockLo i / 25) + 1

def blockHi (i : ℕ) : ℕ := min 54999 (blockLo i + blockLo i / 25)

set_option maxRecDepth 4096 in
theorem blockLo_finish : blockLo 210 = 55000 := by decide

private theorem blockLo_pos (i : ℕ) : 0 < blockLo i := by
  cases i <;> simp [blockLo]

private theorem block_cover_prefix (m n : ℕ) (hn : 1 ≤ n) (hm : n < blockLo m) :
    ∃ i < m, blockLo i ≤ n ∧ n ≤ blockHi i := by
  induction m with
  | zero => simp [blockLo] at hm; omega
  | succ m ih =>
    by_cases hi : n < blockLo m
    · obtain ⟨i,hi₁,hi₂,hi₃⟩ := ih hi
      exact ⟨i,by omega,hi₂,hi₃⟩
    · exact ⟨m,by omega,le_of_not_gt hi,by
        change n < blockHi m + 1 at hm
        omega⟩

/-- The 210 sample-size blocks cover every eligible positive n. -/
theorem block_cover (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 54999) :
    ∃ i < 210, blockLo i ≤ n ∧ n ≤ blockHi i :=
  block_cover_prefix 210 n hn (by rw [blockLo_finish]; omega)

def intensityCap (i : ℕ) : ℕ :=
  min (blockHi i * 2048) (min (800*4096)
    (400*4096 + ceilDivNat (640000*4096) (blockLo i)))

private theorem intensity_le_cap {i n : ℕ} {p : ℝ}
    (hL : blockLo i ≤ n) (hH : n ≤ blockHi i) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) :
    (n:ℝ)*p ≤ (intensityCap i:ℝ)/4096 := by
  have hL₀ : 0 < (blockLo i:ℝ) := by exact_mod_cast blockLo_pos i
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le hL₀ (by exact_mod_cast hL)
  have hH' : (n:ℝ)≤blockHi i := by exact_mod_cast hH
  have hL' : (blockLo i:ℝ)≤n := by exact_mod_cast hL
  have hhalf : (n:ℝ)*p ≤ (n:ℝ)/2 := by
    have := mul_le_mul_of_nonneg_left hp₂ hn.le
    linarith
  have hv : (n:ℝ)*p*(1-(n:ℝ)*p/(n:ℝ)) ≤ 400 := by
    rw [show (n:ℝ)*p/(n:ℝ)=p by field_simp [hn.ne']]
    exact hvar
  obtain ⟨h800,hex⟩ := sparse_intensity_caps hn (mul_nonneg hn.le hp.le) hhalf hv
  have hceil := le_ceilDivNat_mul (640000*4096) (blockLo i) (blockLo_pos i)
  have hceil' : (640000*4096:ℝ) ≤
      (ceilDivNat (640000*4096) (blockLo i):ℝ)*(blockLo i:ℝ) := by exact_mod_cast hceil
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤640000) hL₀ hL'
  have hd' : 640000/(blockLo i:ℝ) ≤
      (ceilDivNat (640000*4096) (blockLo i):ℝ)/4096 := by
    apply (div_le_div_iff₀ hL₀ (by norm_num)).2
    exact hceil'
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).2
  unfold intensityCap
  push_cast
  apply le_min (by nlinarith)
  apply le_min (by linarith)
  linarith

noncomputable def intensityLo (j : ℕ) : ℝ := ((j-1:ℕ):ℝ)^2/4096
noncomputable def intensityHi (cap j : ℕ) : ℝ := (min (j*j) cap:ℝ)/4096

/-- The squared grid covers the positive intensity domain. Picking a
ceiling makes the top endpoint of the clipped last box valid too. -/
theorem intensity_grid_cover {cap : ℕ} {v : ℝ} (hv : 0 < v)
    (hcap : v ≤ (cap:ℝ)/4096) (h800 : cap ≤ 800*4096) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 1811 ∧ (j-1)^2 < cap ∧
      intensityLo j ≤ v ∧ v ≤ intensityHi cap j := by
  let x := 64 * sqrt v
  let j := ⌈x⌉₊
  have hx : 0 < x := mul_pos (by norm_num) (sqrt_pos.2 hv)
  have hceil : x ≤ (j:ℝ) := Nat.le_ceil x
  have hj : 0 < j := by
    by_contra! hj0
    have hz : j=0 := by omega
    simp [hz] at hceil
    linarith
  have hpv : (((j-1):ℕ):ℝ) < x := by
    rw [Nat.cast_sub (by omega : 1≤j),Nat.cast_one]
    have hh := Nat.ceil_lt_add_one hx.le
    change (j:ℝ) < x+1 at hh
    linarith
  have hx2 : x^2 = 4096*v := by
    unfold x
    nlinarith [sq_sqrt hv.le]
  have hpos : 0 < x+(((j-1):ℕ):ℝ) := by positivity
  have hl : (((j-1):ℕ):ℝ)^2 < x^2 := by
    nlinarith [mul_pos (sub_pos.mpr hpv) hpos]
  have hu := pow_le_pow_left₀ hx.le hceil 2
  rw [hx2] at hl hu
  have hc : (cap:ℝ) ≤ 800*4096 := by exact_mod_cast h800
  have hjMax : j ≤ 1811 := by
    apply Nat.ceil_le.2
    have hy : x^2 < (1811:ℝ)^2 := by rw [hx2]; linarith
    norm_num
    nlinarith
  refine ⟨j,hj,hjMax,?_,?_,?_⟩
  · have h : (((j-1):ℕ):ℝ)^2 < (cap:ℝ) := by linarith
    exact_mod_cast h
  · unfold intensityLo; linarith
  · unfold intensityHi
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).2
    exact le_min (by nlinarith) (by linarith)

noncomputable def rateLo (j : ℕ) : ℝ := if j=10 then 10922/65536 else (j:ℝ)/64
noncomputable def rateHi (j : ℕ) : ℝ := ((j:ℝ)+1)/64

theorem rate_grid_cover {a : ℝ} (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8) :
    ∃ j : ℕ, 10 ≤ j ∧ j ≤ 55 ∧ rateLo j ≤ a ∧ a ≤ rateHi j := by
  let n := ⌈64*a⌉₊
  let j := n-1
  have hn₀ : 11 ≤ n := by
    have h := Nat.le_ceil (64*a)
    change 64*a ≤ (n:ℝ) at h
    by_contra! hlim
    have hh : n ≤ 10 := by omega
    have hh' : (n:ℝ) ≤ 10 := by exact_mod_cast hh
    linarith
  have hn₁ : n ≤ 56 := Nat.ceil_le.2 (by norm_num; linarith)
  have hcast : (j:ℝ)=(n:ℝ)-1 := by
    dsimp [j]; rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hj₀ : 10 ≤ j := by dsimp [j]; omega
  have hj₁ : j ≤ 55 := by dsimp [j]; omega
  refine ⟨j,hj₀,hj₁,?_ ,?_⟩
  · unfold rateLo; split_ifs
    · linarith
    · have hh := Nat.ceil_lt_add_one (by linarith : 0≤64*a)
      change (n:ℝ)<64*a+1 at hh
      linarith
  · unfold rateHi; rw [hcast]
    have hh := Nat.le_ceil (64*a)
    change 64*a≤(n:ℝ) at hh
    linarith




end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

noncomputable def rateBound (a : ℝ) : ℝ := 2/sqrt a-1

noncomputable def censusEnvelope (i j r : ℕ) : ℝ :=
    (∑ k ∈ Finset.range (min (blockHi i) 1599 + 1),
      selfModeCap (blockLo i) k *
      exp (-rateLo r * countKL (blockHi i:ℝ) k
        (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j))))) +
    (1/2:ℝ)^64

/-- Exact finite-index goal. No numerical result is built into this
predicate; a kernel checker will have to establish it. -/
def CensusGuard : Prop := ∀ i < 210, ∀ j : ℕ, 0 < j → j ≤ 1811 →
    (j-1)^2 < intensityCap i → ∀ r : ℕ, 10 ≤ r → r ≤ 55 →
    censusEnvelope i j r ≤ rateBound (rateHi r)

private theorem rateBound_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rateBound b ≤ rateBound a := by
  unfold rateBound
  exact sub_le_sub_right
    (div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 ha) (sqrt_le_sqrt hab)) 1

/-- The exact continuous sparse middle problem reduces to the
specific finite numerical guard used by the integer census. -/
theorem middle_sparse_of_census {n : ℕ} {p a : ℝ} (hn : 0 < n) (hn' : n ≤ 54999)
    (hp : 0 < p) (hp₂ : p ≤ 1/2) (hvar : (n:ℝ)*p*(1-p) ≤ 400)
    (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8) (hguard : CensusGuard) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨i,hi,hL,hH⟩ := block_cover n hn hn'
  have hLambda := intensity_le_cap hL hH hp hp₂ hvar
  have hcap : intensityCap i ≤ 800*4096 := by
    unfold intensityCap
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hcapR : (intensityCap i:ℝ) ≤ 800*4096 := by exact_mod_cast hcap
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨j,hj,hj₁,hjcap,hlo,hhi⟩ :=
    intensity_grid_cover (mul_pos hnr hp) hLambda hcap
  obtain ⟨r,hr,hr₁,hrlo,hrhi⟩ := rate_grid_cover ha ha₁
  have hN : 0 < (blockHi i:ℝ) := lt_of_lt_of_le hnr (by exact_mod_cast hH)
  have hm : min (j*j) (intensityCap i) ≤ blockHi i*2048 :=
    (min_le_right _ _).trans (by unfold intensityCap; exact min_le_left _ _)
  have hmR : (min (j*j) (intensityCap i):ℝ) ≤ (blockHi i:ℝ)*2048 := by exact_mod_cast hm
  have hupper : intensityHi (intensityCap i) j < (blockHi i:ℝ) := by
    unfold intensityHi
    linarith
  have hrl₀ : 0 ≤ rateLo r := by unfold rateLo; split_ifs <;> positivity
  have hp₁ : p < 1 := by linarith
  have hm := binomial_middle_le_block hn hL hH hp hp₁ (by linarith)
    hlo hhi hupper hrl₀ hrlo ha (by linarith)
  exact hm.trans ((hguard i hi j hj hj₁ hjcap r hr hr₁).trans
    (rateBound_antitone (by linarith) hrhi))


end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

theorem log_factorial_eq (n : ℕ) :
    log (n.factorial:ℝ) = ∑ j ∈ Finset.range n, log ((j:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      ih,Finset.sum_range_succ,Nat.cast_succ]
    ring

private theorem choose_log_eq (k l : ℕ) :
    log ((k+l).choose k:ℝ) =
      log ((k+l).factorial:ℝ) - log (k.factorial:ℝ) - log (l.factorial:ℝ) := by
