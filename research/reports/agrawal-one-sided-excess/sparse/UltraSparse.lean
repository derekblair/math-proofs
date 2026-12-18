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
open Real BinomialAngularKL
noncomputable def normalBinomialTerm (n : ℕ) (p b : ℝ) (k : ℕ) : ℝ :=
  countMass n p k * exp ((1-b)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))
end AgrawalIV1

namespace AgrawalIV1
open Real BinomialAngularKL

theorem countMass_le_intensity_pow {n k : ℕ} {p : ℝ} (hk : k ≤ n) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    countMass n p k ≤ ((n:ℝ)*p)^k := by
  have hkn := Nat.add_sub_of_le hk
  have hc : (n.choose k:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
  unfold countMass binMass
  rw [hkn,mul_pow]
  calc
    _ ≤ (n.choose k:ℝ)*p^k*1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) (by positivity)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hc (pow_nonneg hp k)

theorem normalBinomialTerm_le_mass_rpow {n k : ℕ} {p a : ℝ} (hn : 0<n) (hk : k≤n)
    (hp : 0<p) (hp1 : p<1) (ha : a ≤ 1) :
    normalBinomialTerm n p a k ≤ (countMass n p k)^a := by
  have hkn : k+(n-k)=n := Nat.add_sub_of_le hk
  have hcr : (k:ℝ)+((n-k:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast hkn
  let D := (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p
  let w := countMass n p k
  let q := (k:ℝ)/(n:ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hk)
  have hwp : 0 < w := by
    unfold w countMass binMass
    rw [hkn]
    exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hk) (pow_pos hp _))
      (pow_pos (sub_pos.mpr hp1) _)
  have hmode : countMass n q k ≤ 1 := by
    rw [← countMass_sum n q]
    exact Finset.single_le_sum (fun i _ => countMass_nonneg n i hq hq1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have htilt := binomial_tilt p 1 k (n-k) hp hp1 (hkn.symm ▸ hn)
  simp only [hcr,one_mul,sub_self,neg_zero,zero_mul,exp_zero,mul_one] at htilt
  have H : w*exp D ≤ 1 := by
    unfold w D countMass
    rw [htilt]
    exact hmode
  have hlog : log w+D ≤ 0 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_add,Real.exp_log hwp,Real.exp_zero]
    exact H
  change w*exp ((1-a)*D) ≤ w^a
  have hle := mul_nonneg (sub_nonneg.mpr ha) (show 0≤ -(log w+D) by linarith)
  calc
    _ = exp (log w+(1-a)*D) := by rw [Real.exp_add,Real.exp_log hwp]
    _ ≤ exp (log w*a) := Real.exp_le_exp.mpr (by nlinarith only [hle])
    _ = _ := (Real.rpow_def_of_pos hwp a).symm

theorem normalBinomialTerm_le_intensity_pow {n k : ℕ} {p a : ℝ} (hn : 0 < n) (hk : k ≤ n)
    (hp : 0 < p) (hp1 : p < 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    normalBinomialTerm n p a k ≤ (((n:ℝ)*p)^a)^k := by
  refine (normalBinomialTerm_le_mass_rpow hn hk hp hp1 ha1).trans ?_
  have H := Real.rpow_le_rpow (countMass_nonneg n k hp.le hp1.le)
    (countMass_le_intensity_pow hk hp.le hp1.le) ha
  refine H.trans_eq ?_
  have hq : 0 ≤ (n:ℝ)*p := by positivity
  rw [← Real.rpow_natCast_mul hq,← Real.rpow_mul_natCast hq]
  congr 1
  ring

#print axioms countMass_le_intensity_pow
#print axioms normalBinomialTerm_le_intensity_pow
end AgrawalIV1


namespace AgrawalIV1
open BinomialAngularKL
open Real
open scoped BigOperators

noncomputable def signedMoment (n : ℕ) (p a : ℝ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range (n+1), if P k then normalBinomialTerm n p a k else countMass n p k


end AgrawalIV1

namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

noncomputable def signedHighMoment (n : ℕ) (p x : ℝ) : ℝ :=
  signedMoment n p (1-x) (fun k => (n:ℝ)*p < (k:ℝ))


end AgrawalIV1

namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

theorem signedHighMoment_le_geometric {n : ℕ} {p a z : ℝ} (hn : 0<n)
    (hp : 0<p) (hp1 : p<1) (ha : 0≤a) (ha1 : a≤1)
    (hz : 0 ≤ z) (hz' : z<1) (hqz : ((n:ℝ)*p)^a ≤ z) :
    signedHighMoment n p (1-a) ≤ 1+z/(1-z) := by
  classical
  have hq : 0 < (n:ℝ)*p := mul_pos (by exact_mod_cast hn) hp
  let f (k : ℕ) := if k=0 then (0:ℝ) else z^k
  have hpnt (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      (if (n:ℝ)*p < (k:ℝ) then normalBinomialTerm n p a k else countMass n p k)
        ≤ countMass n p k + f k := by
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have hm := countMass_nonneg n k hp.le hp1.le
    by_cases h : (n:ℝ)*p < (k:ℝ)
    · have hkz : k ≠ 0 := by rintro rfl; simp at h; linarith
      simp only [h,if_true,f,hkz,if_false]
      have H := normalBinomialTerm_le_intensity_pow hn hkn hp hp1 ha ha1
      exact H.trans ((pow_le_pow_left₀ (by positivity) hqz _).trans (le_add_of_nonneg_left hm))
    · simp only [h,if_false]
      exact le_add_of_nonneg_right (by unfold f; split <;> positivity)
  have H := Finset.sum_le_sum hpnt
  rw [Finset.sum_add_distrib,countMass_sum] at H
  unfold signedHighMoment signedMoment
  rw [sub_sub_cancel]
  refine H.trans (add_le_add le_rfl ?_)
  have hf : (∑ k ∈ Finset.range (n+1), f k) = z*(∑ k ∈ Finset.range n, z^k) := by
    rw [Finset.sum_range_succ' f n,Finset.mul_sum]
    simp only [f,add_zero,if_true]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Nat.succ_ne_zero,pow_succ,mul_comm]
  rw [hf]
  apply (le_div_iff₀ (sub_pos.mpr hz')).2
  rw [mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_right hz (by linarith [pow_nonneg hz n])

theorem signedHighMoment_ultrasparse_anchor {n : ℕ} {p : ℝ}
    (hn : 0<n) (hp : 0<p) (hp1 : p<1)
    (hq : ((n:ℝ)*p)^((7:ℝ)/8) ≤ 1/32) :
    signedHighMoment n p (1/8) ≤ 17/16 := by
  have H := signedHighMoment_le_geometric (a:=7/8) (z:=1/32) hn hp hp1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq
  rw [show (1:ℝ)-7/8=1/8 by norm_num] at H
  exact H.trans (by norm_num)

#print axioms signedHighMoment_le_geometric
#print axioms signedHighMoment_ultrasparse_anchor
end AgrawalIV1


namespace AgrawalIV1
open Real Set
open scoped BigOperators

theorem half_exponent_target_le {x : ℝ} (_hx : 0 ≤ x) (hx1 : x < 1) :
    1+x/2 ≤ 1/sqrt (1-x) := by
  have hp : 0 < sqrt (1-x) := sqrt_pos.2 (by linarith)
  have hi := sq_sqrt (show 0 ≤ 1-x by linarith)
  apply (le_div_iff₀ hp).2
  have hf := mul_nonneg (sq_nonneg (sqrt (1-x)-1)) (show 0 ≤ sqrt (1-x)+2 by positivity)
  nlinarith only [hf,hi,congrArg (fun y : ℝ => sqrt (1-x)*y) hi]
  
theorem one_sided_small_tilt_of_anchor {ι : Type*} (S : Finset ι) {w Y : ι → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/8) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hmass : ∑ k ∈ S, w k = 1)
    (hanchor : ∑ k ∈ S, w k*exp (Y k/8) ≤ 17/16) :
    (∑ k ∈ S, w k*exp (x*Y k)) ≤ 1/sqrt (1-x) := by
  let a : ℝ := 1-8*x
  let b : ℝ := 8*x
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hpt (k : ι) (hk : k ∈ S) :
      w k*exp (x*Y k) ≤ a*w k+b*(w k*exp (Y k/8)) := by
    have h := convexOn_exp.2 (show (0:ℝ) ∈ (Set.univ : Set ℝ) by trivial)
      (show Y k/8 ∈ (Set.univ : Set ℝ) by trivial) ha hb hab
    change exp (a*0+b*(Y k/8)) ≤ a*exp 0+b*exp (Y k/8) at h
    rw [show a*0+b*(Y k/8)=x*Y k by dsimp [b]; ring,exp_zero,mul_one] at h
    have H := mul_le_mul_of_nonneg_left h (hw k hk)
    convert H using 1
    ring
  have h := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hmass,mul_one] at h
  have hB := mul_le_mul_of_nonneg_left hanchor hb
  refine le_trans ?_ (half_exponent_target_le hx (by linarith))
  dsimp [a,b] at h hB
  linarith only [h,hB]

#print axioms one_sided_small_tilt_of_anchor
end AgrawalIV1

namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators
private theorem signedHighMoment_eq_sum (n : ℕ) (p x : ℝ) :
    signedHighMoment n p x =
      ∑ k ∈ Finset.range (n+1), countMass n p k *
        exp (x*(if (n:ℝ)*p < (k:ℝ) then (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p else 0)) := by
  unfold signedHighMoment signedMoment
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : (n:ℝ)*p < (k:ℝ)
  · simp only [h,if_true,normalBinomialTerm,sub_sub_cancel]
  · simp only [h,if_false,mul_zero,exp_zero,mul_one]

end AgrawalIV1

namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

theorem signedHighMoment_ultrasparse {n : ℕ} {p x : ℝ} (hn : 0<n)
    (hp : 0<p) (hp1 : p<1) (hx : 0≤x) (hx' : x≤168/169)
    (hq : (n:ℝ)*p ≤ (1/32:ℝ)^169) :
    signedHighMoment n p x ≤ 1/sqrt (1-x) := by
  have hb {a : ℝ} (ha : 1/169 ≤ a) : ((n:ℝ)*p)^a ≤ 1/32 := by
    have H := Real.rpow_le_rpow (show 0 ≤ (n:ℝ)*p by positivity) hq (by linarith : 0≤a)
    rw [← Real.rpow_natCast_mul (by norm_num) 169 a] at H
    refine H.trans ?_
    have K := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/32) (by norm_num)
      (show (1:ℝ) ≤ (169:ℕ)*a by push_cast; linarith)
    simpa using K
  by_cases h : 1/8 ≤ x
  · have H := signedHighMoment_le_geometric (a:=1-x) (z:=1/32) hn hp hp1
      (by linarith) (by linarith) (by norm_num) (by norm_num) (hb (by linarith))
    rw [sub_sub_cancel] at H
    exact H.trans ((by norm_num at *; linarith only [h] : (1:ℝ)+ (1/32)/(1-1/32) ≤ 1+x/2).trans
      (half_exponent_target_le hx (by linarith)))
  · have hA := signedHighMoment_ultrasparse_anchor hn hp hp1 (hb (by norm_num))
    rw [signedHighMoment_eq_sum] at hA ⊢
    apply one_sided_small_tilt_of_anchor _ hx (le_of_not_ge h)
      (fun k _ => countMass_nonneg n k hp.le hp1.le) (countMass_sum n p)
    have he (v : ℝ) : (1/8:ℝ)*v = v/8 := by ring
    simpa only [he] using hA

#print axioms signedHighMoment_ultrasparse
end AgrawalIV1


namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

theorem signedMoment_eq_one_add_excess (n : ℕ) (p a : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    signedMoment n p a P = 1+∑ k ∈ Finset.range (n+1),
      (if P k then normalBinomialTerm n p a k-countMass n p k else 0) := by
  classical
  unfold signedMoment
  rw [← countMass_sum n p,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : P k <;> simp [h] <;> ring

theorem small_intensity_lower_anchor {n : ℕ} {p : ℝ}
    (hn : 0<n) (hp : 0<p) (hp1 : p<1) (hq : (n:ℝ)*p≤1/64) :
    signedMoment n p (7/8) (fun k : ℕ => (k:ℝ)<(n:ℝ)*p) ≤ 17/16 := by
  classical
  have hqn : 0<(n:ℝ)*p := mul_pos (by exact_mod_cast hn) hp
  have hh (k : ℕ) : (k:ℝ)<(n:ℝ)*p ↔ k=0 := by
    constructor
    · intro h
      by_contra h0
      have h1 : (1:ℝ)≤k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      linarith
    · rintro rfl
      exact_mod_cast hqn
  rw [signedMoment_eq_one_add_excess]
  simp_rw [hh]
  rw [Finset.sum_eq_single 0]
  · simp only [if_true]
    have H := normalBinomialTerm_le_mass_rpow (a:=7/8) hn (Nat.zero_le n) hp hp1 (by norm_num)
    have hzero : countMass n p 0 = (1-p)^n := by simp [countMass,binMass]
    rw [hzero] at H ⊢
    have hle : ((1-p)^n)^((7:ℝ)/8) ≤ 1 := by
      have H' := Real.rpow_le_rpow (by positivity : 0≤(1-p)^n)
        (pow_le_one₀ (show 0≤1-p by linarith) (by linarith)) (by norm_num : (0:ℝ)≤7/8)
      simpa only [Real.one_rpow] using H'
    have hber := one_add_mul_le_pow (a:=-p) (by linarith) n
    rw [show 1+ -p=1-p by ring] at hber
    linarith only [H,hle,hber,hq]
  · intro k _ hk
    simp [hk]
  · intro hz
    exact False.elim (hz (Finset.mem_range.2 (Nat.succ_pos _)))

theorem small_intensity_upper_anchor {n : ℕ} {p : ℝ}
    (hn : 0<n) (hp : 0<p) (hp1 : p<1) (hq : (n:ℝ)*p≤1/64) :
    signedHighMoment n p (1/8) ≤ 17/16 := by
  apply signedHighMoment_ultrasparse_anchor hn hp hp1
  have H := Real.rpow_le_rpow (show 0≤(n:ℝ)*p by positivity) hq (by norm_num : (0:ℝ)≤7/8)
  refine H.trans ?_
  rw [show (1/64:ℝ)=(1/2:ℝ)^6 by norm_num,← Real.rpow_natCast_mul (by norm_num) 6 (7/8)]
  have K := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (show ((5:ℕ):ℝ) ≤ (6:ℕ)*(7/8:ℝ) by norm_num)
  rw [Real.rpow_natCast] at K
  norm_num at K ⊢
  exact K

#print axioms small_intensity_lower_anchor
#print axioms small_intensity_upper_anchor
end AgrawalIV1

namespace AgrawalIV1
open Real BinomialAngularKL

/-- At x=1/8 a tilted binomial mass can be compared by integers,
without a certified implementation of logarithms or exponentials. -/
theorem anchor_weight_eighth {n k : ℕ} {p : ℝ} (hn : 0<n) (hk : k≤n)
    (hp : 0<p) (hp1 : p<1) :
    (normalBinomialTerm n p (7/8) k)^8 =
      countMass n ((k:ℝ)/(n:ℝ)) k * (countMass n p k)^7 := by
  have hkn : k+(n-k)=n := Nat.add_sub_of_le hk
  have hcr : (k:ℝ)+((n-k:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast hkn
  let D := (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p
  let w := countMass n p k
  have htilt := binomial_tilt p 1 k (n-k) hp hp1 (hkn.symm ▸ hn)
  simp only [hcr,one_mul,sub_self,neg_zero,zero_mul,exp_zero,mul_one] at htilt
  have hm : w*exp D = countMass n ((k:ℝ)/(n:ℝ)) k := htilt
  change (w*exp ((1-7/8)*D))^8 = _
  rw [mul_pow,←Real.exp_nat_mul,show ((8:ℕ):ℝ)*((1-7/8)*D)=D by norm_num <;> ring,←hm]
  ring

#print axioms anchor_weight_eighth
end AgrawalIV1
