import Mathlib

open scoped BigOperators
namespace NfaDilationPowers

noncomputable def beta (α : ℝ) : ℝ := 2 / (1 + α)
noncomputable def gamma (α : ℝ) : ℝ := 2*α / (1+α)

theorem exponent_identities {α : ℝ} (hα : 1≤α) :
    0 < beta α ∧ beta α ≤ 1 ∧ 1 ≤ gamma α ∧
    beta α * α=gamma α ∧ gamma α + beta α=2 := by
  have h : 0<1+α := by linarith
  refine ⟨div_pos (by norm_num) h, (div_le_iff₀ h).mpr (by linarith),
    (le_div_iff₀ h).mpr (by linarith),?_,?_⟩
  · unfold beta gamma
    field_simp
  · unfold beta gamma
    field_simp
    ring

/-- Lower envelope: either the base term is large or the dilation cost is
large. The cases m close to n are covered by the 1/2 threshold. -/
theorem lower {α n m c W : ℝ} (hα : 1≤α) (hn : 1≤n) (hm : 0 < m)
    (hc : 0≤c) (hbase : c*m^α ≤ W) (hsquare : (n-m)^2/m ≤ W) :
    min (c/(2:ℝ)^α) (1/2) * n^(gamma α) ≤ W := by
  obtain ⟨hβ,hβ1,hγ,hprod,hsum⟩ := exponent_identities hα
  have hn0 : 0≤n := by linarith
  have hpow : 0 < n^(beta α) := Real.rpow_pos_of_pos (by linarith) _
  have hpow_le : n^(beta α) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn hβ1
  have hpos : 0 < (2:ℝ)^α := Real.rpow_pos_of_pos (by norm_num) _
  by_cases h : n^(beta α)/2 ≤ m
  · have hm' : 0≤n^(beta α)/2 := by positivity
    have hr := Real.rpow_le_rpow hm' h (by linarith : 0 ≤ α)
    have hr' : n^(gamma α)/(2:ℝ)^α ≤ m^α := by
      rw [Real.div_rpow (Real.rpow_nonneg hn0 _) (by norm_num),
        ← Real.rpow_mul hn0,hprod] at hr
      exact hr
    calc
      _ ≤ (c/(2:ℝ)^α)*n^(gamma α) := by
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn0 _)
      _ = c*(n^(gamma α)/(2:ℝ)^α) := by ring
      _ ≤ c*m^α := mul_le_mul_of_nonneg_left hr' hc
      _ ≤ W := hbase
  · have hsmall : m ≤ n/2 := by linarith
    have hdiff : 0≤n-m := by linarith
    have hsq : n^2/4 ≤ (n-m)^2 := by nlinarith
    have hidentity : n^(gamma α)*n^(beta α)=n^2 := by
      rw [← Real.rpow_add (by linarith : 0 < n),hsum, Real.rpow_two]
    have h2 : ((1:ℝ)/2)*n^(gamma α) ≤ (n-m)^2/m := by
      apply (le_div_iff₀ hm).mpr
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge h)
        (Real.rpow_nonneg hn0 (gamma α))
      nlinarith
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn0 _)).trans h2).trans hsquare

/-- Upper envelope from a feasible approximately optimal block count. The
extra linear term accommodates exact integer balancing of free symbols. -/
theorem upper {α n m a A C C' W : ℝ} (hα : 1≤α) (hn : 1≤n) (ha : 0 < a)
    (hA : 0≤A) (hC : 0≤C) (hC' : 0≤C')
    (hlo : a*n^(beta α) ≤ m) (hhi : m ≤ A*n^(beta α))
    (hf : W ≤ C*m^α + C'*(n^2/m+n)) :
    W ≤ (C*A^α+C'*(1/a+1))*n^(gamma α) := by
  obtain ⟨hβ,hβ1,hγ,hprod,hsum⟩ := exponent_identities hα
  have hn0 : 0≤n := by linarith
  have hm : 0 < m := (mul_pos ha (Real.rpow_pos_of_pos (by linarith) _)).trans_le hlo
  have hb : m^α ≤ A^α*n^(gamma α) := by
    have h := Real.rpow_le_rpow hm.le hhi (by linarith : 0≤α)
    rwa [Real.mul_rpow hA (Real.rpow_nonneg hn0 _),← Real.rpow_mul hn0,hprod] at h
  have hiden : n^(gamma α)*n^(beta α)=n^2 := by
    rw [← Real.rpow_add (by linarith : 0 < n),hsum, Real.rpow_two]
  have hd : n^2/m ≤ (1/a)*n^(gamma α) := by
    apply (div_le_iff₀ hm).mpr
    have hp := mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hn0 (gamma α))
    rw [show n^(gamma α)*(a*n^(beta α))=a*(n^(gamma α)*n^(beta α)) by ring,
      hiden] at hp
    calc
      n^2 ≤ (n^(gamma α)*m)/a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hp)
      _ = _ := by ring
  have hg : n ≤ n^(gamma α) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn hγ
  calc
    W ≤ C*m^α+C'*(n^2/m+n) := hf
    _ ≤ C*(A^α*n^(gamma α))+C'*((1/a)*n^(gamma α)+n^(gamma α)) :=
      add_le_add (mul_le_mul_of_nonneg_left hb hC)
        (mul_le_mul_of_nonneg_left (add_le_add hd hg) hC')
    _ = _ := by ring

theorem squares_lower (m : ℕ) (hm : 0 < m) (s : Fin m → ℕ)
    (n : ℝ) (h : n - m = ∑ i, (s i : ℝ)) :
    (n-m)^2/(m:ℝ) ≤ ∑ i, (s i : ℝ)^2 := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [h]
  apply (div_le_iff₀ hmR).mpr
  have he := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
    (f := fun i => (s i : ℝ))
  simpa [mul_comm] using he

theorem exact_balanced_squares (m R : ℕ) (hm : 0 < m) :
    ∃ s : Fin m → ℕ, (∑ i,s i)=R ∧
      (∑ i, (s i : ℝ)^2) ≤ (R:ℝ)^2/m+R := by
  let q := R/m
  let r := R%m
  have hr : r ≤ (Finset.univ : Finset (Fin m)).card := by
    simpa using (Nat.mod_lt R hm).le
  obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq hr
  let s : Fin m → ℕ := fun i => q+if i∈T then 1 else 0
  have hsum : (∑ i,s i)=R := by
    simp only [s,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.sum_ite]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
      nsmul_eq_mul,mul_one,mul_zero,add_zero,hT,Nat.cast_id]
    simpa only [q,r,Nat.add_comm] using Nat.mod_add_div R m
  refine ⟨s,hsum,?_⟩
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hq : (q:ℝ) ≤ (R:ℝ)/m := by
    apply (le_div_iff₀ hmR).mpr
    exact_mod_cast Nat.div_mul_le_self R m
  have hs (i : Fin m) : (s i : ℝ) ≤ (R:ℝ)/m+1 := by
    have H : s i ≤ q+1 := by by_cases hi : i∈T <;> simp [s,hi]
    have H' : (s i : ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast H
    linarith
  calc
    _ ≤ ∑ i : Fin m, ((R:ℝ)/m+1)*(s i : ℝ) :=
      Finset.sum_le_sum (fun i _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hs i) (by positivity))
    _ = ((R:ℝ)/m+1)*(R:ℝ) := by rw [← Finset.mul_sum]; exact_mod_cast congrArg (fun k : ℕ => ((R:ℝ)/m+1)*(k:ℝ)) hsum
    _ = _ := by ring

noncomputable def dilationExponent (k : ℕ) : ℝ :=
  (2:ℝ)^(k+1)/((2:ℝ)^(k+1)-1)

theorem exponent_initial : dilationExponent 0=2 := by norm_num [dilationExponent]

theorem exponent_step (k : ℕ) : gamma (dilationExponent k)=dilationExponent (k+1) := by
  have h2 : (1:ℝ) < 2^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  have he : (2:ℝ)^(k+1+1)=2^(k+1)*2 := pow_succ _ _
  unfold gamma dilationExponent
  rw [he]
  generalize (2:ℝ)^(k+1) = x at h2 ⊢
  have hn : x-1 ≠ 0 := by linarith
  have hn' : 2*x-1 ≠ 0 := by linarith
  have hh : 1+x/(x-1)=(2*x-1)/(x-1) := by field_simp; ring
  rw [hh]
  have hv : (2*x-1)/(x-1) ≠ 0 := div_ne_zero hn' hn
  field_simp

/-- At every exact positive integer output length, an integer block
count within a factor of two of the target scale is available. -/
theorem feasible_blocks {α : ℝ} (hα : 1≤α) (n : ℕ) (hn : 1≤n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
      (1/2:ℝ)*(n:ℝ)^(beta α) ≤ m ∧ (m:ℝ) ≤ (n:ℝ)^(beta α) := by
  have hnR : 1≤(n:ℝ) := by exact_mod_cast hn
  have h := exponent_identities hα
  let T := (n:ℝ)^(beta α)
  have hT : 1≤ T := Real.one_le_rpow hnR h.1.le
  have ht : T ≤ n := by simpa [T] using Real.rpow_le_rpow_of_exponent_le hnR h.2.1
  let m := ⌊T⌋₊
  have hm : 1≤ m := (Nat.one_le_floor_iff T).mpr hT
  have hmR : 1≤(m:ℝ) := by exact_mod_cast hm
  have hf : (m:ℝ) ≤ T := Nat.floor_le (by linarith)
  have hfr : T < (m:ℝ)+1 := Nat.lt_floor_add_one T
  refine ⟨m,by omega,Nat.floor_le_of_le ht,?_,hf⟩
  change (1/2:ℝ)*T ≤ m
  linarith

theorem exact_length_upper {α C : ℝ} (hα : 1≤α) (hC : 0≤C)
    (f : ℕ → ℝ) (hf : ∀ m : ℕ, 0 < m → f m ≤ C*(m:ℝ)^α)
    (n : ℕ) (hn : 1≤n) :
    ∃ (m : ℕ) (s : Fin m → ℕ), 0 < m ∧ m+(∑ i,s i)=n ∧
      f m+(∑ i,(s i : ℝ)^2) ≤ (C+3)*(n:ℝ)^(gamma α) := by
  obtain ⟨m,hm,hml,hlo,hhi⟩ := feasible_blocks hα n hn
  obtain ⟨s,hs,hsq⟩ := exact_balanced_squares m (n-m) hm
  have hnR : 1≤(n:ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hR : ((n-m:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m
  have hR0 : 0 ≤ ((n-m:ℕ):ℝ) := by positivity
  have hsq' : ((n-m:ℕ):ℝ)^2 ≤ (n:ℝ)^2 := by nlinarith
  have hs' : (∑ i,(s i : ℝ)^2) ≤ (n:ℝ)^2/(m:ℝ)+n :=
    hsq.trans (add_le_add (div_le_div_of_nonneg_right hsq' hmR.le) hR)
  have hh := upper hα hnR (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)≤1 by norm_num)
    hC (show (0:ℝ)≤1 by norm_num) hlo (by simpa only [one_mul] using hhi)
    (by simpa only [one_mul] using add_le_add (hf m hm) hs')
  refine ⟨m,s,hm,by omega,?_⟩
  norm_num at hh
  exact hh

theorem exact_length_lower {α c : ℝ} (hα : 1≤α) (hc : 0 < c)
    (f : ℕ → ℝ) (hf : ∀ m : ℕ, 0 < m → c*(m:ℝ)^α ≤ f m)
    (n m : ℕ) (hn : 1≤n) (hm : 0 < m) (s : Fin m → ℕ)
    (hs : m+(∑ i,s i)=n) :
    min (c/(2:ℝ)^α) (1/2)*(n:ℝ)^(gamma α) ≤ f m+(∑ i,(s i : ℝ)^2) := by
  have hnR : 1≤(n:ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsum : (n:ℝ)-m=∑ i,(s i : ℝ) := by
    have H : (m:ℝ)+(∑ i,(s i : ℝ))=n := by exact_mod_cast hs
    linarith
  have hf0 : 0≤f m := (mul_nonneg hc.le (Real.rpow_nonneg hmR.le _)).trans (hf m hm)
  have hg0 : 0 ≤ ∑ i,(s i : ℝ)^2 := by positivity
  exact lower hα hnR hmR hc.le
    ((hf m hm).trans (le_add_of_nonneg_right hg0))
    ((squares_lower m hm s n hsum).trans (le_add_of_nonneg_left hf0))

#print axioms exact_length_upper
#print axioms exact_length_lower
#print axioms feasible_blocks
#print axioms squares_lower
#print axioms exact_balanced_squares
#print axioms exponent_step
#print axioms exponent_identities
#print axioms lower
#print axioms upper
end NfaDilationPowers
