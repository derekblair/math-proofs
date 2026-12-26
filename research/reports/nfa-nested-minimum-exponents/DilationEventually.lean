import NfaDilationPowers
open scoped BigOperators
namespace DilationEventually
open NfaDilationPowers

/-- An eventual lower bound plus positivity at occupied short lengths yields
one uniform coefficient on all occupied positive lengths. -/
theorem uniform_base {α c : ℝ} (hα : 1 ≤ α) (hc : 0 < c)
    (f : ℕ→ℝ) (occupied : ℕ→Prop) (M : ℕ)
    (hsmall : ∀ m, occupied m → 1 ≤ f m)
    (hlarge : ∀ m : ℕ, M ≤ m → occupied m → c*(m:ℝ)^α ≤ f m) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ m : ℕ, occupied m → c'*(m:ℝ)^α ≤ f m := by
  let B : ℝ := max 1 (M:ℝ)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let c' := min c (1/B^α)
  have hc' : 0 < c' := lt_min hc (div_pos (by norm_num) (Real.rpow_pos_of_pos hB _))
  refine ⟨c',hc',?_⟩
  intro m hOcc
  by_cases h : M ≤ m
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hlarge m h hOcc)
  · have hmB : (m:ℝ) ≤ B := (by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge h)) :
        (m:ℝ) ≤ (M:ℝ)).trans (le_max_right _ _)
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg m) hmB (by linarith : 0 ≤ α)
    calc
      c'*(m:ℝ)^α ≤ (1/B^α)*(m:ℝ)^α :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (1/B^α)*B^α := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 1 := by field_simp
      _ ≤ f m := hsmall m hOcc

/-- Every occupied feasible positive-skeleton allocation, including short
skeletons below the asymptotic base window, has the uniform output lower bound. -/
theorem all_occupied_lower {α c : ℝ} (hα : 1 ≤ α) (hc : 0 < c)
    (f : ℕ→ℝ) (occupied : ℕ→Prop) (M : ℕ)
    (hsmall : ∀ m, occupied m → 1 ≤ f m)
    (hlarge : ∀ m : ℕ, M ≤ m → occupied m → c*(m:ℝ)^α ≤ f m) :
    ∃ a : ℝ, 0 < a ∧ ∀ (n m : ℕ) (s : Fin m→ℕ),
      0 < m → occupied m → m+(∑ i,s i)=n →
      a*(n:ℝ)^(gamma α) ≤ f m+∑ i,(s i:ℝ)^2 := by
  obtain ⟨c',hp,hc'⟩ := uniform_base hα hc f occupied M hsmall hlarge
  refine ⟨min (c'/(2:ℝ)^α) (1/2), lt_min (by positivity) (by norm_num),?_⟩
  intro n m s hm ho hl
  have hn : 1 ≤ n := by omega
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsum : (n:ℝ)-m=∑ i,(s i:ℝ) := by
    have H : (m:ℝ)+(∑ i,(s i:ℝ))=n := by exact_mod_cast hl
    linarith
  exact lower hα hnR hmR hp.le
    ((hc' m ho).trans (le_add_of_nonneg_right (by positivity)))
    ((squares_lower m hm s n hsum).trans (le_add_of_nonneg_left
      (le_trans (by norm_num : (0:ℝ) ≤ 1) (hsmall m ho))))

/-- Exact positive pads. Their squared cost differs from the relaxed
quadratic term only by a controlled linear term. -/
theorem positive_balanced (n m : ℕ) (hm : 0 < m) (h : 2*m ≤ n) :
    ∃ s : Fin m → ℕ, (∀ i, 1 ≤ s i) ∧ m+(∑ i,s i)=n ∧
      (∑ i,(s i:ℝ)^2) ≤ (n:ℝ)^2/m+3*n := by
  obtain ⟨a,ha,hqa⟩ := exact_balanced_squares m (n-2*m) hm
  let s := fun i => a i+1
  have hs : (∑ i,s i)=n-m := by
    simp only [s,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,ha,Nat.cast_id]
    omega
  refine ⟨s,fun i => by simp [s],by omega,?_⟩
  have hcast : (∑ i,(a i:ℝ))=(n-2*m:ℕ) := by exact_mod_cast ha
  have hsq : (∑ i,(s i:ℝ)^2)=(∑ i,(a i:ℝ)^2)+2*(∑ i,(a i:ℝ))+m := by
    simp only [s,Nat.cast_add,Nat.cast_one]
    simp_rw [add_sq, mul_one, one_pow, Finset.sum_add_distrib, Finset.mul_sum]
    simp
  have hR : ((n-2*m:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (2*m)
  have hlin : ((n-2*m:ℕ):ℝ)+(m:ℝ) ≤ n := by
    exact_mod_cast (show n-2*m+m ≤ n by omega)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsq' : ((n-2*m:ℕ):ℝ)^2 ≤ (n:ℝ)^2 := by nlinarith
  have H := div_le_div_of_nonneg_right hsq' hmR.le
  rw [hsq,hcast]
  linarith

/-- For sufficiently large n, choose m=floor(n^beta/2), guaranteeing
positive pad capacity while staying above the base threshold. -/
theorem eventual_blocks {α : ℝ} (hα : 1 ≤ α) (M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, 0 < m ∧ M ≤ m ∧ 2*m ≤ n ∧
      (1/4:ℝ)*(n:ℝ)^(beta α) ≤ (m:ℝ) ∧ (m:ℝ) ≤ (n:ℝ)^(beta α) := by
  obtain ⟨hβ,hβ1,_,_,_⟩ := exponent_identities hα
  let B : ℝ := 4*((M:ℝ)+1)
  have hB : 0 < B := by dsimp [B]; positivity
  let N : ℕ := max 1 ⌈B^(1/beta α)⌉₊
  refine ⟨N,?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hnr : B^(1/beta α) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈B^(1/beta α)⌉₊).trans hn)
  let T := (n:ℝ)^(beta α)
  have hT : B ≤ T := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hB.le _) hnr hβ.le
    rw [← Real.rpow_mul hB.le,show (1/beta α)*beta α=1 by field_simp [hβ.ne'],Real.rpow_one] at h
    exact h
  have ht : T ≤ (n:ℝ) := by simpa [T] using Real.rpow_le_rpow_of_exponent_le hnR hβ1
  let m := ⌊T/2⌋₊
  have hMm : M ≤ m := Nat.le_floor (by dsimp [B] at hT; linarith)
  have hm : 1 ≤ m := (Nat.one_le_floor_iff _).mpr (by dsimp [B] at hT; have := Nat.cast_nonneg (α:=ℝ) M; linarith)
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmf : (m:ℝ) ≤ T/2 := Nat.floor_le (by dsimp [B] at hT; have := Nat.cast_nonneg (α:=ℝ) M; linarith)
  have hmc : T/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have h2m : 2*(m:ℝ) ≤ n := by linarith
  refine ⟨m,by omega,hMm,by exact_mod_cast h2m,?_,?_⟩
  · change (1/4:ℝ)*T ≤ m
    linarith
  · change (m:ℝ) ≤ T
    dsimp [B] at hT
    linarith

theorem eventual_upper {α C : ℝ} (hα : 1 ≤ α) (hC : 0 ≤ C)
    (f : ℕ → ℝ) (occupied : ℕ → Prop) (M : ℕ)
    (hbase : ∀ m : ℕ, M ≤ m → occupied m ∧ f m ≤ C*(m:ℝ)^α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (m : ℕ) (s : Fin m→ℕ),
      0 < m ∧ occupied m ∧ (∀ i, 1 ≤ s i) ∧ m+(∑ i,s i)=n ∧
      f m+(∑ i,(s i:ℝ)^2) ≤ (C+15)*(n:ℝ)^(gamma α) := by
  obtain ⟨N,hN⟩ := eventual_blocks hα M
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨m,hm,hM,hcap,hlo,hhi⟩ := hN n hn
  obtain ⟨s,hs,hl,hq⟩ := positive_balanced n m hm hcap
  obtain ⟨ho,hf⟩ := hbase m hM
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnonneg : 0 ≤ (n:ℝ)^2/(m:ℝ) := by positivity
  have hq' : (∑ i,(s i:ℝ)^2) ≤ 3*((n:ℝ)^2/(m:ℝ)+n) := hq.trans (by linarith)
  have hU := upper hα hnR (show (0:ℝ)<1/4 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)
    hC (show (0:ℝ) ≤ 3 by norm_num) hlo (by simpa only [one_mul] using hhi)
    (add_le_add hf hq')
  refine ⟨m,s,hm,ho,hs,hl,?_⟩
  norm_num at hU
  exact hU

#print axioms eventual_upper
#print axioms all_occupied_lower
#print axioms positive_balanced
#print axioms eventual_blocks
end DilationEventually
