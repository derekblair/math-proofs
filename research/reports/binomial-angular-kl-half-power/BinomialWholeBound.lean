import OutwardCells
import KLAngle
import CellDomination
import Envelope
import Cutoffs

namespace BinomialAngularKL
open MeasureTheory Real Set
open scoped BigOperators

noncomputable def tiltedTerm (n : ℕ) (p x : ℝ) (k : ℕ) : ℝ :=
  binMass p k (n-k)*exp (x*(n:ℝ)*bernKL ((k:ℝ)/n) p)

noncomputable def tiltedSum (n : ℕ) (p x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), tiltedTerm n p x k

theorem tiltedTerm_eq {n k : ℕ} (hn : 0<n) (hk : k≤n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) :
    tiltedTerm n p x k =
      binMass ((k:ℝ)/n) k (n-k)*exp (-(1-x)*(n:ℝ)*bernKL ((k:ℝ)/n) p) := by
  have hs : k+(n-k)=n := Nat.add_sub_of_le hk
  have hc : (k:ℝ)+((n-k:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast hs
  have h := binomial_tilt p x k (n-k) hp hp1 (hs.symm ▸ hn)
  simpa [tiltedTerm,hc] using h

private theorem bernKL_zero {p : ℝ} (_hp : 0<p) (hp1 : p<1) :
    bernKL 0 p = -log (1-p) := by
  unfold bernKL
  simp only [zero_div,zero_mul,sub_zero,one_mul,zero_add]
  rw [log_div one_ne_zero (sub_ne_zero.mpr hp1.ne'),log_one,zero_sub]

private theorem bernKL_one {p : ℝ} (hp : 0<p) (_hp1 : p<1) :
    bernKL 1 p = -log p := by
  unfold bernKL
  simp only [one_mul,sub_self,zero_div,zero_mul,add_zero]
  rw [log_div one_ne_zero hp.ne',log_one,zero_sub]

theorem endpoint_zero_le {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) : tiltedTerm n p x 0 ≤ 1 := by
  rw [tiltedTerm_eq hn (Nat.zero_le n) hp hp1]
  simp only [Nat.cast_zero, zero_div, Nat.sub_zero, bernKL_zero hp hp1]
  have hmass : binMass 0 0 n = 1 := by simp [binMass]
  rw [hmass,one_mul]
  apply exp_le_one_iff.mpr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0≤-log (1-p) := neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn'.le) hl

private theorem endpoint_top_le {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) : tiltedTerm n p x n ≤ 1 := by
  rw [tiltedTerm_eq hn le_rfl hp hp1]
  have hc : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_self hc.ne',bernKL_one hp hp1,Nat.sub_self]
  have hmass : binMass 1 n 0 = 1 := by simp [binMass]
  rw [hmass,one_mul]
  apply exp_le_one_iff.mpr
  have hl : 0≤-log p := neg_nonneg.mpr (log_nonpos hp.le hp1.le)
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le) hl

private theorem interior_sum_le {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    ∑ k ∈ Finset.Ioo 0 n, tiltedTerm n p x k ≤ √π+√(2/(1-x)) := by
  let A := √(2*(n:ℝ)/π)
  let a := (1-x)*(n:ℝ)
  let c := angularMesh n
  let b := angle p
  let val := fun k : ℕ => A*exp (-a*bernKL ((k:ℝ)/n) p)
  let f := fun t : ℝ => A*gaussianEnvelope a c b t
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := mul_pos (sub_pos.mpr hx) hn'
  have hc : 0 ≤ c := by dsimp [c,angularMesh]; positivity
  have hAn : 0 ≤ A := sqrt_nonneg _
  have hf : Integrable f :=
    (gaussianEnvelope_integrable (b:=b) ha hc).const_mul A
  have hfdom : IntegrableOn f Set.univ := hf.integrableOn
  have hpw :
      ∀ k ∈ Finset.Ioo 0 n, tiltedTerm n p x k ≤ val k * volume.real (outwardCell n k) := by
    intro k hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hk
    have hs : k+(n-k)=n := Nat.add_sub_of_le hkn.le
    have hc' : (1:ℝ)-(k:ℝ)/n = ((n-k:ℕ):ℝ)/n := by
      rw [Nat.cast_sub hkn.le]
      field_simp [hn'.ne']
    have hw : binMass ((k:ℝ)/n) k (n-k) ≤ A*volume.real (outwardCell n k) := by
      unfold binMass
      rw [hs,hc']
      exact outwardCell_weight hk0 hkn
    rw [tiltedTerm_eq hn hkn.le hp hp1]
    dsimp [val,a]
    have he : -(1-x)*(n:ℝ)*bernKL ((k:ℝ)/n) p =
        -((1-x)*(n:ℝ))*bernKL ((k:ℝ)/n) p := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right hw (exp_nonneg _)).trans_eq (by ring)
  have hdom : ∀ k ∈ Finset.Ioo 0 n, ∀ t ∈ outwardCell n k, val k ≤ f t := by
    intro k hk t ht
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hk
    have hq : 0<(k:ℝ)/n := div_pos (by exact_mod_cast hk0) hn'
    have hq1 : (k:ℝ)/n<1 := (div_lt_one hn').2 (by exact_mod_cast hkn)
    apply mul_le_mul_of_nonneg_left _ hAn
    exact gaussianEnvelope_le_of_near ha.le (outwardCell_center_proximity hk0 hkn ht)
      (bernKL_ge_angle_sq hp hp1 hq hq1)
  have hbnd := disjoint_cell_sum_le_integral volume (Finset.Ioo 0 n) (outwardCell n)
    Set.univ f val (tiltedTerm n p x) hfdom
    (fun t => mul_nonneg hAn (exp_nonneg _))
    (fun i _ => outwardCell_measurable n i)
    (fun i _ j _ hij => outwardCell_pairwise n hij)
    (fun _ _ => Set.subset_univ _)
    (fun i _ => outwardCell_finite n i) hpw hdom
  apply hbnd.trans_eq
  rw [setIntegral_univ]
  dsimp [f]
  rw [integral_const_mul,gaussianEnvelope_integral ha hc]
  exact gaussianEnvelope_constants (sub_pos.mpr hx) hn'

/-- Uniform finite-sample bound for the two-sided binomial KL moment.
The tilted likelihood sum is its exact usual finite binomial mass formula. -/
theorem binomial_whole_bound {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    tiltedSum n p x ≤ 2+√π+√(2/(1-x)) := by
  have he : Finset.range (n+1) = insert n (insert 0 (Finset.Ioo 0 n)) := by
    ext k
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
    omega
  unfold tiltedSum
  rw [he,Finset.sum_insert (by simp [hn.ne']),Finset.sum_insert (by simp)]
  linarith [endpoint_zero_le hn hp hp1 hx,endpoint_top_le hn hp hp1 hx,
    interior_sum_le hn hp hp1 hx]

theorem tiltedSum_zero (n : ℕ) (x : ℝ) : tiltedSum n 0 x = 1 := by
  unfold tiltedSum
  rw [Finset.sum_eq_single (0:ℕ)]
  · simp [tiltedTerm,binMass,bernKL]
  · intro i hi hne
    simp [tiltedTerm,binMass,zero_pow hne]
  · simp

theorem tiltedSum_one (n : ℕ) (x : ℝ) : tiltedSum n 1 x = 1 := by
  by_cases hn : n=0
  · subst n
    simp [tiltedSum,tiltedTerm,binMass]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  unfold tiltedSum
  rw [Finset.sum_eq_single n]
  · simp [tiltedTerm,binMass,bernKL,div_self hn']
  · intro i hi hne
    have hle : i<n := by
      have h := Finset.mem_range.mp hi
      omega
    have h : n-i≠0 := by omega
    simp [tiltedTerm,binMass,zero_pow h]
  · simp

theorem binomial_whole_bound_closed {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hx : x<1) :
    tiltedSum n p x ≤ 2+√π+√(2/(1-x)) := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · rw [tiltedSum_zero]
    have h := sqrt_nonneg (2/(1-x))
    linarith [sqrt_nonneg π]
  rcases eq_or_lt_of_le hp1 with rfl | hp1
  · rw [tiltedSum_one]
    have h := sqrt_nonneg (2/(1-x))
    linarith [sqrt_nonneg π]
  exact binomial_whole_bound hn hp hp1 hx

/-- End-to-end finite original two-sided inequality on the Gaussian
cutoff range. Stronger interval-certified cutoffs are separate reports. -/
theorem agrawal_two_sided_near_one {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hx0 : 80/81≤x) (hx : x<1) :
    tiltedSum n p x ≤ 2/√(1-x)-1 :=
  (binomial_whole_bound_closed hn hp hp1 hx).trans
    (two_sided_cutoff (sub_pos.mpr hx) (by linarith))

#print axioms binomial_whole_bound
#print axioms binomial_whole_bound_closed
#print axioms agrawal_two_sided_near_one
end BinomialAngularKL
