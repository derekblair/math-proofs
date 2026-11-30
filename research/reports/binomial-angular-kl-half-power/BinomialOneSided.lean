import BinomialWholeBound
import LeftEnvelope

namespace BinomialAngularKL
open MeasureTheory Real Set
open scoped BigOperators

noncomputable def lowerIndices (n : ℕ) (p : ℝ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun k : ℕ => (k:ℝ) < p*n

noncomputable def lowerMoment (n : ℕ) (p x : ℝ) : ℝ :=
  (∑ k ∈ lowerIndices n p, tiltedTerm n p x k) +
    ∑ k ∈ (Finset.range (n+1)) \ lowerIndices n p, binMass p k (n-k)

theorem binomial_normalized (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n+1), binMass p k (n-k) = 1 := by
  calc
    _ = (p+(1-p))^n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k hk
      have h : k≤n := by have := Finset.mem_range.mp hk; omega
      rw [binMass,Nat.add_sub_of_le h]
      ring
    _ = _ := by simp

private theorem lower_partition {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    lowerIndices n p =
      insert 0 ((Finset.Ioo 0 n).filter fun k : ℕ => (k:ℝ)<p*n) := by
  ext k
  simp only [lowerIndices,Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  constructor
  · rintro ⟨hk,hc⟩
    by_cases h : k=0
    · exact Or.inl h
    · apply Or.inr
      have hl : (k:ℝ)<n := hc.trans (by nlinarith)
      exact ⟨⟨Nat.pos_of_ne_zero h,by exact_mod_cast hl⟩,hc⟩
  · rintro (rfl | ⟨⟨h0,h1⟩,h2⟩)
    · exact ⟨Nat.succ_pos _,by simp; positivity⟩
    · exact ⟨h1.trans (Nat.lt_succ_self _),h2⟩

private theorem lower_interior_le {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    ∑ k ∈ (Finset.Ioo 0 n).filter (fun k : ℕ => (k:ℝ)<p*n), tiltedTerm n p x k ≤
      √π+1/√(2*(1-x)) := by
  let inds := (Finset.Ioo 0 n).filter fun k : ℕ => (k:ℝ)<p*n
  let A := √(2*(n:ℝ)/π)
  let a := (1-x)*(n:ℝ)
  let c := angularMesh n
  let b := angle p
  let val := fun k : ℕ => A*exp (-a*bernKL ((k:ℝ)/n) p)
  let f := fun t : ℝ => A*leftEnvelope a c b t
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := mul_pos (sub_pos.mpr hx) hn'
  have hc : 0 ≤ c := by dsimp [c,angularMesh]; positivity
  have hAn : 0 ≤ A := sqrt_nonneg _
  have hf : IntegrableOn f (leftDomain c b) :=
    (leftEnvelope_integrable (b:=b) ha hc).const_mul A
  have hpw : ∀ k ∈ inds, tiltedTerm n p x k ≤ val k * volume.real (outwardCell n k) := by
    intro k hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1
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
  have hpair : ∀ k ∈ inds, ∀ t ∈ outwardCell n k, t∈leftDomain c b ∧ val k ≤ f t := by
    intro k hk t ht
    obtain ⟨hm,hk'⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hm
    have hq : 0<(k:ℝ)/n := div_pos (by exact_mod_cast hk0) hn'
    have hq1 : (k:ℝ)/n<1 := (div_lt_one hn').2 (by exact_mod_cast hkn)
    have hy : angularGrid n k ≤ b := by
      exact angle_mono ((div_le_iff₀ hn').2 hk'.le)
    have h := lower_grid_domination ha.le
      (outwardCell_center_proximity hk0 hkn ht) hy
      (bernKL_ge_angle_sq hp hp1 hq hq1)
    exact ⟨h.1,mul_le_mul_of_nonneg_left h.2 hAn⟩
  have hbnd := disjoint_cell_sum_le_integral volume inds (outwardCell n)
    (leftDomain c b) f val (tiltedTerm n p x) hf
    (fun t => mul_nonneg hAn (exp_nonneg _))
    (fun i _ => outwardCell_measurable n i)
    (fun i _ j _ hij => outwardCell_pairwise n hij)
    (fun k hk t ht => (hpair k hk t ht).1)
    (fun i _ => outwardCell_finite n i) hpw
    (fun k hk t ht => (hpair k hk t ht).2)
  apply hbnd.trans_eq
  dsimp [f]
  rw [integral_const_mul,leftEnvelope_integral ha hc]
  exact leftEnvelope_constants (sub_pos.mpr hx) hn'

theorem binomial_lower_bound {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    lowerMoment n p x ≤ 2+√π+1/√(2*(1-x)) := by
  classical
  have hb :
      ∑ k ∈ Finset.range (n+1) \ lowerIndices n p, binMass p k (n-k) ≤ 1 := by
    rw [← binomial_normalized n p]
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    intro i _ _
    unfold binMass
    positivity
  unfold lowerMoment
  rw [lower_partition hn hp hp1,Finset.sum_insert (by simp)]
  rw [lower_partition hn hp hp1] at hb
  linarith [endpoint_zero_le hn hp hp1 hx,lower_interior_le hn hp hp1 hx]

/-- End-to-end one-sided finite original inequality on the Gaussian cutoff range. -/
theorem agrawal_lower_near_one {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx0 : 168/169≤x) (hx : x<1) :
    lowerMoment n p x ≤ 1/√(1-x) :=
  (binomial_lower_bound hn hp hp1 hx).trans
    (one_sided_cutoff (sub_pos.mpr hx) (by linarith))

#print axioms binomial_normalized
#print axioms binomial_lower_bound
#print axioms agrawal_lower_near_one
end BinomialAngularKL
