import BinomialReflection
import SingleEndpoint

namespace BinomialAngularKL
open Real

private theorem lower_indices_single_zero {n : ℕ} (hn : 0<n) {p : ℝ}
    (hp : 0<p) (hpn : p*(n:ℝ)≤1) :
    lowerIndices n p = {0} := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  ext k
  simp only [lowerIndices, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro h
    have hk : (k:ℝ) < 1 := h.2.trans_le hpn
    have hk' : k < 1 := by exact_mod_cast hk
    omega
  · rintro rfl
    exact ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simpa using mul_pos hp hn'⟩

private theorem tilted_endpoint_zero_rpow {n : ℕ} (hn : 0 < n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) :
    tiltedTerm n p x 0 = ((1-p)^n)^(1-x) := by
  have hq : 0<1-p := sub_pos.mpr hp1
  have hKL : bernKL 0 p = -log (1-p) := by
    unfold bernKL
    simp only [zero_div,zero_mul,sub_zero,one_mul,zero_add]
    rw [log_div one_ne_zero hq.ne',log_one,zero_sub]
  rw [tiltedTerm_eq hn (Nat.zero_le n) hp hp1]
  simp only [Nat.cast_zero, zero_div, Nat.sub_zero, hKL]
  have hm : binMass 0 0 n = 1 := by simp [binMass]
  rw [hm,one_mul,rpow_def_of_pos (pow_pos hq _),log_pow]
  congr 1
  ring

/-- Exact clipped moment when the only tilted count is zero. -/
theorem lowerMoment_eq_single_endpoint {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hpn : p*(n:ℝ)≤1) :
    lowerMoment n p x = 1-(1-p)^n+((1-p)^n)^(1-x) := by
  have hset := lower_indices_single_zero hn hp hpn
  have hsubset : ({0}:Finset ℕ) ⊆ Finset.range (n+1) := by simp
  have hnorm := Finset.sum_sdiff hsubset (f := fun k => binMass p k (n-k))
  rw [binomial_normalized,Finset.sum_singleton] at hnorm
  have hm : binMass p 0 n = (1-p)^n := by simp [binMass]
  unfold lowerMoment
  rw [hset, Finset.sum_singleton, tilted_endpoint_zero_rpow hn hp hp1]
  simp only [Nat.sub_zero, hm] at hnorm
  linarith

/-- Lower branch of Agrawal IV.2 at all admissible tilts for np≤1. -/
theorem agrawal_lower_single_endpoint {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hpn : p*(n:ℝ)≤1) (hx0 : 0≤x) (hx : x<1) :
    lowerMoment n p x ≤ 1/√(1-x) := by
  have hunit : (1:ℝ) ≤ 1/√(1-x) := by
    apply (le_div_iff₀ (sqrt_pos.2 (sub_pos.mpr hx))).2
    rw [one_mul]
    exact (sqrt_le_left (by norm_num : (0:ℝ)≤1)).2 (by linarith)
  rcases eq_or_lt_of_le hp with rfl | hp
  · rwa [lowerMoment_zero]
  rcases eq_or_lt_of_le hp1 with rfl | hp1
  · rwa [lowerMoment_one]
  rw [lowerMoment_eq_single_endpoint hn hp hp1 hpn]
  exact one_endpoint_mgf (sub_pos.mpr hx) (by linarith) (pow_nonneg (by linarith) _)

/-- Upper branch of Agrawal IV.2 at all admissible tilts for n(1−p)≤1. -/
theorem agrawal_upper_single_endpoint {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hpn : (1-p)*(n:ℝ)≤1) (hx0 : 0≤x) (hx : x<1) :
    completeTailMoment n p x (fun k : ℕ => p*n<(k:ℝ)) ≤ 1/√(1-x) := by
  rw [upperMoment_reflection hn]
  exact agrawal_lower_single_endpoint hn (by linarith) (by linarith) hpn hx0 hx

#print axioms lowerMoment_eq_single_endpoint
#print axioms agrawal_lower_single_endpoint
#print axioms agrawal_upper_single_endpoint
end BinomialAngularKL
