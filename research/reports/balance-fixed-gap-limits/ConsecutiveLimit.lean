import Mathlib

namespace ConsecutiveLimit

/-- Block the large distance case without extracting a fractional power. -/
theorem small_d {r : ℝ} {d : ℕ} (hr : 0 ≤ r) (h1 : r ≤ 1)
    (hp : r^d ≤ 1/3) (hprev : 1/2 ≤ r^(d-1)) : d ≤ 2 := by
  by_contra h
  have hd : 2*d ≤ 3*(d-1) := by omega
  have hh : r^(3*(d-1)) ≤ r^(2*d) :=
    pow_le_pow_of_le_one hr h1 hd
  rw [show 3*(d-1) = (d-1)*3 by ring, show 2*d = d*2 by ring, pow_mul, pow_mul] at hh
  have hlow : (1/2 : ℝ)^3 ≤ (r^(d-1))^3 := by gcongr
  have hup : (r^d)^2 ≤ (1/3 : ℝ)^2 := by gcongr
  linarith

/-- Degree two and degree four compare using monotonicity of two polynomials. -/
private theorem envelope_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1)
    (k : ℕ) (hk : k = 2 ∨ k = 4) :
    r^k * (1 + (k : ℝ)*(1-r)) ≤ s^k * (1 + (k : ℝ)*(1-s)) := by
  have h0s : 0 ≤ s := hr.trans hrs
  have hsr : 0 ≤ s-r := sub_nonneg.mpr hrs
  have hrr : 0 ≤ 1-r := sub_nonneg.mpr (hrs.trans hs)
  have hss : 0 ≤ 1-s := sub_nonneg.mpr hs
  rcases hk with rfl | rfl
  · change r^2*(1+2*(1-r)) ≤ s^2*(1+2*(1-s))
    have eqn : s^2*(1+2*(1-s))-r^2*(1+2*(1-r)) =
      (s-r)*(3*(r*(1-r)+s*(1-s))+(s-r)^2) := by ring
    rw [← sub_nonneg, eqn]
    positivity
  · change r^4*(1+4*(1-r)) ≤ s^4*(1+4*(1-s))
    rw [← sub_nonneg]
    have eqn : s^4*(1+4*(1-s))-r^4*(1+4*(1-r)) =
      (s-r)*(4*(1-s)*(s^3+s^2*r+s*r^2+r^3) + 4*r^3*(1-r) +
        (s-r)*(s^2+2*s*r+3*r^2)) := by ring
    rw [eqn]
    positivity

/-- At least one condition of a consecutive two-thirds failure must fail in the
symmetric Poisson–gamma limit. Here r is the geometric survival per A-gap. -/
theorem no_limit_failure {r : ℝ} {d : ℕ} (hr : 0 ≤ r) (h1 : r ≤ 1) (hd : 0 < d)
    (hp : r^d ≤ 1/3) (hprev : 1/2 ≤ r^(d-1)) :
    r^(2*d) * (1 + (2*d : ℝ)*(1-r)) < 1/3 := by
  have h := small_d hr h1 hp hprev
  interval_cases d
  · norm_num at hp ⊢
    exact lt_of_le_of_lt (envelope_mono hr hp (by norm_num) 2 (Or.inl rfl)) (by norm_num)
  · norm_num at hp ⊢
    have hh : r ≤ (7/12 : ℝ) := by
      by_contra! hh
      have q : (7/12 : ℝ)^2 < r^2 := by gcongr
      linarith
    exact lt_of_le_of_lt (envelope_mono hr hh (by norm_num) 4 (Or.inr rfl)) (by norm_num)

/-- A rational domination for the mixed gaps one and two. The rate bounds
are 2 and 7/10 in units of the backbone rate. -/
theorem mixed_rate_bound :
    (2*(10/17 : ℝ)^3 - (7/10)*(1/3)^3)/(2-7/10) < 1/3 := by norm_num

theorem two_gap_rate_bound {x : ℝ} (hx : 0 ≤ x)
    (h : (1+x)^2 ≥ 3) : 7/10 ≤ x := by
  by_contra! hn
  have hh : (1+x)^2 < (17/10 : ℝ)^2 := by
    have : 1+x < (17/10 : ℝ) := by linarith
    gcongr
  linarith

#print axioms mixed_rate_bound
#print axioms two_gap_rate_bound
#print axioms no_limit_failure
end ConsecutiveLimit
