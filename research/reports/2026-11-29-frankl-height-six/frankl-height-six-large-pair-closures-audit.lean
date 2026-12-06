import Mathlib

namespace FranklLargeClosure

theorem outsideMissBudget {t g n a b : ℕ}
    (ht : t ≤ a + b) (hc : a ≤ n) (hb : b ≤ 2 * t - g)
    (hg : g ≤ 2 * t) :
    (2 * t - g - b) + g ≤ t + n := by omega

theorem smallMembersCharge {s d k b : ℝ}
    (hs : 0 ≤ s) (hd : 0 < d) (hk : 2*k ≤ d)
    (hm : s*(d-k) ≤ d*b) : s ≤ 2*b := by
  have hl : s*d ≤ 2*(s*(d-k)) := calc
    s*d ≤ s*(2*(d-k)) := mul_le_mul_of_nonneg_left (by linarith) hs
    _ = _ := by ring
  have hr : 2*(s*(d-k)) ≤ (2*b)*d := calc
    2*(s*(d-k)) ≤ 2*(d*b) := by linarith
    _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_right hd).mp (hl.trans hr)

theorem longLineMass {k t g : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t)
    (h : k*t ≤ k*g+(2*t-g)) : t ≤ 2*g := by
  by_contra! h'
  have h₁ := mul_pos (show 0 < k-1 by linarith) (sub_pos.mpr h')
  have h₂ := mul_nonneg (show 0 ≤ k-3 by linarith) ht
  nlinarith

theorem largePlaneMass {k l t g : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (hk : 5*l ≤ k) (h : k*t ≤ k*g+l*(2*t-g)) : 3*t ≤ 4*g := by
  by_contra! h'
  have h₁ := mul_pos (show 0 < k-l by linarith) (sub_pos.mpr h')
  have h₂ := mul_nonneg (show 0 ≤ k-5*l by linarith) ht
  nlinarith

#print axioms outsideMissBudget
#print axioms smallMembersCharge
#print axioms longLineMass
#print axioms largePlaneMass

end FranklLargeClosure
