import Lean

namespace Retirement.CapFree

def ceilRatio (m r : Nat) : Nat := (m + r - 1) / r

theorem ceilRatio_le_of_le_mul {m r d : Nat} (hr : 0 < r) (h : m ≤ r * d) :
    ceilRatio m r ≤ d := by
  have hlt : m + r - 1 < (d + 1) * r := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d r]
    omega
  have hq := (Nat.div_lt_iff_lt_mul hr).2 hlt
  unfold ceilRatio
  omega

/-- If the r least capacities sum to s and have maximum d, then
    s ≤ r*d. The f other capacities sum to t ≥ f*d. -/
theorem captureAllocationLower {m r f d s t : Nat} (hr : 0 < r)
    (hs : m ≤ s) (hsmall : s ≤ r * d) (hbig : f * d ≤ t)
    (hone : r + f ≤ s + t) :
    max (r + f) (m + f * ceilRatio m r) ≤ s + t := by
  have hq := ceilRatio_le_of_le_mul hr (Nat.le_trans hs hsmall)
  exact Nat.max_le.mpr ⟨hone, Nat.add_le_add hs
    (Nat.le_trans (Nat.mul_le_mul_left f hq) hbig)⟩

theorem balancedSmall {a r b : Nat} (hb : b ≤ r) :
    (r - b) * a + b * (a + 1) = r * a + b := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hb]

theorem captureAllocationAttained {a r b f : Nat} (hb : b ≤ r) :
    (r - b) * a + b * (a + 1) + f * (a + 1) = r * a + b + f * (a + 1) := by
  rw [balancedSmall hb]

theorem le_mul_ceilRatio {m r : Nat} (hr : 0 < r) :
    m ≤ r * ceilRatio m r := by
  unfold ceilRatio
  have hmod := Nat.mod_lt (m+r-1) hr
  have hdecomp := Nat.mod_add_div (m+r-1) r
  omega

theorem ceilRatio_exact {r a : Nat} (hr : 0 < r) :
    ceilRatio (r*a) r = a := by
  apply Nat.le_antisymm (ceilRatio_le_of_le_mul hr (Nat.le_refl _))
  by_cases h : a ≤ ceilRatio (r*a) r
  · exact h
  · have hlt : ceilRatio (r*a) r < a := by omega
    have hm := Nat.mul_lt_mul_of_pos_left hlt hr
    exact False.elim ((Nat.not_lt_of_ge (le_mul_ceilRatio hr)) hm)

theorem ceilRatio_positive_remainder {r a b : Nat} (hr : 0 < r)
    (hbp : 0 < b) (hbr : b < r) : ceilRatio (r*a+b) r = a+1 := by
  apply Nat.le_antisymm
  · apply ceilRatio_le_of_le_mul hr
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · by_cases h : a+1 ≤ ceilRatio (r*a+b) r
    · exact h
    · have hl : ceilRatio (r*a+b) r ≤ a := by omega
      have hm := Nat.le_trans (le_mul_ceilRatio hr) (Nat.mul_le_mul_left r hl)
      omega

theorem exactDivisionAttained {r a f : Nat} (hr : 0 < r) :
    r*a+f*a = r*a+f*ceilRatio (r*a) r := by
  rw [ceilRatio_exact hr]

theorem positiveRemainderAttained {r a b f : Nat} (hr : 0 < r)
    (hbp : 0 < b) (hbr : b < r) :
    (r-b)*a+b*(a+1)+f*(a+1) = r*a+b+f*ceilRatio (r*a+b) r := by
  rw [balancedSmall (Nat.le_of_lt hbr), ceilRatio_positive_remainder hr hbp hbr]

theorem onesAttain {m r f : Nat} (hr : 0 < r) (hm : m ≤ r) :
    max (r+f) (m+f*ceilRatio m r) = r+f := by
  apply Nat.le_antisymm
  · have hq : ceilRatio m r ≤ 1 := ceilRatio_le_of_le_mul hr (by simpa using hm)
    have hbig : m+f*ceilRatio m r ≤ r+f := by
      simpa using Nat.add_le_add hm (Nat.mul_le_mul_left f hq)
    exact Nat.max_le.mpr ⟨Nat.le_refl _,hbig⟩
  · exact Nat.le_max_left _ _

example : max 8 (512 + 2 * ceilRatio 512 6) = 684 := by decide
example : max 64 (512 + 4 * ceilRatio 512 60) = 548 := by decide

#print axioms ceilRatio_le_of_le_mul
#print axioms captureAllocationLower
#print axioms balancedSmall
#print axioms captureAllocationAttained
#print axioms exactDivisionAttained
#print axioms positiveRemainderAttained
#print axioms onesAttain

end Retirement.CapFree
