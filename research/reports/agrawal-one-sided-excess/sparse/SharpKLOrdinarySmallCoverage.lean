import SharpKLOrdinarySmallMass
import SharpKLAssembledThrough384

namespace SharpKL
open Real Set

theorem ordinary_moment_complement {n : ℕ} (hn : 0<n) (p : ℝ) :
    fullKLMoment n p = fullKLMoment n (1-p) := by
  funext t
  rw [fullKLMoment_two_signs hn p t, fullKLMoment_two_signs hn (1-p) t]
  rw [lowerSignedMoment_reflect, lowerSignedMoment_reflect]
  rw [show 1-(1-p) = p by ring]
  ring

/-- Ordinary sharp coefficient on the small-minority-mass region, wherever
the signed Inward theorem has already been checked. -/
theorem ordinary_excess_small_mass_through384_or_large {n : ℕ} (hn : 0<n)
    (hN : n≤384 ∨ 1024≤n) {p t : ℝ}
    (hp : 0<p) (hp' : p<1)
    (hB : (n:ℝ)*min p (1-p)≤7/16 ∨
       (2≤n ∧ (n:ℝ)*min p (1-p)≤1/2))
    (ht : 0≤t) (ht' : t<1) :
    fullKLMoment n p t ≤ sharpExcessMajorant (2*log 2) t := by
  have hSide : ∀ (q : ℝ), 0<q → q≤1/2 →
      ((n:ℝ)*q≤7/16 ∨ (2≤n ∧ (n:ℝ)*q≤1/2)) →
      fullKLMoment n q t ≤ sharpExcessMajorant (2*log 2) t := by
    intro q hq hq' hb
    have hqI : q∈Icc (0:ℝ) 1 := ⟨hq.le,by linarith⟩
    apply fullMoment_excess_of_joint_cap hn q ht ht'
    intro a ha
    rw [←fullMoment_normalized_derivative_add hn]
    exact ordinary_joint_cap_small_mass_given_inward hn hq hq' ha hb
      (both_signs_sharp_through384_or_large hn hN hqI ha).1
  by_cases h : p≤1-p
  · exact hSide p hp (by linarith) (by simpa only [min_eq_left h] using hB)
  · rw [ordinary_moment_complement hn p]
    exact hSide (1-p) (by linarith) (by linarith)
      (by simpa only [min_eq_right (le_of_not_ge h)] using hB)

#print axioms ordinary_moment_complement
#print axioms ordinary_excess_small_mass_through384_or_large

end SharpKL
