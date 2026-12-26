import SharpKLAssembledThrough256
import SharpKLInwardFinite257to384Complete
import SharpKLMomentConsequence

namespace SharpKL
open Real Set

/-- For either side of the binomial mean, the uniform sharp 2/e derivative
cap holds for all positive orders up to 384 and all orders from 1024. -/
theorem both_signs_sharp_through384_or_large {n : ℕ} (hn : 0<n)
    (hN : n≤384 ∨ 1024≤n) {p a : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a)≤2/exp 1 := by
  rcases hN with hs|hl
  · by_cases h : n≤256
    · exact both_signs_sharp_through256_or_large hn (.inl h) hp ha
    exact both_signs_sharp_of_inward hn (inward_complete_257to384 ⟨by omega,hs⟩) hp ha
  · exact both_signs_sharp_through256_or_large hn (.inr hl) hp ha

theorem signedMoment_excess_through384_or_large {n : ℕ} (hn : 0<n)
    (hN : n≤384 ∨ 1024≤n) {p t : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (ht : 0≤t) (ht' : t<1) :
    signedMoment n p t≤sharpExcessMajorant (2/exp 1) t :=
  signedMoment_excess_of_cap n p ht ht'
    (fun _ ha => (both_signs_sharp_through384_or_large hn hN hp ha).1)

theorem fullKLMoment_excess_through384_or_large {n : ℕ} (hn : 0<n)
    (hN : n≤384 ∨ 1024≤n) {p t : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (ht : 0≤t) (ht' : t<1) :
    fullKLMoment n p t≤sharpExcessMajorant (4/exp 1) t := by
  rw [show (4:ℝ)/exp 1=2*(2/exp 1) by ring]
  exact fullKLMoment_excess_of_two_caps hn p ht ht'
    (fun _ ha => (both_signs_sharp_through384_or_large hn hN hp ha).1)
    (fun _ ha => (both_signs_sharp_through384_or_large hn hN hp ha).2)

#print axioms both_signs_sharp_through384_or_large
#print axioms signedMoment_excess_through384_or_large
#print axioms fullKLMoment_excess_through384_or_large
end SharpKL
