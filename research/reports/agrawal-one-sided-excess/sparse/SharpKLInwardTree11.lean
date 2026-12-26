import SharpKLInwardTree10

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode616 : InwardBoxCertified 4951760157141521099596496896 316912650057057350374175801344 7424 18432 :=
  inwardBox_splitP inwardNode617 inwardNode698

theorem inwardNode588 : InwardBoxCertified 23611832414348226068480 316912650057057350374175801344 7424 18432 :=
  inwardBox_splitP inwardNode589 inwardNode616

theorem inwardNode586 : InwardBoxCertified 8 316912650057057350374175801344 7424 18432 :=
  inwardBox_splitP inwardNode587 inwardNode588

theorem inwardNode460 : InwardBoxCertified 8 316912650057057350374175801344 3200 18432 :=
  inwardBox_splitT inwardNode461 inwardNode586

theorem inwardNode0 : InwardBoxCertified 8 316912650057057350374175801344 16 18432 :=
  inwardBox_splitT inwardNode1 inwardNode460

/-- Sharp inward cap in the compact high-intensity window, using the
388 rectangles of the adaptive certificate. -/
theorem inward_compact_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (ha : 0≤a) (hp : p∈Icc ((2:ℝ)^(-96:ℤ)) (1/2))
    (hσ : a*(n:ℝ)∈Icc (1/4) 288) (hMass : 512≤(n:ℝ)*p) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  apply @inwardNode0 n p a hn ha hMass
  · convert hp using 1 <;> norm_num
  · convert hσ using 1 <;> norm_num

#print axioms inward_compact_sharp
end SharpKL
