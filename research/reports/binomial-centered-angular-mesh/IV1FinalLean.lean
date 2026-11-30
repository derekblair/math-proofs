
namespace BinomialAngularKL
open Real

/-- The finite premise of the assembled conjecture. Its evidence is
the kernel-checked cover, not the external generator that proposed it. -/
theorem IV1FiniteSparse_verified : IV1FiniteSparse := by
  have cover : AgrawalIV1.finiteSlabEndpointsCheck 1 5600 AgrawalIV1.mixedSlabEnds1_5599=true :=
    by decide +kernel
  intro n p a hn hnB hp hp2 hvar ha ha1
  exact AgrawalIV1.agrawal_IV1_sparse_finite_of_mixed_slabs
    cover AgrawalIV1.checkedMixedFamily1_5599 hn hnB hp hp2 hvar ha ha1

/-- Agrawal's two-sided binomial KL-MGF conjecture (Conjecture IV.1). -/
theorem agrawal_IV1 {n : ℕ} {p x : ℝ} (hn : 1≤n) (hp : 0≤p) (hp1 : p≤1)
    (hx : 0≤x) (hx1 : x<1) : tiltedSum n p x ≤ 2/sqrt (1-x)-1 :=
  agrawal_IV1_of_finite_sparse IV1FiniteSparse_verified hn hp hp1 hx hx1

#print axioms IV1FiniteSparse_verified
#print axioms agrawal_IV1
end BinomialAngularKL
