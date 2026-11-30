# Weighted sparse transfer from sample size 5,600

For the literal two-sided binomial KL moment, Lean verifies the IV.1 bound
for every (n\ge5600), (0<p\le1/2), (np(1-p)\le400), and
(1/8\le x\le5/6). The theorem is
`agrawal_IV1_sparse_from_5600` in [`PoissonSparse5600.lean`](PoissonSparse5600.lean).
The previous unconditional Lean cutoff was 16,000.

The argument uses the complementary deviance rather than bounding the
Stirling prefactor alone. For (0\le k<1600), the logarithmic prefactor is
at most (3k/(5n)). The complementary Poisson deviance is at least
((k-q)^2/(2n)), where (q=np). Optimizing this quadratic on an
intensity interval with right endpoint (U) gives the exponent
((3U/5+27/25)/5600). The factor is budgeted locally, so a row near
low intensity is not charged for the worst prefactor at intensity 436.
The bound (q\le436) follows by successive substitutions in
(q\le400+q^2/n). The separately verified binomial head truncation
supplies the uniform tail.

The cover contains 941 adjoining intensity intervals and 2,823 directed
comparisons. All 59 certificate batches and the balanced join passed
Lean 4.34.1 with mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The assembled theorem
uses only `propext`, `Classical.choice`, and `Quot.sound`.

    bash VerifyPoisson5600.sh full lean -j1 --stdin

Exact stitched SHA-256:
`72c8bf1d32398e0082e35f821833b99c4191bd93610a6b8d8faa110c6be9b6d1`.
This closes the large-sample sparse case but not the finite sample sizes
below 5,600 or the full conjecture.
