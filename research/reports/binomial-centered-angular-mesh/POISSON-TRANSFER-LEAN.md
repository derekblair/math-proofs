# Formal large-sample transfer to a 2,718-comparison Poisson certificate

In the middle rate interval a∈[1/6,7/8], the large-sample sparse
branch has n≥55,000, 0<p≤1/2, and np(1−p)≤400. The new Lean theorem
`large_n_sparse_of_poisson_integer` reduces the exact literal
binomial MGF throughout that branch to the finite
`PoissonIntegerGuard`. This is a reduction, not a kernel proof
of the numerical predicate.

The self-mode comparison now uses Stirling-sequence monotonicity,
avoiding the written proof's concave trapezoid integral. For k≥0,
l>0, and n=k+l let F(m)=m!exp(m)/m^m. Then
c_bin(k,l)·F(l)=c_Pois(k)·F(n), including k=0 with 0^0=1.
Since F(m)=StirlingSeq(m)·sqrt(2m), the ratio is at most
sqrt(n/l). The exact 203/200 factor for k<1600 and n≥55,000,
the binomial-to-Poisson deviance inequality, and the discarded
binomial tail below 2^−64 all check in Lean.

Only the 1,600-term Poisson **head** needs certification. The
/32 intensity cells and the two affine tangents from the secant
method give three comparisons per intensity cell, against
197/200 times the respective rational line. Lean verifies the
count clamp, the Poisson mode and deviance integer enclosures,
and the conversion from exact integer rows to the original
continuous head bound. This avoids assuming any Poisson
infinite-sum identity or unformalized binomial tail estimate.

## Replay

    bash VerifyPoissonTransfer.sh lean -j1 --stdin
    python3 replay-poisson-secant.py

The stitched Lean input SHA256 is
`d1e6679a13d28e9b6c22d3e59693a95b29479b90d72f3b0040136f82cef11de8`.
Clean run on Lean 4.34.1 with Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612; standard axioms only.
The exact **external** integer replay closes all 2,718 Poisson
rows with margin at least 0.011687. The aggregate comparison
proof is not yet integrated into the kernel. The finite sparse
census and other analytic regions of Conjecture IV.1 still
have their separately documented verification status.
