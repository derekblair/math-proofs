# Smaller Poisson transfer cutoff by using the complementary deviance

The earlier transfer bounded the Stirling prefactor alone and discarded
the complementary deviance. The complementary term pays for part of that
prefactor. Lean proves

    sqrt(n/(n-k)) exp(-a D_Pois(n-k,n-q)) ≤ 203/200

for n ≥ 16,000, 0 ≤ k ≤ 1,600, 0 < q ≤ 413, and a ≥ 1/6.
For the binomial sparse regime, the variance and p ≤ 1/2 imply q ≤ 413
at n ≥ 16,000. The proof uses a global quadratic Poisson deviance bound,
a log bound, and an explicit completed square. No new finite calculations
are required to transfer the existing Poisson certificate.

`sparse_from_16000_of_poissonHead` is Lean-verified, conditional on the
already separately verified Poisson-head certificate. The composition
`agrawal_IV1_sparse_from_16000` also passed a joint kernel replay,
with all 2,718 numerical comparisons and no numerical premise.

    bash VerifyPoisson16000.sh lean -j1 --stdin
    bash VerifyPoisson16000.sh full lean -j1 --stdin

The analytic replay exited zero with standard axioms on Lean 4.34.1 /
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Stitched SHA-256:
`1146295f7673597dc857c9d1a43964710862c32d374fccb9e210c2900304f606`.
The full replay exited zero with standard axioms. Its input hash is
`3308aaa20b5c788904269a9fbbb955dee10b07be0aa6e96088d7af8b451c9ee3`.

Neither this extension nor the earlier 55,000 theorem settles the
finite sparse middle cases or the full conjecture on its own.
