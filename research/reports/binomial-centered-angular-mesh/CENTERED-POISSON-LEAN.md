# Original binomial moment reduced to two Poisson angular kernels in Lean

Set a = 1−x > 0, T = √(an), and β = arcsin √p. For integer n ≥ 2 and
0 < p < 1, `BinomialAngularKL.centered_poisson_reduction` proves

    √a · tiltedSum(n,p,x) ≤
      L(Tβ) + L(T(π/2−β)) + √a · (h_n + p^(T²) + (1−p)^(T²)).

Here L(u) is the original logarithmic Poisson angular integral and h_n
is the exact normalized centered radius. The two terms use the same β and
T as the endpoint masses. The proof applies the squared-angle Poisson KL
comparison on the left, reflects Bernoulli KL exactly on the right, and
uses actual integral substitutions. It retains the exact endpoints.
`AgrawalIV1.angularMeshError_le_uniform` separately proves h_n ≤ √π/3:
the integrand decreases in n, and the n=2 radius is exactly π/12.

The replay uses the #211 base at `587d1893678d3fc242d76033901264e5f47bbca5`
and its `PoissonAngular.lean` at `302cf0a550be6cb50094702cbe3c936541517761`.
It takes the L definition from `AngularTailLean.lean`; the proof of L≤29/50
has its existing separate replay. With both pinned Git revisions available:

    bash VerifyCenteredPoisson.sh /path/to/math-proofs lean -j1 --stdin

The stitched source SHA-256 is `0f2d28af3dee12e194e7537dd27c94585caedc9cc91e161ff050d84ffa223b38`. Pinned Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` exited zero. The reduction and
mesh bound use only propext, Classical.choice, and Quot.sound.

This is the complete analytic reduction for the large-tilt branch, not
the conclusion of that branch. The adaptive rectangle and tail
comparisons still need Lean certificates. The sparse middle guards are
also separate; the full conjecture is not yet end-to-end Lean verified.
