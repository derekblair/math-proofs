# Three rate evaluations replace the 46-rate census

The middle sparse proof can use two secant intervals in the tilt
rate a=1−x and only three distinct rate evaluations for each
sample-size/intensity box. This is a new verification route for
[FULL-IV1.md](FULL-IV1.md), not a second solution.

Given a box, its rigorous real upper envelope is a nonnegative
weighted sum of exp(−aD) with fixed D, plus the tail reserve. It is
convex in a. For any positive q the affine tangent

    T_q(a) = 3/q − 1 − a/q^3

is below 2/sqrt(a)−1 for every a>0: after clearing positive
denominators, this is (sqrt(a)/q−1)^2(sqrt(a)/q+2)≥0. Thus if
the box envelope at both endpoints of an interval lies below
the corresponding values of the same line, convexity puts the
entire interval below the target. No assertion of convexity of
the envelope minus the target is needed.

Use endpoints (10922/65536, 1/2, 7/8), with q=39/64 on the first
interval and q=29/32 on the second. At the shared endpoint use
the smaller of the two line values, so the numerical evaluation
is not repeated. Every rational line threshold is rounded down
on the integer lattice of the existing checker. The first
endpoint lies below 1/6 and the last equals 7/8, which covers the
whole middle band.

## Lean status

`tangentLine_le_target`, `secant_tangent_guard`,
`tangentNumerator_sound`, and `middle_sparse_of_secants` verify
the entire rate compression for the existing (j/64)^2 intensity
mesh, conditional on the finite three-rate `SecantGuard` predicate.
The 210 n-blocks, intensity cap and all term enclosures are
unchanged. Run in the pinned Mathlib environment:

    bash VerifySecantCensus.sh lean -j1 --stdin

The exact stitched input SHA256 is
`8f0c913cd40852880ce1828073598a49b5ab572be7485ea41a25bf32fe41083c`.
The clean Lean 4.34.1 run used only standard axioms.

Separately, the original executable route kernel-certifies the
first **four** n blocks (12,880 rate/intensity comparisons) with
`decide +kernel`, not native_decide:

    bash VerifyInitialKernelBatches.sh lean -j1 --stdin

Stitched SHA256:
`32ef7cfe14bf59e41e74cb92df93f7b7ff39104b7d94885e0a997df68ad22fd6`.
This does not certify the remaining integer comparisons.

## Exact external compression

    python3 replay-finite-secant.py --mesh 64
    python3 replay-finite-secant.py --mesh 32

The /64 mesh closes **634,272** integer row comparisons with
certified margin at least 0.021637, instead of 9,725,504.
In the /32 replay, use intensity endpoints j²/1024, and rescale
the three cap numerators to 1024. The same covering proof is
valid: for positive λ choose j=ceil(32 sqrt(λ)) and clip the
right endpoint. Both the tilt monotonicity and row bounds are
in intensity units, so a change of mesh affects only box
endpoints, not the underlying inequalities. This coarser replay
closes **317,265** comparisons with margin at least 0.003877,
a factor greater than 30 below the original count. The /32
specialization of the grid adapter is not yet Lean-checked.
Other parameter regimes and the full aggregate kernel census
remain in progress.
