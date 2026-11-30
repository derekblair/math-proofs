# First checked Poisson batches and integer-only deviance

The kernel accepted the three directed comparisons in intensity cell 39,
one of the tightest cells in the external replay. A larger run accepted
batches 0 through 20, covering cells 1 through 336 (1,008 comparisons).
That run was stopped after the confirmed prefix; the whole 906-cell
finite predicate is not yet verified. Output for the confirmed declarations
showed only standard axioms.

The next bound replaces all rational deviance arithmetic in the inner loop
with a polynomial numerator and one integer division. The lower count
branch clamps the numerator at zero; the zero-count case remains exact.
`poissonQuickIntDev_sound` proves the bound against the original Poisson
deviance. This is independent of the remaining row checks.

    bash VerifyPoissonIntBound.sh lean -j1 --stdin
    bash VerifyPoissonIntBound.sh prefix lean -j1 --stdin

The first command runs the analytic bound and the verified cell-39
example; the second additionally replays the already confirmed prefix.
The overall binomial conjecture is not yet Lean-verified.

The base replay (without the optional prefix) exited zero on pinned Lean
4.34.1, stitched SHA-256 `3edf7df72e74ae0c599a6b386d6cd81501e584a86b2e546d296e86db752479ee`.
