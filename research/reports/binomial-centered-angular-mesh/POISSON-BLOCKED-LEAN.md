# Grouped Poisson head certificate

The large-sample sparse branch previously required 1,600 count terms
per intensity cell. `poissonBox_le_blocked_row` now proves a directed
integer bound by grouping consecutive counts. It uses the mass at the
left endpoint of each block and the smallest deviance supported by that
block. This is sound because the Poisson mass at its own mean decreases
with the count, and deviance is monotone away from the mean. The latter
is checked using its supporting-line identity, including count zero.
The block recursion clips the last block and formally covers every
count from 0 to 1,599.

The exact external Python comparison passes all **2,718** row/rate
comparisons using **97,437 count blocks** instead of **1,449,600
count terms** before the three rate evaluations. This is about 14.9×
fewer terms. The smallest margin after grouping is more than 0.011672.
The numerical predicate `PoissonBlockedGuard` is not yet checked
end-to-end in the Lean kernel.

    bash VerifyPoissonBlocked.sh lean -j1 --stdin
    python3 replay-poisson-blocked.py

The Lean script verifies `large_n_sparse_of_poisson_blocked`, conditional
only on the finite grouped predicate. Stitched SHA-256:
`9378b91cb975bad227597500b43f3309cd6004dd0399f2387355ef951c8cd1af`.
Pinned Lean 4.34.1 / Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
exited zero with standard axioms only. No new full-solve claim.
