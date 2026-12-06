# Row 18: quotient size 21 is excluded

Exact solver runs cover all seven profiles. The ledger records
313,964 nominal phase trials and 16,950 compatible projected
signings. None produced a physical support passing the Walsh
cuts. The final profile uses the recorded order with the
translation-bank solver.

Run `bash replay-rank7-row18-q21.sh ledger` to regenerate this
slice, `verify` to rerun the last profile, or `full` for all
seven checks. Row 18 is not yet closed. The accompanying
previous-group transcript confirms six fresh solver checks.

## Optional double-cut guard

The half-sum and half-difference of two Walsh cuts have site
coefficients in {-1,0,1}. For each fixed membership bin, sorting
the multiset of fibre multiplicities gives exact separate
extrema for either linear combination. A layout cannot pass
both Walsh cuts if the resulting interval misses the bound.
This is necessary pruning, not a replacement for the full
test. Five thousand explicit small-bin checks verify the
arithmetic, and 17 solver comparisons, including a synthetic
positive, agree. The seven-profile ledger above does not use
this new guard.
