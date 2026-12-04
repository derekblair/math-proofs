# Two mixed groups with larger partial source fragments

This adds **146,421** disjoint certified labels to the dimension-34 (k=11) conditional atlas. The new lower count is **117,851,841 of 118,030,185**, with at most **178,344** uncertified. This is a replayable lower count, not a proof of the entire dimension-34 case or a Lean certificate.

For each sorted signature-size profile the input lists two mixed blocks. A block uses 1 or 2 positions from one signature and a positive number of positions, at least as large, from a distinct partner signature. The blocks are independent balanced pools. A common signature may contribute coordinates to both only when its total capacity allows this. Unused coordinates retain their signatures. The resulting shape belongs to the earlier certified coarsening closure.

The finite test asks whether the simultaneous prefix extrema obey all nine certified intervals for one choice of balanced phases. The optimized checker uses exact transportation extrema; the literal checker allocates the smaller fragment explicitly among the three colors and reconstructs each extreme. The checkers enumerate actual signature-label assignments, not a randomized sample.

- 32 previously partially covered shapes: independently replay the exact old two-pair condition with the recorded model and count, exclude those labels before trying either new block, and close all 32 residuals (+126,576).
- 36 previously untouched residual shapes: 20 gain coverage, 9 close, for +19,845.

The ledger reconstructs the prior residual total 324,765 from previously committed shape counts and exact label unions, rejects overlapping cohorts, checks every proposed split for coordinate capacity and target-closure membership, and recovers the remaining weighted roster. It establishes a lower count only: the listed plans are sufficient witnesses, not a complete search over all possible plans. Run `bash REPLAY.sh` from the checkout with Node.js and Python 3.
