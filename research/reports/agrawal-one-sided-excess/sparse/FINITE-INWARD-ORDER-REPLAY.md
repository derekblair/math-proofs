# Compressed exact sweep of inward sample sizes 33–1023

**Status:** all seven ranges replay exactly outside Lean. The Lean soundness theorem for individual boxes is checked, but not all geometry shards have finished their kernel replay.

For a fixed expected count `q = np` and integer `k > q`, write the binomial score as

    k log(k/q) + (n-k) log((n-k)/(n-q)).

Below the endpoint, both the score and fitted self-mode mass decrease with the sample size at fixed `q,k`. The score monotonicity follows from log concavity, and the mass monotonicity from its adjacent-order factorization. The count `k=n` is separated so that it is never counted as more than one atom. The three-axis boxes vary sample size, expected count, and tilt. Sample-size splits are disjoint; rational expected-count and tilt splits share endpoints. The upper expected count is also clipped at `n_hi/2` when evaluating a box.

The deterministic search uses directed integer arithmetic to accept boxes, then an independent evaluator mirrors the Lean operations: 48-bit directed log, 18-bit bounded kernel and fitted mass, rational square-root bounds, and an integer cap comparison. Floating-point values only choose a split. The maximum accepted cap is 0.7357, strictly below 2/e. The q < 2^-50 case is covered by the earlier ultra-sparse argument and is outside this replay. This file does not certify the whole conjecture in Lean or assert priority.

| n range | exact leaves |
| --- | ---: |
| 33–64 | 3,777 |
| 65–128 | 5,820 |
| 129–256 | 8,578 |
| 257–384 | 5,765 |
| 385–512 | 4,830 |
| 513–768 | 7,808 |
| 769–1023 | 6,632 |
| **Total** | **43,210** |

Run each row's bounds using `node finite-inward-order-replay.js 33 64` (replace the two integers with the desired row). Optional `--tree` prints the partition along with exact validation. Later rows can take substantially longer. The corresponding Lean foundations are [the monotonicity proof](SharpKLInwardFiniteOrderMono.lean), [the score rectangles](SharpKLInwardFiniteRects.lean), and [the sound checker](SharpKLInwardFiniteCoverBase.lean). The prior separate-sample sweep needed over one million leaves.
