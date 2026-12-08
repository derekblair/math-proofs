# Source audit of the width-three first-exit translation

2026-12-08. Scoped written PASS, not a verdict on the whole proof. Source: Christopher D. Long, [Gold partitions and balanced comparisons in partially ordered sets of width three](https://github.com/long-mathematics/sorting-theory/blob/509e6809ea881ef43af6197f2fa8efb3b3c75f27/balanced-comparisons/manuscript/main.tex#L1134-L1252), release width-three-v1.0.0. This audit is specific to the ordinary balance proof's two-minimum fork, not the separate gold proof or the equality-specific 14-root coverage.

## Waiting does not assume a biased suffix is uniform

Let L be a majority-order prefix, C the currently available frontier, and D=L union C. For an ideal I in D the probability mass for each particular legal prefix spelling of I followed by exit is E_I. For two incomparable marked points s,t, let A count all cases where t precedes s and t is before the first exit from D. At an exit I missing both points, assume D(t) is contained in I union D(s). For any selected nonempty family K of such exit ideals, H'=D(s) union their intersection is an ideal of the whole poset and avoids s,t. It also contains D(t).

After exiting, stop the first time D(s) has all appeared (immediately after exit if it already has). No s could have been placed yet: before the last missing predecessor it is unavailable, and the exit point is unmarked. If t has already appeared, this is a successful minority outcome. Otherwise the full stopped prefix is an ideal containing H' and excluding t, so t is available and its next-step probability is at least F_(H'+t)/F_H' by deletion monotonicity. The suffix is uniform **conditional on the specific full prefix**, not conditional only on the event that progress happens. Every counted successful outcome is disjoint from A, and exits with different ideals are disjoint. Summing gives the stronger direct count
`(P(t before s)-A) F_H' >= F_(H'+t) sum_(I in K) e(I) E_I`.
The paper's weak-threshold row follows using P(t before s)<=1/3. This audit relies on the cited deletion monotonicity, not on a new proof of that general result.

## Local coverage and coefficient obligations

- With no C element placed, no unmarked point is available: each unmarked point has some minimal point of P-L below it. If an ideal extends to a marked frontier of three, any already available unmarked point remains a fourth incomparable choice there. Both zero-support rules are sound; the full ideal retains its positive termination or exit mass.
- At a majority advance, the first frontier point must be next. Newly available elements have complete predecessor sets that are ideals of the enlarged prefix containing that point; every retained point stays available. Their mutual majority order and their order among the retained frontier are exhausted by the stated ordered shuffles (with the width bound three).
- The independent evaluator recovers each square coefficient at a unit vector and each mixed coefficient at a pair sum minus the two squares. All nonpositive coefficients with a negative full-ideal square are enough for contradiction. This checks the algebraic method, not whether supplied weights pass for every leaf.

## Independent diagnostic

`node check.cjs`: deterministic three-chain fixtures with fresh cross-relations, exact suffix and induced-prefix counts, and an independently computed unrestricted minority probability. 360 fixtures, 2,379 excluded exit variables, 18,042 product inequalities, and 983 waiting checks at the direct-count and claimed thresholds. No supplied verifier was executed here. Coverage of all finite certificate leaves, the upstream reductions, gold and equality, and end-to-end Lean are not established by this audit.
