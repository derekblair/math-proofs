# Four-entry toric Taylor-column cap menu: exact deterministic 0.2317

This is a small deterministic global improvement beyond the single-entry 0.23175 packet; same algorithm, exact output model, and scope. Read cubefull-toric-column-cap-proof.md for the mechanism and all prior recovery assumptions. Only the constant real-strip menu differs. Each row below is a fully verified finite rectangular column-cap calculation for (p,q)=(3,4), T by T, r=(T+1)^2, k=floor(3T/32). If v+g≤1/3+delta, the capped grid's sum of first r possible independent jet weights exceeds the raw scale sum rT(1/6+delta/2) by the exact stated margin.

| h | T | delta | strict exact weight excess |
|---:|---:|---:|---:|
| 619/20000 | 10000 | 1/4000 | 589685525549/60000 |
| 31/1000 | 4096 | 1/2500 | 4005185329/7500 |
| 311/10000 | 4096 | 1/1250 | 55398606839/15000 |
| 623/20000 | 4096 | 1/1000 | 15806754799/3000 |

In a McCormick cell, for the (3,4) orientation only, select the first listed row for which the two upper endpoints sum to at most 1/3+delta, and use that constant h upper bound for an available outer real scheme. If no row qualifies (or orientation differs), use the original rectangle bound. Lower h is always admissible as an upper work charge because all inherited expressions are monotone. Every successful strict rational cell certificate is exact; SciPy proposes coefficients only.

Standalone dispatcher cubefull-toric-menu-dispatch.py default 2317/10000 (argument of same value yields same run). Terminal exact receipt: all 12 cases passed, 24,771 LP proposals, 16,340 strict exact rational Farkas witnesses, 678 branch nodes, max depth 34. Standard-library controls cubefull-toric-menu-controls.py include complete integer weight-prefix calculation for each row and small literal merge crosscheck, 2835 kernel derivative vanishings, and preserve the older finite single-row evidence. This proves deterministic X^(0.2317+o(1)) bit operations for exact adjacent-cubefull listing up to X under prior proved recovery, not a production implementation or Lean verification; no conjecture resolution or published priority claimed.