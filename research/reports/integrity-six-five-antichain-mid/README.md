# Five incomparable anchors: smaller signature side six through eleven

**Exact computer-assisted theorem.** Let five anchors be pairwise incomparable and leave only singleton components when deleted from the undirected Hasse graph. Give each outside vertex its nonempty above-anchor or below-anchor signature after removing isolated vertices. If the smaller of the two signature sides has size six through eleven, the poset has a 1/3–2/3 pair. In every retained candidate row, an anchor pair suffices. The prior sparse-side reports cover sides at most five in their stated scope. This does not settle all five-anchor posets or vertex integrity six.

## Candidate reduction and portable search

An outside vertex cannot have both an anchor below and an anchor above, because the anchors are incomparable. A repeated signature makes two exchangeable vertices; an isolated outsider can instead be removed without changing any pair probability on the remainder, and if only a chain remains, uniform insertion against a middle element supplies a balanced pair. Every outside comparison factors through the anchors, since there are no residual Hasse edges. Thus the two nonempty signature families are subsets of the 31 nonempty subsets of five labeled anchors.

For two same-side vertices with signatures A and B, their common extreme side is empty. The difference on the other side has the anchors in A minus B and the opposing vertices with signatures meeting A minus B and avoiding B. If there are at least two such anchors, they block chainness. If exactly one anchor remains, all opposing witnesses counted there are mutually incomparable and comparable to that single anchor, so the difference is a chain exactly when at most one is present. The empty difference is a chain. The mirror statement covers B minus A. Consequently if both difference sets are chains, the pair is very good under [Zaguia’s theorem](https://arxiv.org/abs/1610.00809), and we can discard the counterexample candidate.

By duality put the smaller side first. Enumerate its signature subsets of size k up to simultaneous permutation of the five anchors. An initial graph retains only edges which could pass that side’s non-very-good condition even if all 31 opposing signatures were available. For each designated representative, construct the opposite pair graph by applying the actual condition against the designated side. Its cliques enumerate all opposite sets of size at least k. During clique search, enforce the mirror conditions: a branch is impossible if even the union of the existing opposing set and every currently allowed future signature gives fewer than two witnesses in both directions for a fragile designated pair. This is a necessary filter only; retained rows undergo the actual mirror conditions again.

The port reproduces all 290,226 retained size-five rows, with exactly the prior opposite-size histogram. It may omit impossible designated size-five orbits sooner than the original enumeration. Equal-side and non-isomorphic overlap within the row counts is harmless.

## Exact extension counts

For each linear order of the anchors let 0<x₁<⋯<x₅<1 be the associated coordinates. A below-anchor vertex contributes interval length equal to the least anchor coordinate in its signature. An above-anchor vertex contributes one minus the greatest coordinate in its signature. Conditional on the anchors, the outside variables are independent, as all their comparisons factor through the anchors. The product is therefore the order-polytope slice volume for the chamber. There are 120 chambers. In evaluating successive integrals, expand (1−x)^b with signed integer binomial coefficients and store the coefficient of x^i/i!, starting from the constant 1. This requires exact factorial ratios only. Multiplying total normalized volume by n! gives integer extensions. All arithmetic uses GMP; no probability is rounded. For each anchor pair, sum the chambers with one chosen orientation and test the two inclusive integer thirds inequalities.

| Smaller side | Retained rows | Opposite side sizes | Maximum order | Rows without a balanced anchor pair |
|---:|---:|---:|---:|---:|
| 6 | 555,650 | 6–11 | 22 | 0 |
| 7 | 2,079,088 | 7–13 | 25 | 0 |
| 8 | 13,507,737 | 8–16 | 29 | 0 |
| 9 | 80,568,760 | 9–18 | 32 | 0 |
| 10 | 383,821,709 | 10–20 | 35 | 0 |
| 11 | 1,409,063,901 | 11–23 | 39 | 0 |

The independent literal ideal-count audit on a maximum order-29 row gives 1,529,877,915,385,924,608,000 extensions and 905,753,384,560,958,976,000 with anchor 0 before anchor 1, matching the chamber evaluator exactly. At order 32 a second literal audit gives 13,021,984,830,485,083,403,059,200 extensions and 10,145,605,660,056,738,437,529,600 with the same orientation. That particular pair is not balanced; at least one of the other nine is. At order 35 a third literal audit matches 26,767,925,288,998,897,442,645,606,400 extensions and 14,486,072,649,096,852,272,893,132,800 with anchor 0 before anchor 1. That pair is balanced. The literal DP uses only predecessor bitsets and recursively deletes minimal vertices, with no integration or factorial polynomials.

Size nine is streamed in three disjoint intervals of designated-orbit ordinals [0,26000), [26000,52000), [52000,77513); each generator reconstructs all earlier orbit marks, so the sections share one invariant orbit order. All three generators and all three exact consumers finished, and row counts agree with the unsubdivided census.

Size ten is streamed over six disjoint ordinal ranges with breakpoints 0, 4000, 12000, 22000, 48000, 68000 and 138544. All six independent per-range generators and GMP consumers finished with no missing or unresolved row. The shorter range near zero actually contains the densest set of candidates. Counts add up to the same unsubdivided total.

Size eleven covers 212,473 designated orbits in eight non-overlapping ranges. All eight generators and evaluators exited successfully. Every retained row had a balanced anchor pair certified by the exact dyadic test below. Every per-order count and the total match the independently executed unsubdivided generator census. See [evidence11.txt](evidence11.txt) for the range receipts and exact aggregate.

The maximum order-39 audit gave **3,271,216,337,232,875,937,457,650,008,064,000** exact extensions and **1,839,485,364,265,803,682,550,170,150,502,400** with anchor 0 before anchor 1. The independent recursion dualizes the poset to put the smaller side in its remaining-leaf set. It deletes one available predecessor or anchor at a time. When an anchor releases free vertices, the remaining constrained order and those labeled free vertices can be interleaved in a factorial-ratio number of ways. That recursion uses 3,443 states for the total and 3,069 for the orientation, no polynomial integration or chamber permutation, and matches the chamber counts exactly.

### Exact dyadic shortcut for size eleven

Each cached chamber count is still computed in GMP. Cache its integer leading at-most-52 bits and corresponding binary shift, then align the 120 counts to their largest shift. With common denominator d, the recorded aligned weight is exactly the floor of the chamber count divided by d. If z is the sum of the floors and p is the sum over the 60 chambers with one specified orientation, then the true total Z is between zd and (z+120)d, and the true pair count P is between pd and (p+60)d. Thus z+120 ≤ 3p and 3(p+60) ≤ 2z imply Z ≤ 3P ≤ 2Z. The machine-word arithmetic cannot overflow: weights are below 2^52 and there are at most 120 terms. On noncertification the program falls back to the original GMP comparison; none of the size-eleven rows required fallback. The separate [Lean arithmetic proof](DyadicBalance.lean) checks the aligned floor identity, sum bounds, and inference of the true inclusive thirds; it does not check the census, chamber integration, or C++ implementation.

Run `bash replay.sh` for sizes six through ten or `bash replay11.sh` for eleven with 64-bit Linux, C++17, GMP and Python 3. The latter streams all rows without saving them and may take substantial CPU time. Logs and sources include rerun checks; the graph reduction and full searches are not verified end to end in Lean. This is a restricted result. Priority is not claimed.
