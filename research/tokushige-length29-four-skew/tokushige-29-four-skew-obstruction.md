# Tokushige length 29: exactly four skew margins, all pairs heavy

An exact, bounded computer-assisted exclusion of a disjoint tranche. Every pair is heavy and exactly four of the ten ordered heavy phases are nonzero. No feasibility claim for more skew margins, any light-margin pattern, or any other length. No Lean or conjecture-resolution claim.

## Setting and symmetry roster

Use the zero-row-sum gauge and exact L/Z/P/N margin architecture of tokushige-29-high-heavy-mixed-obstruction.md. The ten edges are taken lexicographically as (0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4); their phases 0,1,2 denote Z,P,N. The orbit action is all permutations of the five row labels, with a sign reversal when an edge's orientation is reversed, followed by optional global sign. The raw count is choose(10,4)*2^4=3,360; the portable census explicitly enumerates and marks all group images, and gets exactly 25 orbit representatives. The input atlas is the same exhaustive 72 weighted four-row length-11 templates times 27 translations per heavy edge.

## Exclusion strengthened to a root-plus-one local consistency test

The exact compatibility tests are the equality of all nine multiplicities in each raw affine intersection and the recentered touching-edge table test. For touching edges orient both outward from the common row, with phases a,b, and use U,V for their recentered differences. The third signed raw difference has value V-U+b-a, so the full cyclic diagonal of its 3-by-3 count table is determined by the exact third pair margin and phase offset. The table compares the ordered first-row and first-column histograms determined by the two proposed fibers. The replay independently reconstructs each of the 27 used compatibility tables a second way: choose the first row and column, choose only the center cell, fill remaining cells by prescribed row/column totals, and test the three explicit cyclic diagonals. The two complete sets of permitted histogram pairs must agree exactly.

Canonicalize the first selected edge's states only under orientation-aware graph automorphisms fixing this edge and the full phase pattern. Selecting it filters every other domain using both compatibility tests. In every feasible global profile the local states occur in these domains. The actual replay never needed a second accepted selection: either the first candidate immediately leaves an empty remaining domain, or every candidate in one smallest remaining domain leaves a third domain empty when checked against both selections. This is strictly stronger than a search with arbitrary extra pair-margin or neutral-block pruning: no overflow check or neutral-block check rejected anything, no terminal was reached, and no uncovered type (max count five) needed to be searched. Any hypothetical global block-free profile contradicts one of these certified local failures.

## Exact dispositions

The fixed caps are 2,500 visited nodes and 12,000 proposed choices **per orbit**. No cap hit. Here stabilizer is the size under all row permutations times sign fixing the pattern (orbit size 240/stabilizer).

| phase representative | stabilizer | accepted depth-one states | proposals | empty future domain |
|---|---:|---:|---:|---:|
| 1111000000 | 24 | 25 | 446 | 421 |
| 2111000000 | 6 | 204 | 818 | 614 |
| 2211000000 | 8 | 210 | 1510 | 1300 |
| 1110100000 | 1 | 12 | 1968 | 1956 |
| 2110100000 | 1 | 24 | 1996 | 1972 |
| 1210100000 | 1 | 70 | 2088 | 2018 |
| 2210100000 | 1 | 48 | 2044 | 1996 |
| 1011100000 | 2 | 113 | 1272 | 1159 |
| 2011100000 | 2 | 210 | 1476 | 1266 |
| 0111100000 | 2 | 19 | 1086 | 1067 |
| 0211100000 | 2 | 28 | 1102 | 1074 |
| 1021100000 | 1 | 384 | 2733 | 2349 |
| 2021100000 | 1 | 160 | 2268 | 2108 |
| 0110110000 | 8 | 113 | 1290 | 1177 |
| 0210110000 | 2 | 72 | 1126 | 1054 |
| 0220110000 | 4 | 258 | 1062 | 804 |
| 0101110000 | 2 | 19 | 1086 | 1067 |
| 0201110000 | 1 | 48 | 2044 | 1996 |
| 0102110000 | 1 | 19 | 1988 | 1969 |
| 0202110000 | 2 | 12 | 998 | 986 |
| 0120210000 | 8 | 258 | 1062 | 804 |
| 0201210000 | 2 | 17 | 1085 | 1068 |
| 0021210000 | 2 | 12 | 998 | 986 |
| 0001110100 | 2 | 4 | 980 | 976 |
| 0001120100 | 6 | 0 | 324 | 324 |

Totals: 2,339 accepted depth-one states, 34,850 proposals, 32,511 empty-domain failures. Per-orbit maxima 384 visits and 2,733 proposals. Every visited node has depth one; zero terminals and unresolved dispositions. This excludes the entire stated tranche only.

## Replay

Run Node with tokushige-29-four-skew-control.js and the frozen atlas tokushige-91-four-row-length11-profiles.json as its sole argument; atlas SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77. Source SHA 705e2e26dbf0020d0289d3d607e161dfb8a52b6c738f4dd0494851a232f55eda; exact log SHA e596974cd15587677a5ed51062c256a9fa04b94688276f5f53665a251504f638. The portable assertions require all 25 phase outcomes, no visits at depth ≥2, exact independent table equality, no cap and no unresolved terminal.
