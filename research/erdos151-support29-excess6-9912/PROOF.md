# No selected support-29 core has exceptional degrees 9,9,12

Let G be K4-free of order 62, maximum degree at most 12, with no 13-vertex set containing neither an ambient triangle nor an ambient-lone edge. Let F be a selected edge-minimal subgraph whose edges cannot be red/blue-colored without a monochromatic triangle. Suppose its active support has 29 vertices and the F-degrees are twelve once, nine twice, and eight 26 times. The packet excludes this profile. It does not claim any other surplus-six profile, the whole support-29 case, order 62, Erdős #151, or an end-to-end Lean proof.

## 1. Surplus-six charts and high rigidity at degree nine

Use the [pinned support-29 local-sieve theorem](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md), including minimum codegree two, ambient codegree cap four, and the `L≤H` count from its [Seymour](https://doi.org/10.1093/qmath/25.1.303) application, where L,H count codegree-two and codegree-four F-edges. The thresholds in that proof use A=Σ(d_F−8) and local Δ=A−2(f−8) at an f-valent active center. Here A=6, so use Δ=6,4,2,0,−2 for f=8,9,10,11,12, rather than the previous surplus-four thresholds.

The complete finite local sieve, with that parameter substitution and no surplus-four protected-exception assumption, regenerates 7/4/19/61/86 possible F-link types for f=8/9/10/11/12. For this profile use only 8/9/12. Degree eight permits its seven standard types: each high-bearing ordinary vertex has exactly two high slots, independent, with exactly two common slots, both low. Ordinary vertices with no highs have zero, two or four lows. The four degree-nine charts have signatures (h,l)=(2,1),(2,1),(2,3),(3,0), and every one has its high slots independent, including the three highs of the last chart. This latter property is verified literally in the source and applies to any surplus-six profile. It is not the weaker surplus-four high-triple cap.

## 2. Exact high skeleton and necessary low traces

Label the exceptions 0,1,2 with degrees 9,9,12. The exact F-edge status on 01,02,12 is an element of {0,1,2,3}³ with 0 absent and 1/2/3 codegrees 2/3/4. Swapping the two degree-nine labels interchanges the last two entries and fixes the first; choose the word whose last two entries are nondecreasing. These are exactly forty possibilities. No assumption is made about ambient-only edges on these vertices.

At each ordinary vertex incident to a high edge, both high neighbors are exactly the witnesses of each of its two common low slots (its two sent bridges). Classify such vertices by P/Q/R according as they have two/one/zero exceptional high neighbors. P groups use an exceptional pair that is an F-nonedge; because every such pair includes a degree-nine exception, their size is at most three. If a low bridge is sent from both ends, its witnesses see adjacent high slots and so both witnesses must be exceptional, and its endpoints are in the same P group. Conversely any edge within a P group is reciprocal. There could be at most one reciprocal edge per group by the degree-nine high-triple cap. In fact the stronger independence property of this surplus-six degree-nine atlas rules out every reciprocal in this profile. For an independent coverage check the code nonetheless tries every subset of reciprocal groups with elementary high-incidence caps: two groups can share the degree-twelve parent, and old all-degree-nine disjointness is NOT imposed. The reciprocal endpoints when selected are the first two labels of the group, up to permutation. Literal chart injection then rejects the extra choices.

Let x,k be the number of internal high and internal low edges on the exceptions; d is the number of reciprocals. Then
```
H=2P+3Q/2+R+x;       2P+Q+2x≤18;
B=2(P+Q+R)−d;         B+k≤L≤H;
H−L≡0 mod 3;          Q/2+R≤x+d−k.
```
The bounds follow by incidence counting at the exceptions (total high capacity 3+3+12=18), and at all triangles (the sum of codegrees is 3 times the triangle count). B is the number of distinct ordinary sent bridges, none internal to the exceptions. The ordinary high graph on Q,R has degree one at Q and two at R. It is a union of paths with two Q endpoints (each endpoint labeled by its exceptional high parent), and cycles of R of length at least four; triangle-freeness here follows from the independence of the two ordinary high parents. There is at most one cycle since x≤3 and d≤2, the latter because each reciprocal uses a degree-nine parent and each such parent can support at most one reciprocal. Enumerate every path count, length allocation, endpoint label and optional cycle subject to these inequalities, quotienting only by path reversal and permutation of identical-length paths. Require all assigned high incidences within their individual chart caps, and each ordinary high pair to be nonadjacent in F.

For each exact L permitted by the congruence, let s=L−B−k. Enumerate all possible packet assignments of incoming ordinary bridge sources and their spare-low incidence counts by the previously verified [dense-quartet packet method](https://github.com/derekblair/math-proofs/pull/179). Precisely, at each recipient enforce the complete signed partial link on its named neighbors, two witnesses for each incoming bridge or reciprocal, degree-specific high/low counts and prescribed mid slots. A separately prescribed internal exceptional low is simply a low slot with no additional artificial ordinary-witness restriction. Enforce that an ordinary recipient's incoming nonreciprocal low is not one of its two own bridges. The two independently ordered injection searches both exhaust every placement. Consume all source capacities, add anonymous new ordinary recipients by least residual source, then include every partition of the remaining spare-only incidence count into positive even degrees 2 and 4. Enumerate every simple spare graph allowed by those degrees and the fixed edge signs. An already-positive but untyped edge may be a spare. The two targets of a source are nonadjacent. For every seed all high and low types are now prescribed.

The mask width is safe even with deliberately overenumerated reciprocals. Put u=P+Q+R and let h_sum be the sum of exceptional high degrees. Then u≤9+d≤11 by the displayed bounds, H=u+h_sum/2 and L≤H. There are at most L−u≤9 additional anonymous marked vertices, since every one has at least two low incidences, and the u named ordinary sources already account for at least 2u such incidences. Thus there are at most 3+11+9=23 seed labels; typed completion uses at most the target 29.

The rest of the completion is exact: signed-isomorphism reduction fixes the three labels individually and verifies every retained pair sign, and the typed degree-specific backtracking closes each vertex from all its compatible literal charts. Mode 0 includes positive forced common-neighbor propagation, while mode 1 omits it. Terminal conditions require all 29 active vertices, correct typed degrees/codegrees, and fixed total lows. The same engine reconstructs the known 21-vertex Fano flag positive control from its induced 19-vertex seed in both modes.

## 3. Exact receipt

Both packet orders attempt 4,818 normalized skeleton rows over the forty typed words. The full signed words match exactly. The only nonempty status is 303 (01 and 12 high, 02 absent), with seven signed words and three exact fixed-exception isomorphism representatives. Both completion modes reject all three representatives at the first processed center, with maximum width eight, no cap prunes and no all-centers-closed branches. The separate `roster.js` iterates all 4³ edge-code assignments and every degree-preserving permutation explicitly, then compares the exact words and terminal receipts in both modes.

Replay under Node v24.22.3, in a directory containing the sealed files:
```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
unset MODES NOCOMPLETE STATUS
node control.js | diff -u REPLAY.log -
node roster.js < REPLAY.log | diff -u ROSTER.log -
```
