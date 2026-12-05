# No adjacent-anchor 683-edge candidate in the E41 both-weight-eight slice

Suppose Q8 has a square-free retained set of 683 edges, exactly 41 even squares, and eight odd-degree vertices in each diagonal defect graph, with the two corresponding cube-neighborhood anchors adjacent. **These conditions are impossible.** This excludes one full anchor-distance class at these exact defect and odd-boundary weights only. Distances 3, 5, 7, other odd-boundary weights, and other even-square totals remain open; this is not a determination of ex(Q8,C4), a Lean proof, or a priority claim.

Prior exact reductions along the anchors' joining axis have left only 11 or 13 crossing even squares: the c7/c9 exclusions, the equal-facet and upper-count proofs, then the c17 and c15 exclusions. We close both remaining counts below. As in those proofs, transport the facets to Q7, let C be the Q7 crossing edge set, and F0,F1 the two facet defect cocycles. Projecting the anchors gives a single vertex a, and
- dC=F0 xor F1, with |F0|+|F1|=41−|C|;
- C has odd count in each of the seven axes;
- ∂C lies in the closed-neighborhood kernel C7 with odd lift, and the degree-parity incidence of F0, separately of F1, is N7[a] xor ∂C.

## Reduce the crossing code boundary to weights eight and sixteen

For an edge set, degree surplus is the degree sum minus the number of odd vertices; a vertex of degree d uses d−(d mod 2) surplus. Its number of adjacent coface pairs is binom(d,2). Parallel coface pairs within one axis are bounded by E6(m)=Σ_(i<m) popcount(i) for m edges of that axis (isoperimetry on the projected Q6). These counts give an upper bound on square-incidence cancellations: dC has 6|C| incidences before cancellation, and each square with r toggles removes r−(r mod 2)≤2 binom(r,2).

When c=11, ∂C has size at most 22, divisible by four. The exact low code geometry already excludes weights zero, four and twelve for odd lifts. If ∂C had weight 20, surplus two gives at most three adjacent coface pairs. Axis counts are odd, with maximum parallel coface total five (partitions (5,1,1,1,1,1,1) or (3,3,1,1,1,1,1)). This gives |dC|≥66−2(3+5)>30, contradicting the facet budget.

When c=13, weight 24 has surplus two, and at most three adjacent cofaces and nine parallel ones, which similarly cannot yield the facet budget 28. (The odd direction partitions here place the six increments on one, two, or three axes; the largest projected count is E6(7)=9.) At weight 20, surplus six and degree at most six would give at most 15 adjacent pairs by binom(d,2)≤(5/2)(d−(d mod 2)), and at most nine parallel pairs, one short of the 25 required by |dC|≤28. There must be a vertex of degree seven, which uses all surplus. Consequently C consists of its full seven-edge star and six disjoint edges avoiding the star, since all other nonisolated vertices then have degree one. Removing the star gives a matching with a C7 boundary of weight 12 and does not change dC (the star is a cut). The weight-twelve codeword is the XOR of two intersecting closed balls. If their centers have distance two, its two ambient parity parts have sizes 2 and 10, so there is no matching. If adjacent, the two centers cancel and the boundary consists of six leaves in each center's corresponding facet, each independent there and matched only along the joining axis. Thus these six parallel edges have independent projected positions, and dC has weight 36, again too large.

Therefore only boundary weight eight or sixteen is possible at either crossing count.

## Complete bounded crossing enumeration

A weight-eight boundary is a closed ball, which can be normalized to center zero. A weight-sixteen odd-lift word is the XOR of three balls. The complete four three-center isometry types from the c9 proof are (0,1,6), (0,3,12), (0,1,2), (0,3,5). Test all five normalized boundary arrangements.

Every C decomposes into simple edge-disjoint paths pairing its odd vertices and edge-disjoint cycles. Choose the least unpaired vertex, its partner, and every simple route between them of allowed length. An exact minimum paired-Hamming-distance dynamic program on subsets bounds the remaining total path length. The route recursion uses the Hamming lower bound, parity, and no repeated path vertex. On weight eight the minimum path budget is seven, and on weight sixteen any pairing costs at least eight and has odd cost, so at least nine. Consequently both crossing counts permit at most one cycle; a cycle is of length four or six. The code lists every square and every six-cycle (the latter uses three axes twice each; it enumerates axis words in every embedded 3-cube). Filter route/route and route/cycle edge intersections, compute the final defect mask by actual square XOR, and deduplicate edge sets. This construction includes every decomposition and requires no probabilistic model or optimization cutoff.

No weight-sixteen crossing edge set meets the facet budget. With weight eight, there are exactly:
- c11, D20: 651 labeled sets, five S7 orbits;
- c13, D24: 2135 labeled sets, nine S7 orbits;
- c13, D28: 6405 labeled sets, thirteen S7 orbits.

There are no other D sizes in the completed raw enumeration. Since the boundary is the ball at zero, its isometry stabilizer is exactly coordinate permutations; the represented orbit sizes exhaust the raw sets. The largest normalized geometry step visits 78,817,200 completed paths/cycles before deduplication and exact defect filtering. The log specifies the counts for all boundary types separately.

## All 34 facet/anchor states have canonical seven-edge repairs

For each of the 27 crossing orbits, write D=dC and S=F0∩F1. The set S lies outside D and has assigned weight (41−|C|−|D|)/2. Use the exact projected cocycle procedure from the adjacent c7/c9 proofs: eliminate the D variables in the 3-cube parity equations, enumerate the minimal outside-support solutions through the required weight, and close under disjoint union. For every exact-weight S, reinsert the D variables and impose both the 3-cube equations and the vertex-incidence parity for F0 at every possible projected anchor a. For the normalized ball at zero, that parity is N7[a] xor N7[0]. This tests all states whether or not they admit a 683-edge signing.

For c11 each of the five orbits has exactly 40 projected overlap supports, but only one orbit admits a state with the specified vertex parity (eight states). For c13/D24 each orbit has 15 projected overlap supports, none compatible with any anchor. For c13/D28 there is no overlap and all thirteen orbits give exactly two states each. In total there are 34 states.

Choose the smaller F0 (exchanging facets if necessary), and use a repair A of F0 (empty, singleton, or two edges in the successful states) by literal square incidence. Set the set of vertical toggles S0={a} xor ∂A, and repair the second facet by B=C xor A xor δS0. This formula yields the right defect mask and two-anchor boundary; both are also checked directly from the output edge lists. Every one of the 34 resulting full states has an explicit repair of exactly seven edges, with odd endpoints exactly a and a+128. The sizes of the smaller facets are 6 in four c11 states, 10 in the other four c11 states, and zero in all 26 c13 states. The prior [pinned both-weight-eight seven-repair theorem](https://github.com/derekblair/math-proofs/blob/b2148616bd9d93cd10c0ba1c916d14d7d5035447/research/erdos86-q8-seven-repair-exclusion/PROOF.md) excludes all of these for 683 retained edges. Combining with the previous crossing exclusions proves the stated result.

Replay with `sh replay.sh` using Python 3 and a C++17 compiler. All arithmetic is integer, all enumeration branches finite with proven coverage, and no solver timeout or numerical optimization is used.
