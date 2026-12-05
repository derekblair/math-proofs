# The sharp C14-free upper bound holds from degree cap 34

For every Δ≥34, a C14-free graph of maximum degree at most Δ has no strong clique of more than 13Δ−78 edges. The K13 with Δ−12 private leaves at each vertex attains equality. The upper result is paper and exact computation. There is no assertion of a best starting degree.

A strong clique H has matching number m≤13 by [Cho–Choi–Kim–Park, Lemma 4.3](https://arxiv.org/html/2003.10139#S4) with target 14. Choose primary matched endpoints by their true exterior degree. The q high primaries P have at least 12 true exterior neighbors. The a shallow primaries have at most one and the b moderate primaries have two through eleven. Let L be these a+b lighter primaries, and Y be the m matched partners. Every nonadjacent pair in P has at least seven ambient common outside neighbors. If both exclusive true exterior sets had six vertices, their forced complete join would give a C14 with the two primaries. Thus one exclusive set has at most five, giving at least seven common neighbors from the corresponding true degree.

Give ambient present pairs in P weight 1 and absent pairs weight 2. Any weighted cycle of length 14 lifts to C14 because it needs at most seven distinct exterior points and every absent pair supplies seven candidates. The same holds for every weighted path of length at most ten, with fewer required points. The exact catalogue enumerates graphs without weight 14 cycles at orders zero through thirteen, with counts 1, 1, 2, 4, 11, 34, 156, 661, 521, 187, 37, 13, 2, 1. At order thirteen only the complete ambient graph survives.

The matching orientation and cover arithmetic are the same as in the [C12 orientation argument](https://github.com/derekblair/math-proofs/blob/92b85799ed83b50138f3c3b05097bde7d3d31d33/research/dossiers/c12-strong-clique/DEGREE28.md). Orient shallow pairs first by exterior degree and then to place the larger number of selected contacts to robust secondaries at the primary. The augmenting path argument bounds each shallow secondary by one such neighbor. Here the light count is l=a+b, and the potential H-edges avoiding P are bounded by
R=a(3m−q+1)−a(a+1)/2+b(2m−q+10)−l(l−1)/2.
Subtract a·max(0,q+b−1) from the Y–Y part by the orientation. All selected H-edges meeting P contribute at most qΔ−e_G(P). If q=13 then m=13 and every selected edge meets P by maximum matching augmentation, so the complete core gives the desired exact bound. For smaller q, let α be the independence number of the relation on P for simple weighted paths of length ten. A light primary cannot see both designated partners of two related heavy roots. Its length-four outer route would close C14 with that length-ten core path. Therefore at least l(q−α) L–Y positions must be missing. These first bounds alone give the sharp theorem from cap 38.

For cap 34 choose the largest permissible total absence budget per weighted-core type. All exceptional arithmetic rows have m=13 and q≤10. Enumerate sorted light-row deficits under this budget on the 13 secondary columns. As in the related C12 weighted-path checks, first try a pure alternating cycle on seven light rows and seven distinct secondary columns, whose common-neighbor lower bounds are 13 minus the sums of consecutive row deficits. Next exhaust the heavy-column incidence masks against their per-row budgets. For an even-weight heavy path of weight w in 2,4,6,8,10, use s=(12−w)/2 light rows to make a path of length 2s+2 through the designated matched secondary endpoints. For an odd-weight path w in 1,3,5,7,9, use s=(13−w)/2 light rows with one direct L–L edge, of total length 2s+1. Every intermediate secondary set excludes the two endpoint columns. Its lower bound adds the actual common allowable heavy columns to max(0,13−q−r_x−r_z), where r_x,r_z are the unspent row deficits after fixing all heavy columns. Sorted cardinality bounds guarantee distinct intermediate vertices. An odd-path certificate forbids its direct L–L edge, with each such loss charged at most once to the shared remaining deficit budget. The pure alternating test also uses the refined bound at each complete heavy-column assignment. The distinct exterior vertices used by a lifted heavy path are outside the entire matching support, so they cannot collide with the light and secondary vertices in the return path.

The cap-34 replay checked 403,469 core/deficit combinations, with 60,550 using the exact contact solver. Its 2,351,935 search nodes accepted zero assignments. The bound persists for higher Δ because every exceptional slope is q<13.


## Replay and scope

Run `node check_sharp.js`. Its exact output is included. The
cycles forbidden here are ordinary simple cycles, not induced cycles.
This concerns the corrected high-degree C14 case of
[Cames van Batenburg–Kang–Pirot Conjecture 7](https://arxiv.org/html/1903.06087#S1).
The original boundary cap 12 is already handled by the separate
[Lean counterexample family](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L370).
Caps 13 through 34 are not settled here, and no priority claim is made.

The attaining graph is checked by `C14HairyThirteenWitness.lean` on Lean 4.34.1 with the pinned Mathlib revision. The three exported checks use only standard Lean axioms. This does not verify the upper bound in Lean.
