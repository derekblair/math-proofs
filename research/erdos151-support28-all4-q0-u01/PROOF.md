# Close the all-four triangle with zero or one extra visible edge

Use the preceding all-four reduction: the three degree-ten exceptions form a triangle whose edges have selected codegree four and all other selected edges have codegree three; H consists of the nine shared ordinary neighbors, P the six private ordinary neighbors, and Z the ten vertices with no exceptional neighbor. All ten Z vertices touch visible V=H∪P, and only u=k+y∈{0,1} non-chart visible edges remain. Here k counts added H–P edges and y added P–P. Every H has two unaccounted slots and every P has four, inducing a P4. A visible vertex missing Z would need two or four added incidences, respectively; with u≤1 this is impossible. Hence all fifteen visible vertices touch Z.

## Exact Z shells

Use the same exact degree and signed Wagner shell generators as in the preceding pieces. For u=0 there are 169 degree lists and 8864 sealed Z shells; for u=1 there are 145 lists and 674 shells. There are zero node-budget overflows. The required triangle lower bounds are respectively 3T_Z≥30 and 3T_Z≥36. Every neighbor link in the Z graph is an induced subgraph of Wagner. The proof of the exact future-vertex symmetry and signed chart pruning is unchanged.

For the attachment scan, let C be the sum of the component counts of induced Z-neighbor forests over visible vertices. Then C=(42−2u)−3(19+u)+3T_Z. Each visible vertex contributes one baseline component. If z is Z-isolated, all eight of its visible neighbors that are not singleton contacts consume an excess component; if z is a Z-leaf, four of its seven visible neighbors do not meet its sole Z-neighbor (there are exactly three visible witnesses for that Z-edge) and must either be singletons or consume an excess component. There are at most u singleton visible vertices. These tests are safe early exclusions.

## Exact visible attachment relaxation

For each remaining Z shell, the necessary visible attachments have one of these multisets of sizes:
```
u=0: H has nine pairs; P has six quadruples.
u=1,k=1: H has eight pairs and one singleton; P has five quadruples and one triple.
u=1,y=1: H has nine pairs; P has four quadruples and two triples.
```
Each P quadruple must induce P4, and a P triple must induce P3 or an edge plus isolated vertex (an induced subgraph on three of the four P4 slots). Choose these vertex subsets with repetition allowed, checking each vertex's residual number 8−deg_Z of visible neighbors and each Z-edge's residual visible witness number 3−codegree_Z. In the residual H problem, each Z-edge must occur as a pair exactly as often as it has unmatched witnesses. After accounting for these pairs, match the remaining vertex incidences in a multigraph on nonedges of Z (and use the possible H singleton). Parallel pairs are allowed; this is only a necessary relaxation. The exact match routine does not assume the actual visible identity of any pair.

The P search prunes a vertex whose positive lead in residual incident-edge-witness count over residual attachment degree cannot be supplied by internal slots of the remaining paths. If such a deficit exists, branch on a remaining path having that vertex as an internal slot; if none, take any one path type still available. This covers every multiset, since chosen paths can be reordered arbitrarily. Full signed shell and attachment receipts agree with this source. No attachment case uses its budget. There are no u=1 survivors. There are eight u=0 survivors, all with T_Z=10.

## Final all-chord contradiction at u=0

Here C=15, so every visible Z-neighbor forest is connected. Each H has precisely two Z neighbors and they are adjacent. In a Wagner chart for H, the exceptional parents are adjacent slots. Of the other six slots, four are accounted ordinary neighbors (two seen by each parent) and the last two are the Z slots. Adjacency of these last two forces the parent pair to occupy an opposite-spoke Wagner edge; the four accounted slots then induce a matching with one endpoint in each parent side. This slot fact can be verified directly on the eight-cycle with opposite chords.

Every visible edge at u=0 is accounted in an exceptional chart, so it requires a common exceptional neighbor. If an accounted slot of H were a private vertex P_i of parent i, it could not meet an opposite-side accounted slot: the latter does not see i (the two sides are disjoint). But the perfect cross-matching requires such an adjacency. Thus no H sees any P, which contradicts the exceptional-chart incidence 6−2c≥4 between paired and private vertices at each exception, with c∈{0,1} the number of private-pair edges there.

As an independent finite check of this terminal, regenerate the exact eight- and ten-degree atlases. A protected degree-ten chart with exactly two adjacent high slots and no lows has five possibilities. Each parent chart assigns their remaining slots to the two corresponding common triples and to two private slots. Label first occurrences canonically, and try all permutations in previously named groups. This gives 10, 60, 360 possible forms for the successive charts. The exact signed gluing, degree and ordinary Wagner partial-fit filters leave 138,636 unique necessary signed blocks, of which zero has the required perfect cross-matching at all nine H when unknown visible edges are set absent (u=0). This check is redundant to the written contradiction.

Replay with `bash replay.sh`. This closes the all-four residual triangle together with the preceding q/u packets. It is a finite exact proof, not Lean.
