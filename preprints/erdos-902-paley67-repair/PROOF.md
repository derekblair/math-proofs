# No 20-edge repair of a vertex-deleted Paley 67 tournament

For every vertex of the Paley tournament on 67 vertices, the induced tournament left by deleting that vertex has edge-flip distance at least **21** from any 66-vertex tournament with Schütte's property S4. The proof is a finite, exact, reproducible repair obstruction around this single isomorphism class. It does **not** exclude all order-66 tournaments or improve the general bound f(4)≤67. It is not a Lean proof.

Schütte's property S4 requires a common dominator for each four-set. Graham and Spencer's [constructive paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F6DDB2DE033EE8AD7B5E9BE0EBEDE0D6/S0008439500057842a.pdf/div-class-title-a-constructive-solution-to-a-tournament-problem-div.pdf) records the Paley 67 candidate; [Jeffries](https://arxiv.org/abs/2604.08790) surveys the broader problem. This packet independently checks the Paley 67 instance on every four-set before studying its deletion. No external priority is asserted.

## A necessary covering relaxation

By translation symmetry delete r=66. Let A be the 33 out-neighbors of r, and B the 33 other vertices. There are 330 originally undominated four-sets (holes), all contained in A, because in the full Paley tournament any four-set that loses its only available dominator when deleting r must have been dominated by r. The count of 330 was previously recorded in the [vertex-deletion computation for #902](https://www.erdosproblemaday.com/report/902); the exact replay here recomputes it. Fix a candidate center v. The only edge reversals that can help v cover one of these original holes are reversing its original missing wins into A. Ignore all disadvantages from losing other edges and ignore overlap between the covered hole sets of different centers; this is a relaxation.

The 33 multipliers that are nonzero quadratic residues, acting about r, preserve both A and B and are transitive on each class. Thus only one center per class is needed. A center in A can gain at most 16 wins into A (excluding itself) and a center in B can gain at most 17. Each hole not containing v defines its exact nonempty mask of missing wins for v. The subset-zeta transform computes how many hole masks are contained in each possible subset of wins. Maximizing separately at each cardinality gives the complete center budget profiles; a capped knapsack across the 66 possible centers then bounds the total achievable union by the sum of per-center maxima.

With at most 20 flips and with every center gaining at most 15 wins into A, that upper bound is below 330. Therefore at least one center gains 16 or 17 wins into A. Up to the stabilizer of r this forces one of just 19 edit seeds: all 16 gains at the A center, all 17 gains at the B center, or the B center omitting exactly one of its 17 potential gains. All 17 omissions are checked separately. Treat other edits as arbitrary; they may affect any uncommitted edge. Multiple centers satisfying the condition do not invalidate coverage: every possible repaired tournament extends at least one listed seed after symmetry.

## Exact residual check

With a fixed seed, a currently undominated four-set q requires a later common dominator v outside q. For each v independently branch on the set of all missing v→q arcs, provided each is still editable and the residual flip budget accommodates them. Because we seek supersets of the currently fixed flips, any legal completion lies under one of those branches. Memoize only completely refuted sorted flip sets; break ties in branch ordering deterministically. Up to 48 fixed-seed holes prioritize search; when these no longer include a present hole, the code tests **all** four-sets, so prioritization never assumes that any omitted hole is covered.

As an optional sound root pruning rule, every triple in an S4 tournament has at least five common dominators. Its common dominator set dominates in the following sense: for any outside vertex not in the triple, adding that vertex to the triple forces a member of the set to beat it; the triple itself is beaten by every member. A dominating set of at most four contradicts S4. For one fixed triple distinct new dominators require disjoint missing edges, so sum the least possible costs to reach five. If this cost exceeds the remaining budget the seed cannot work. This also avoids counting recently capped exploratory runs as evidence.

All 19 residual seeds finish at budget 20, with no witness and no cap. Thus the lower bound is 21 flips. The initial 330 holes and the severe concentration forced by the relaxed cover explain why simply deleting a Paley vertex and making a few nearby adjustments does not find an order-66 construction. They imply nothing about unrelated starting tournaments.

Run `sh replay.sh` with Python 3 and C++20. It compares exact coverage and search logs. No randomness, timeout, or capped branch is used as proof evidence.

## Lean-checked arithmetic component

The [Lean budget lemma](../../lean/MathProofs/Erdos902/CoverBudget.lean) checks the numerical envelope for both truncated per-center tables and proves that total cost at most 20 cannot cover 330 holes under that envelope. The exact profile enumerator and the 19 residual searches are still external to Lean. The local Lean 4.34.1 axiom audit is recorded separately.
