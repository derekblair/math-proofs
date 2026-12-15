# Hamilton-cycle switching and Sheehan cut theorems

Import `MathProofs.Sheehan` for the graph theorems. The [entry points](../MathProofs/Sheehan/Main.lean) use finite simple graphs with Hamilton cycles represented by edge sets. The set must consist of graph edges, be connected on the full vertex type and give every vertex degree two. Distinct edge sets distinguish cycles independently of starting point and orientation.

## What the cut theorems guarantee

Let a Hamilton cycle `R` in a finite simple 4-regular graph have two complementary cycles on the shores `X` and `Xᶜ`. The cut consists entirely of edges of `R`. Its labels distinguish edges even when two meet at the same vertex.

| Hypothesis | Lean conclusion |
|---|---|
| At most eight cut edges | [`Sheehan.twoCycle_small_cut_headline`](../MathProofs/Sheehan/Main.lean) gives a second Hamilton cycle. Equivalently, a uniquely Hamiltonian graph of this form would require at least ten cut edges by `Sheehan.twoCycle_cut_at_least_ten`. |
| Two or four cut edges | [`Sheehan.hamilton_reroute_small_boundary`](../MathProofs/Sheehan/SmallBoundary.lean) preserves the crossing set and every outside edge of `R`. |
| Six cut edges | [`Sheehan.sixCut_twoCycle_headline`](../MathProofs/Sheehan/Main.lean) gives another Hamilton cycle using all six, or at least nine distinct pairs that each occur as the exact cut set of a Hamilton cycle. |
| Eight cut edges | [`Sheehan.eightCut_twoCycle_headline`](../MathProofs/Sheehan/Main.lean) gives a second Hamilton cycle using exactly two, four or eight cut edges, for arbitrary shore sizes and support graphs. |
| Eight cut edges and at least one of the two singleton support graphs or their complements lacks a perfect matching | [`Sheehan.eightCut_support_headline`](../MathProofs/Sheehan/Main.lean) gives a second Hamilton cycle using exactly two, four or eight cut edges. The theorem has no extra certificate hypothesis. |
| Eight cut edges and either shore has at most twelve vertices | [`Sheehan.eightCut_short_shore_headline`](../MathProofs/Sheehan/Main.lean) gives the same conclusion for every support graph and any size of the opposite shore. |

A singleton support edge joins two labels if the shore has a spanning path with those endpoints whose unused internal edges form a spanning three-path cover on the other six labels. A single vertex can form a path with two labels. The complement is taken on the 28 unordered pairs of distinct labels. A path with an arbitrary unused edge set does not suffice for this definition.

## Rerouting with one or two paths

[SmallBoundary](../MathProofs/Sheehan/SmallBoundary.lean) needs only a finite simple graph, a Hamilton cycle `R` and an edge-disjoint cycle on a proper vertex set `X`. Count only edges of `R` leaving `X`. With at most four, the outside paths give one or two artificial edges closing the inside paths. A loop would either collapse a spanning path to one vertex or pair two labels already paired inside, disconnecting the alternating union. The closed red cycle and the disjoint cycle form a quartic multigraph. Mark the artificial edges, adding a second mark from the closed red cycle if necessary. Thomason parity gives another decomposition with both marks together. Delete the artificial edges and restore the old outside paths. This changes the internal edge set and preserves every edge choice outside `X`.

## The eight-cut proof for arbitrary shores

Assume no other Hamilton cycle uses two, four or eight cut edges. The [reduction](../MathProofs/Sheehan/EightCutParity.lean) `eightCut_to_realized_data` retains both shore graphs and identifies their actual split parities. A completion adds four artificial edges between the eight labels. The profile bit counts modulo two the Hamilton decompositions with all four added edges on one cycle.

1. Fix a partition of the labels into blocks `B,D` of size four. Fix the pairing on `D`. On `B` let the three pairings be `I,J,L`. [`Cell.exchange`](../MathProofs/Sheehan/EightCutCert/Exchange.lean) compares the two completions using `I` and `L`. A split separating the two blocks is determined by the internal edge subset of the cycle carrying the edges on `B`. Both that subset and its complement must be spanning two-path covers with pairings differing from the respective closing pairings. If all covers on `B` have pairing `J`, exactly the same subsets work for both completions. This includes the empty case and completions that would create a loop.
2. By the [exchange rule](../MathProofs/Sheehan/EightCutCert/ExchangeRule.lean), if the profile bits differ, either there is a two-cover on `B` avoiding `J` or at least one of the four pairs in `I ∪ L` has singleton permission on this shore. Otherwise the singleton bits vanish and the pair parity law equates each profile bit to the same split parity.
3. [ModelReduction](../MathProofs/Sheehan/EightCutCert/ModelReduction.lean) transports this rule through permutations to 13 pairs of profile words with odd pairing. [Clauses](../MathProofs/Sheehan/EightCutCert/Lines/Clauses.lean) checks each comparison against the words and rejects the missing-matching clause type. The 448 variables and the propagation checker are shared with the support argument below.
4. [Orbit00](../MathProofs/Sheehan/EightCutCert/Lines/Orbit00.lean) through [Orbit12](../MathProofs/Sheehan/EightCutCert/Lines/Orbit12.lean) check 9,415 initial clauses including 733 comparisons and 3,544 reverse unit propagation steps. [`Lines.refute`](../MathProofs/Sheehan/EightCutCert/Lines/Unsat.lean) excludes every case. [Result](../MathProofs/Sheehan/EightCutCert/Lines/Result.lean) applies this to the two actual shores. No matching hypothesis, shore enumeration or external solver premise enters this proof.

## Independent proof using a missing perfect matching

1. [EightCutParity](../MathProofs/Sheehan/EightCutParity.lean) proves the pair and sum split laws, extracts actual path covers and splices them. Without a two-crossing Hamilton cycle the supports are disjoint. A missing perfect matching in one complement therefore also rules out a perfect matching on the opposite shore. After orienting the cut and relabelling the ports, `eightCut_to_parity_model` constructs an `EightCutParityModel` from any putative counterexample.
2. [Tables](../MathProofs/Sheehan/EightCutCert/Tables.lean) and [ModelReduction](../MathProofs/Sheehan/EightCutCert/ModelReduction.lean) identify the 105 perfect matchings with `Fin 105`. They verify the matching-connectivity matrix, its eight-bit row coordinates and the mod-two pairing. Two successive permutations reduce the ordered profiles with odd pairing to 13 representatives. The theorem `parityModel_to_canonical_orbit` proves coverage. No minimality of the list is needed.
3. The lifted Boolean assignment has 28 singleton permission bits and 420 bits for the two shores, 70 four-label blocks and three pairings per block. Each of the latter bits says the shore supports a two-cover **different from** the indexed pairing. `origClause_sound` proves the selected clauses from these semantics. These are necessary conditions, so it suffices to refute a subset of the clauses.
4. [RupKernel](../MathProofs/Sheehan/EightCutCert/RupKernel.lean) proves soundness of reverse unit propagation. To justify a derived clause, falsify its literals and propagate earlier clauses until a contradiction. [Orbit00](../MathProofs/Sheehan/EightCutCert/Orbit00.lean) through [Orbit12](../MathProofs/Sheehan/EightCutCert/Orbit12.lean) check 7,679 initial clauses and 2,741 derivations in total, ending with an empty clause in each case.
5. [Unsat](../MathProofs/Sheehan/EightCutCert/Unsat.lean) proves `Sheehan.EightCutParity.eightCutParityModel_isEmpty` and applies `eightCut_support_second_hamilton_of_unsat` to it. The resulting `eightCut_support_second_hamilton` is unconditional under the graph hypotheses. This proof uses the checked-in Lean tables. It requires neither the dossier's CNF generator nor the external LRAT file.

## Direct proof for four or five vertices

[`eightCut_to_parity_data`](../MathProofs/Sheehan/EightCutParity.lean) separates the parity and splicing constraints from the extra assumption about a missing matching. [EightCutShort](../MathProofs/Sheehan/EightCutShort.lean) retains the actual short shore. The four red paths can be grouped in pairs so that every choice of one end from each path in a pair gives a blue edge. In a square take opposite edges. In a pentagon pair the sole red chord with the singleton at the common blue neighbor of its ends. The other two singletons are adjacent. Removing a blue joining edge proves singleton support. Adding two such edges to the red paths at the opposite ends realizes the two-cover. The lemma `supported_split_forbidden` shows that any completion containing those two pairs must have even parity on the opposite shore in a counterexample. But the reference parity is odd. The kernel checks all 256 profile words for each pairing of the four vertices and shows that one of four completions has odd parity.

## Exhaustive proof for six through ten vertices

[EightCutShort.Shore](../MathProofs/Sheehan/EightCutShort.lean) packages the actual internal graph, its red four-path cover, the complementary blue Hamilton cycle, and their links to the parity data. The reduction `second_of_no_shore` only assumes the absence of another Hamilton cycle using two, four or eight cut edges. A six-crossing cycle is allowed.

1. [Frame](../MathProofs/Sheehan/EightCutCensus/Frame.lean) numbers the vertices in blue cyclic order. Simplicity makes the `n − 4` red edges a sublist of the diagonals. [Symmetry](../MathProofs/Sheehan/EightCutCensus/Symmetry.lean) chooses a numbering maximizing a sum of positive diagonal weights. A rotation or reflection of a partial choice can already beat the score of every extension in the current numbering. Such a branch cannot contain the maximizer.
2. [Paths](../MathProofs/Sheehan/EightCutCensus/Paths.lean) checks the edges of walks, endpoint labels, vertex degrees and spanning condition. The lemma `align` matches labels vertex by vertex. Connectivity along the fixed red paths forces the resulting permutation to preserve the reference matching `P = 01|23|45|67`. This handles two labels at one vertex.
3. [Closure](../MathProofs/Sheehan/EightCutCensus/Closure.lean) proves `odd_row`. The opposite shore has odd closure parity at `P`. In any labelling preserving `P`, each of five lists of completions contains at least one with odd closure parity. This follows by checking all 256 words for the matching-connectivity profile.
4. [Certificate](../MathProofs/Sheehan/EightCutCensus/Certificate.lean) chooses one list and rules out every member. A two-cover on the short shore realizing the artificial pairing on either block forces the opposite split bit to vanish. If two singleton bits for that split also vanish, the pair identity rules out odd parity. Alternatively, three vanishing splits suffice by summing the pair identities. Singleton support is proved by deleting a blue edge joining different red paths or by [an explicit edge partition](../MathProofs/Sheehan/EightCutCensus/Literal.lean). Four ten-vertex certificates use the latter method.
5. [Search](../MathProofs/Sheehan/EightCutCensus/Search.lean) proves that both choices at each fork cover the parent state. Other leaves check a length bound, excess degree, closed component or improving symmetry. The following counts describe the checked proof trees. Coverage does not depend on the counts or on uniqueness of representatives.

| Shore order | Path certificates | Better symmetry | Too few diagonals | Excess degree | Closed component |
|---:|---:|---:|---:|---:|---:|
| [6](../MathProofs/Sheehan/EightCutCensus/Order6.lean) | 6 | 15 | 3 | 0 | 0 |
| [7](../MathProofs/Sheehan/EightCutCensus/Order7.lean) | 29 | 70 | 13 | 2 | 1 |
| [8](../MathProofs/Sheehan/EightCutCensus/Order8.lean) | 242 | 439 | 100 | 13 | 16 |
| [9](../MathProofs/Sheehan/EightCutCensus/Order9.lean) | 2,273 | 3,323 | 942 | 269 | 187 |
| [10](../MathProofs/Sheehan/EightCutCensus/Order10.lean) | 25,325 | 31,816 | 11,310 | 6,156 | 2,759 |

For a small worked proof, start with `Order6`. For larger branching proofs, [Packed](../MathProofs/Sheehan/EightCutCensus/Packed.lean) decodes hexadecimal numbers into the same walk and split witnesses. The checker validates the resulting data. [Order10](../MathProofs/Sheehan/EightCutCensus/Order10.lean) joins 47 [subtrees](../MathProofs/Sheehan/EightCutCensus/Ten/) with the remaining smaller branches.

## Interval proofs for eleven and twelve vertices

Write a word with one bit per diagonal in lexicographic order, most significant bit first. A candidate's word is maximal in some cyclic numbering. The [range proof](../MathProofs/Sheehan/EightCutCensus/Parallel/Range.lean) works even when several numberings tie. Every prefix covers an interval. For example, among five-bit words, `101` covers 20 through 23. Any word in that interval includes the edges of `10100` and uses only edges of `10111`.

* [Bits](../MathProofs/Sheehan/EightCutCensus/Parallel/Bits.lean) and [Interval](../MathProofs/Sheehan/EightCutCensus/Parallel/Interval.lean) prove the meaning of each bit in a batch. A shift aligns each upper word with the next lower word. The successor test and the outer endpoints establish coverage.
* [Prune](../MathProofs/Sheehan/EightCutCensus/Parallel/Prune.lean) checks size, degree and symmetry bounds. Once the lower word has all `n − 4` edges, the only possible candidate is that word. A nonempty closed set of degree-two vertices is impossible because no label is reachable from it.
* [Cover](../MathProofs/Sheehan/EightCutCensus/Parallel/Cover.lean) checks degrees, label multiplicities and reachability. [Pool](../MathProofs/Sheehan/EightCutCensus/Parallel/Pool.lean) validates two-covers against the available edges. [Block](../MathProofs/Sheehan/EightCutCensus/Parallel/Block.lean) applies the same odd-completion argument as for smaller orders. Cases requiring explicit singleton partitions or more than six two-covers use the original walk verifier.
* [Decode](../MathProofs/Sheehan/EightCutCensus/Parallel/Decode.lean) expands compact data to a literal [table](../MathProofs/Sheehan/EightCutCensus/Parallel/Data.lean) of naturals. [Check](../MathProofs/Sheehan/EightCutCensus/Parallel/Check.lean) proves soundness for **any** such table. A valid proof requires the kernel to check all intervals, including the boundary between consecutive batches.

| Shore order | Diagonals | Intervals | Path certificates | Better symmetry | Too few diagonals | Excess degree | Closed component |
|---:|---:|---:|---:|---:|---:|---:|---:|
| [11](../MathProofs/Sheehan/EightCutCensus/Order11.lean) | 44 | 1,007,957 | 311,279 | 220,378 | 151,874 | 283,049 | 41,377 |
| [12](../MathProofs/Sheehan/EightCutCensus/Order12.lean) | 54 | 15,166,203 | 4,182,205 | 2,719,433 | 2,257,672 | 5,343,627 | 663,266 |

These counts describe the supplied proofs. The theorem requires no count of orbits or assumption of a unique maximal numbering. [Result](../MathProofs/Sheehan/EightCutCensus/Result.lean) applies `no_short_shore` to the graph reduction. [Main](../MathProofs/Sheehan/Main.lean) allows either orientation of the cut. The theorem has no hypothesis about a search, a solver, the other shore's order or either support graph.

## Other theorem families

| Modules | Formal scope |
|---|---|
| [Multigraph](../MathProofs/Sheehan/Multigraph.lean) and [Thomason](../MathProofs/Sheehan/Thomason.lean) | Berman's prescribed-degree spanning-tree parity and Thomason's Hamilton-decomposition parities for loopless 4-regular multigraphs. Parallel edges keep distinct labels. |
| [PortCut](../MathProofs/Sheehan/PortCut.lean) and [SixCut](../MathProofs/Sheehan/SixCut.lean) | Restriction and splicing of compatible covers, artificial completions, and the 128 parity states on 15 six-label matchings. At least 12 pairs per shore give the intersection bound of nine. |
| [FourCutSwitching](../MathProofs/Sheehan/FourCutSwitching.lean) | For two edge-disjoint Hamilton cycles and a four-edge cut with at least two vertices on each side, one can keep the red cut edges and all red edges on one shore. One red mark on each shore and one red cut mark can also be kept. The two-plus-one results have alignment or coincident-port hypotheses. |
| [EightCutRectangles](../MathProofs/Sheehan/EightCutRectangles.lean) | A pairwise vertex-disjoint pool admits a nonempty Hamiltonian switch exactly when it contains a twisted rectangle or an interlacing pair. Signed and ordered criteria and the odd shore of order `2k + 15` give sufficient conditions. |
| [WeakDomination](../MathProofs/Sheehan/WeakDomination.lean) | A port-counting obstruction, seven covers of an eight-vertex block, and a simple 4-regular graph of order `40k` for every positive `k` with `7^k` distinct Hamilton cycles failing the weak domination criterion. This obstructs a proof strategy. |
| [WeakConnectivity](../MathProofs/Sheehan/WeakConnectivity.lean) | `connected_exp_weak_dom_obstructions` also proves four-vertex connectivity for this very graph. After three or fewer deletions, every surviving component meets every block and contains all ports of an intact block. |
| [QuarticPacking](../MathProofs/Sheehan/QuarticPacking.lean) | For any finite simple quartic graph of order `m`, `packing_lower` gives a set with pairwise disjoint closed neighborhoods of size at least `⌈m/17⌉`. By `packing_upper` every such set has size at most `⌊m/5⌋`. |
| [Odd guard](../Mathproofs/Combinatorics/SheehanOddGuardModule.lean) and [fixed matchings](../Mathproofs/Combinatorics/SheehanBothFixedMatchings.lean) | The original PR's two finite modules check 512 masks and two enumerations of 22 matchings with one connected result apiece, plus a different cyclic ordering. The enumeration counts refer to the functions defined there. |
| [VertexConnectivity](../MathProofs/Sheehan/VertexConnectivity.lean) and [fixture](../Mathproofs/Combinatorics/SheehanFixtureConnectivity.lean) | `FourVertexConnected.of_routes` uses four roots, each with four internally disjoint walks to each other target. The fixture module verifies these walks and degree four directly from `SheehanBothFixedMatchings.graphNeighbors`. Import `Mathproofs.Combinatorics.SheehanFixtureConnectivity` separately. |

## Limits and evidence

The unrestricted eight-cut proof covers every shore order, including the range of the [dossier census](../../research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-short-side.md). Sheehan's conjecture remains open. The two-cycle argument leaves cuts of size ten or more unresolved in general. With more blue cycles, local rerouting still excludes any blue cycle with at most four red edges leaving it. Other open tasks include the general lift of arbitrary quartic skeletons and the proof that the fixture enumeration accounts for every Hamilton cycle retaining a fixed rim matching. The [preprint](../../preprints/sheehan-hamilton-switching-cuts/paper.pdf) and [verification receipt](../../VERIFY-149.md) record the claims and checks.
