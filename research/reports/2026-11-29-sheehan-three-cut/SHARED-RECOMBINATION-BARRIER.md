# Six-port recombination obstruction, and a marked local reformulation of Sheehan

**Status.** A structural obstacle to the remaining five-vertex strip reduction, not a resolution of Sheehan. The shared-edge generalization of the edge-disjoint recombination lemma is false. The stronger statement that all permitted port patterns guarantee an alternative exterior trace is false even for an exterior contained in a simple 4-edge-connected quartic host. There is also an exact reduction from a local marked count to the full Sheehan conjecture. Priority has not been established.

The previous [strip reduction](SixPortStripReduction.md) proves that a minimum-order counterexample cannot contain an induced P6-square, and that an exceptional P5-square would require a spanning exterior Hamilton path Q from ports 2 to 3 and a crosswise two-path exterior cover R with state 04|15 or 05|14. The edge-disjoint case is excluded by Thomason's 1978 two-edge Hamilton-decomposition parity theorem. It is tempting to extend that argument to overlapping Q,R by demanding either a Hamilton path joining an endpoint of Q to an endpoint of R, or a spanning two-path cover joining each Q endpoint to a different R endpoint.

## A 15-vertex counterexample to generic recombination

Take Q=(0,1,...,14) and R consisting of paths (9,10,11) and (6,7,8,3,4,5,12,13,14,0,1,2). Use exactly the union of their edges. The six terminals are S={0,14} and U={2,6,9,11}. Any spanning path system whose endpoints are among these terminals must retain the two edges through each of the five middle vertices 1,4,7,10,13. Hence the consecutive triples are forced paths (blocks).

Compress each triple to a mandatory edge between two **distinct** sockets. Number sockets 0,...,9, with forced edges (0,1),(2,3),(4,5),(6,7),(8,9). The only optional socket edges are

    red:  (1,2), (3,4), (5,6), (7,8)
    blue: (2,5), (3,8), (0,9).

S={0,9}, U={1,4,6,7} in socket labels. The external graph decomposes into three alternating path components: 1--2--5--6 and 4--3--8--7, each with two U endpoints, and 0--9, with two S endpoints. Each of the first two admits either its two red edges (no exposed terminals) or its single blue edge (two exposed U terminals); the third admits either its blue edge or no edge (two exposed S terminals). All choices are independent at the degree level. There are exactly eight possibilities. In particular, a mixed S-U spanning Hamilton path is impossible. If S endpoints and exactly two U endpoints are exposed, either one selected blue edge creates a closed cycle, or S endpoints remain on the *same* path. Q is the only S-S Hamilton path. This is a genuine finite refutation of the generic disjunction, including its variant allowing a second S-S path. The code and Lean certificate test arbitrary selected-edge indicators under the necessary path degrees, not merely one rotation neighborhood.

## A four-port replacement which preserves forced blocks in quartic hosts

The degree-two forcing does not disappear simply by requiring degree 4 or even edge-connectivity 4. For each mandatory socket edge, replace it by a fresh K5 minus the two disjoint edges ab and cd. Attach the left socket to a,b and the right socket to c,d. The interior has five vertices of total degree 4 and exactly four edges leaving it; each socket has two internal attachments.

**Gate proof.** In any spanning collection of disjoint paths whose endpoints are all outside this patch, every interior vertex has selected degree 2. Thus the selected cut size is even. It is nonzero, since otherwise the interior contains a closed all-degree-two component. Using all four edges saturates both sockets and makes the patch together with its two sockets a nonempty closed all-degree-two set. Likewise using exactly two edges at one socket saturates it and makes the patch together with that socket such a set. Neither is possible in a path forest. In a Hamilton cycle of a larger host the same argument uses connectedness: that set is proper and closed. Consequently exactly one edge is used at each socket, and the selected interior is **one spanning path** between these attachments. Contract it to the mandatory socket edge. Conversely any such macro-path lifts by choosing an appropriate across traversal in each copy. There are 12 choices for the indicated K5 minus matching. This is not a uniqueness gadget.

Build the six-port host by adding the square of a five-vertex path at new vertices 35..39 and attaching its six ports at (35,35,36,38,39,39) to the socket sequence (6,1,0,9,7,4). All exterior vertices are of degree 4 except the six distinct sockets, which have degree 3 before gluing. The resulting 40-vertex, 80-edge graph is simple and quartic. For each nonzero vertex we give four explicitly edge-disjoint root paths, checked in Lean. Thus every nontrivial cut has size at least four; the degree gives equality. Independent enumeration of all 82,160 three-edge deletions confirms this. The exterior has exactly the same macro path signatures as the 15-vertex example. This refutes the generic mixed-trace disjunction even in the degree-profile and edge-connectivity setting. In this first example a six-port trace does give another global Hamilton cycle: it comes from R by dropping the actual edge joining the S sockets. The two literal cycles are checked in Lean.

## Stronger obstruction: all nonplanted macro traces fail to close the P5-square

Use the **same five mandatory blocks**, same red edges and S endpoints, but change the three optional blue edges to

    blue: (0,3), (2,7), (6,9).

Now choose the port-to-socket map (1,4,0,9,8,5); the exterior blue path cover is

    R1 = 1,0,3,2,7,6,9,8
    R2 = 4,5.

Its port state is the obstructing crosswise pattern 04|15. Label the seven optional edges by the four red edges in order followed by the three blue edges in order, starting at bit zero. All degree-compatible selected masks are exactly

    15, 29, 38, 52, 75, 89, 98, 112.

Four have a closed cycle component, hence cannot contribute. The four spanning path-forest macro traces and their P5-square completion counts are:

    15   23          1
    52   01|34       0
    98   02|45       0
    112  04|15       0

The exact connected, spanning, degree-two mask check over all 128 exterior masks and 128 internal choices (pruned only by proven necessary degrees) shows the sole macro Hamilton cycle is exterior mask 15, internal mask 99. The latter is the planted strip path 1,0,2,4,3. The check is kernel verified. In the 20-vertex subquartic variant with one degree-two middle vertex per block, there is exactly one full Hamilton cycle (literal undirected DFS, 8,075 recursive calls). In the full 40-vertex quartic variant with the K5-minus-matching replacements, the rooted edge-disjoint certificates and independent triple-deletion census again establish edge-connectivity 4.

The latter graph has **248,832** Hamilton cycles, not one: each of the five blocks admits 12 independent spanning across traversals, and every global cycle has the same single macro trace, so the count is exactly 12^5. The local count, graph degrees, root paths, two literal global cycles, planted Q and R, and macro certificate are kernel checked. The gate proof and the multiplicative correspondence are written arguments; the independent JS replay validates the macro and local counts and the full degree/edge-cut claims. The 20-vertex uniqueness is a literal exhaustive JS check backed by the macro certificate and degree-two projection, not a separate full SimpleGraph Lean uniqueness theorem.

Thus *port signatures alone*, even full 6-port signatures together with the exterior degree profile and 4-edge-connected quartic host, do not force a different macro trace. Actual uniqueness of the exterior Hamilton path is a crucial extra requirement. The full quartic example is emphatically not a counterexample to Sheehan.

## An equivalent local marked-count formulation, with exact amplification

Let G be an arbitrary finite simple quartic graph, let v be a vertex, and split its four incident edges into two pairs L,R. Let h be the number of distinct Hamilton-cycle edge sets of G using exactly one incident edge in each pair.

Delete v. The four distinct neighbors of v become boundary vertices. Make a four-port block by attaching two new sockets, the left to the two L neighbors and the right to the two R neighbors. All internal vertices have degree 4; the new sockets each have two attachments. The number of spanning paths across this block, including their two attachment edges, is exactly h: deleting v from a crossing Hamilton cycle and replacing it by the two sockets is a bijection, with orientation locally fixed from left to right. The gate proof works for **any** such block, not only K5 minus matching.

Use five disjoint copies of this split-vertex block in the full macro-trace obstruction above, preserving all seven socket edges, the six distinct strip attachments and the P5-square. Every socket has two external edges after gluing, hence the resulting graph F is simple and quartic, on 5(|V(G)|-1)+15 = 5|V(G)|+10 vertices. The gate projection forces the unique macro cycle. Conversely every independent selection of an across traversal in each block lifts this cycle. Thus exactly

    H(F) = h^5.

There is no extra factor from orientations or starting positions: each global cycle has a unique edge set determined by its individual block edge sets and its fixed macro edges; conversely each crossing cycle of G determines each block edge set uniquely.

It follows that Sheehan is equivalent to the apparently stronger claim that **for every quartic simple graph, every vertex and every 2+2 split of its incident edges, the crossing Hamilton-cycle count is either zero or at least two**. If the marked claim fails with h=1, the explicit F is uniquely Hamiltonian. Conversely, a uniquely Hamiltonian G has h=1 for a split separating its two used edges at any vertex. This gives a precise alternate local target, not a solution. For another closely related construction and a much broader conditional complexity reduction see the original 2020 Journal of Information Processing paper, [DOI 10.2197/ipsjjip.28.876](https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_876/_pdf/-char/en), especially Theorems 1 and 2 and the quadrapole constructions. Their result links a violation of Sheehan to parsimonious #SAT reductions. We do not assert that the marked formulation is new.

## Verification

- `SharedPathCover.lean`: arbitrary edge-indicator degree classification, no mixed endpoint pair, obstruction to split S endpoints, literal Q/R.
- `FourPortForcedBlocks.lean`: all 128 socket masks, gate arithmetic, literal first 40-vertex quartic host, four edge-disjoint root paths to each nonroot, planted and alternate cycles.
- `SixPortFullTrace.lean`: all exterior mask cases, all 128 interior masks for each valid exterior mask, uniqueness of macro completion, literal second quartic host and root paths, literal Q/R and alternate Hamilton cycles, local 12-path count and 12^5 arithmetic.
- `six-port-shared-recombination-replay.cjs`: independent graph-based replays, both macro tables, 20-vertex literal DFS, both 40-vertex degree and edge-cut audits, independent local permutation enumeration. Run with Node. All 3 Lean files checked on Lean 4.36.0, no sorry or native_decide, only normal Lean axioms.

The ongoing research target is actual path uniqueness in the exterior, potentially equivalent to a local crossing-count conjecture above, or a global alternative not visible at the macro trace. Actual Google search was not available on the attached session (native browser pipe unavailable); hosted primary search found Thomason 1978 and the above 2020 quadrapole paper. No priority or public conjecture-resolution claim.

## Independent Gemini Neon check: a smaller generic counterexample

Gemini 4 Neon XHigh, used interactively as an independent research partner on the public generic disjunction, returned an even smaller 14-vertex union: Q=(0,…,13), R1=(2,1,0,7,6,13,12,11), R2=(5,4,3,10,9,8). Its edges are Q plus (0,7),(6,13),(3,10). We independently verified the assertion by exhaustive path search and a complete degree-mask certificate. The four middle vertices 1,4,9,12 have degree two and are not terminals, so their incident pairs are mandatory. Suppress them to fixed edges (0,2),(3,5),(8,10),(11,13); list optional edges (2,3),(5,6),(6,7),(7,8),(10,11),(0,7),(6,13),(3,10) in bit order. There are exactly ten degree-admissible masks: 31,55,93,117,123,142,166,204,228,234. The only S–S Hamilton mask is 31. The two possible mixed endpoint masks 55 and 93 and the only candidate split S–S cover mask 142 each have an explicit closed degree-two component. Thus the same disjunction fails with unique S–S Q. `NeonShared14.lean` kernel checks all 256 compressed masks, the cycle witnesses and literal Q/R. This independent example is credited to Gemini; the larger exact full macro-trace construction and local count reduction above are our separate derivations. No priority claim.


## Global orientation obstruction

[Directed-cover barrier](DIRECTED-COVER-BARRIER.md) gives simple 4-vertex-connected quartic graphs of arbitrary girth with arbitrarily many odd complementary cycles for which every coherent red/blue orientation admits only the original directed Hamilton cycle. An explicit odd-cycle insertion patch and a general cyclic-cover preservation theorem prove this; the graphs have alternate undirected cycles. This rules out a whole orientation-only strategy, not Sheehan's conjecture itself.
