# Sharp strong-clique bound for every forbidden even cycle at large degree

For every k ≥ 4 and degree cap Δ ≥ 7(k−1)−max(1, floor((k−1)/100)),
the exact maximum strong-clique size in a finite graph with no cycle
of length 2k is (2k−1)Δ−binom(2k−1,2). The [upper bound and attaining
family](SharpExtremalHundred.lean) both pass Lean in one end-to-end
replay with `bash replay-sharp-extremal-hundred.sh`. No matching-size
assumption is needed. This sufficient cutoff is not claimed optimal.
The previous fully checked cutoff was 7(k−1)−1.

This proves a corrected large-degree version of [Conjecture 7 of
Cames van Batenburg, Kang and Pirot](https://arxiv.org/html/1903.06087#S1).
The original boundary claim has a [Lean counterexample family](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L370).
The separate k = 3 result has [its own stronger Lean proof](https://github.com/derekblair/math-proofs/blob/cde0700bbc61b4a6f5a598285bbd78178ca46348/research/dossiers/c6-strong-clique/C6Sharp.lean#L6318).

## Earlier quadratic proof

The initial paper argument below uses the sufficient degree
condition Δ ≥ binom(2k−1,2)+4(2k−1)−5. Later sections record
the subsequent proof milestones.

## The weighted path lemma

In a complete graph with weights 1 and 2 and at least $s+1$ vertices, every positive even $s$ occurs as the weight of a simple path. Extend a simple path at one end while staying at most $s$. If it stalls below $s$, its weight is $s-1$: at least one vertex is unused and every prospective extension has weight at most 2. Call the resulting path $P$.

For any path of weight $s-1$, an edge of weight 1 from either endpoint to an unused vertex finishes immediately. Otherwise both endpoints have only weight-2 edges to unused vertices. If an endpoint edge of $P$ has weight 1, delete that endpoint and extend at the other by one unused vertex, giving weight $$s-1$-1+2=s$. If neither endpoint edge is weight 1, delete the first vertex and append an unused vertex at the last endpoint. This preserves weight $s-1$. Repeat. The initial weight was odd, so the initial path has a weight-1 edge. Before it can be removed, it becomes the first edge and the previous rule finishes. Every shift is simple and always has an unused vertex.

## The weighted cycle lemma

In a complete graph on $2k-1$ vertices, with weights in ({1,2}) and at least one edge of weight 2, there is a simple cycle of weight $2k$. Start at a weight-2 edge and greedily extend its path by weight-2 edges at either end. Stop if the path reaches $k$ vertices, or if neither endpoint can extend.

If the path reaches $k$ vertices and its closing edge has weight 2, close it. Otherwise its closed cycle weighs $2k-1$. Take any vertex (x) outside it. If the weights from (x) to consecutive path vertices ever differ, replace that path edge by a two-edge route through (x), adding (1+2-2=1). If the incidences are all weight 1, replace the weight-1 closing edge by the route through (x), also adding 1. If they are all weight 2, close the path on its first $k-1$ vertices using (x); the resulting $k$-cycle has all weights 2.

Otherwise the path has $t$ vertices, with $2\le t<k$, and both endpoints have weight 1 to every unused vertex. There are $2k-1-t\ge 2(k-t)+1$ unused vertices. Find a simple path of even weight $2(k-t)$ on them by the first lemma. Join its endpoints to the two endpoints of the first path. The paths are disjoint, and their closing edges give total weight $2(t-1)+2(k-t)+2=2k$.

Both constructions use at most quadratically many weight lookups, including the initial search for a doubled edge. This complexity describes the witness construction for the complete weighted input, not a runtime improvement claim for general graph algorithms.

## Transfer to strong cliques

Write $H$ for the selected edge set of a strong clique of $G$. By [Cho, Choi, Kim and Park, Lemma 4.3](https://arxiv.org/html/2003.10139#S4), a matching of $2k\ge6$ selected edges forces a $C_{2k}$. Take a maximum matching of $H$, of size $m\le n$. An outside vertex is one not covered by this matching.

Call an endpoint heavy if it has at least $n-1$ selected neighbors outside the matching. In a matched pair with a heavy endpoint, the partner has no selected outside neighbor; otherwise two distinct outside neighbors replace that matched edge by two selected edges. Thus there is at most one heavy endpoint per pair. Write $P$ for the heavy endpoints and $q=|P|$.

For nonadjacent $u,v\in P$, there are at least $k$ common ambient outside neighbors. If not, there are at least $k-1$ selected neighbors $x_i$ of $u$ outside the matching and not adjacent to $v$, and $k-1$ selected neighbors $y_i$ of $v$ outside the matching and not adjacent to $u$. These lists are disjoint. Strong adjacency of $ux_i,vy_j$ forces every $x_i y_j$. The cycle $u,x_1,y_1,v,y_2,x_2,y_3,x_3,\ldots,y_{k-1},x_{k-1},u$ has length $2k$, a contradiction.

Give pairs in $P$ weight 1 if ambient adjacent and weight 2 otherwise. Any simple cycle of weight $2k$ lifts to a simple $C_{2k}$: each of its at most $k$ doubled edges has at least $k$ choices for a common outside neighbor, so choose the representatives greedily without repetition. When $q=n$, the weighted cycle lemma therefore forces an ambient $K_n$ on $P$.

Two partners of distinct heavy endpoints cannot form a selected edge. Such an edge and two distinct selected outside edges from their heavy endpoints would replace two matched edges by three. When $q=n$, every matched pair is heavy, so this fact, the absence of outside neighbors at heavy partners, and maximum matching together imply that every selected edge touches $P$. At most $n\Delta-\binom{n}{2}$ ambient edges meet $P$, because its complete induced graph was counted twice in the degree sum.

If $q<n$, put $\ell=n-q>0$. The selected edges meeting $P$ contribute at most $q\Delta$. The selected edges avoiding $P$ number at most

$$
\binom{2m-q}{2}-\binom{q}{2}+2(m-q)(n-2).
$$

The first two terms count internal matching-support edges other than heavy-partner pairs. The last counts selected edges from nonheavy pairs to outside vertices. No selected edge joins two outside vertices, and heavy partners have no selected outside neighbors. Since $m\le n$, the displayed bound is at most $\ell(4n-5)$, using $\binom{n+\ell}{2}-\binom{n-\ell}{2}=\ell(2n-1)$. If $\Delta\ge\binom{n}{2}+4n-5$, then $\ell\Delta\ge\binom{n}{2}+\ell(4n-5)$, which gives the asserted upper bound.

Finally take a complete graph on $n$ vertices and attach $\Delta-(n-1)$ private leaves at every vertex. A cycle cannot use a leaf, and there are only $2k-1$ other vertices, so this graph is $C_{2k}$-free. Any two of its edges either intersect or have adjacent core endpoints. It has maximum degree $\Delta$ and exactly $n\Delta-\binom{n}{2}$ edges.

## Earlier bounds and replay

[Cho, Choi, Kim and Park, Theorem 1.5](https://arxiv.org/html/2003.10139#S1) obtained the same leading coefficient with additive term +n². The statement here replaces that additive term by the exact −n(n−1)/2 above the stated degree threshold. The weighted lemmas do not require any finite catalogue or SAT certificate.

Run `python witness.py` to check the constructive weighted arguments. The supplied replay checks all 1,023 applicable labeled cases on five vertices (every input except all weights 1, including the all-2 case), 6,720 seeded cases on up to 63 vertices, and 8,768 even-path constructions. These are checks of explicit witnesses, not a substitute for the proof or Lean.

## Improved linear paper cutoff

[The joint outside-and-partner count](COUPLED-CUTOFF.md) improves the
sufficient degree from 9(k−1) to 7(k−1). An elementary proof at 8(k−1)
uses no Erdős–Gallai estimate. The matching cap remains a published
input to both paper variants. Run `node coupled-cutoff-check.js` for
exact arithmetic and single-pair checks.

The elementary large-heavy-core density transfer now replays under
Lean 4.34.1 and pinned Mathlib via `bash replay-degeneracy.sh`.
It first turns a long path of missing heavy-core edges into a
Mathlib simple cycle in the original ambient graph. Then it deletes
low-degree vertices in the complement to bound its edge count.
See [the output](path-degeneracy-replay.log). The separate paper cycle for the single-pair case is not formalized.

The [first complete linear-cutoff upper assembly](PreliminaryLinearAssembly.lean)
checks both matching branches at Δ ≥ 10(k−1), with only the published
matching cap as an external graph-theoretic input. Replay with
`bash replay-linear-elementary.sh`. This does not formalize the attaining family.

The [coupled Lean upper assembly](CoupledCutoffAssembly.lean) improves the
verified cutoff to Δ ≥ 8(k−1), still conditional only on the published
matching cap. It uses [the joint edge count](CoupledEdgeBudget.lean) and
[the single-deficit handshaking bound](SingleDeficitDensity.lean) in
place of the separate one-pair cycle. Replay with
`bash replay-coupled-cutoff.sh`; see [kernel output](coupled-lean-replay.log).
The sharper 7(k−1) bound for k ≥ 4 is verified below. The only
external graph-theoretic premise used by the Lean upper bound at
8(k−1) is the published maximum matching cap.

[The attaining graph](GeneralAttainment.lean) now verifies the exact
edge count, degree bound, strong adjacency of all edges, and absence of
the forbidden cycle for every k ≥ 3 and Δ ≥ 2k−2. In particular the lower
bound needs no matching-cap premise. Replay with `bash replay-attainment.sh`
and see [the kernel output](attainment-replay.log).

The [bipartite-fan case of the matching cap](MatchingCapBipartite.lean)
is now Lean-verified. An endpoint of one matched edge sees at least k
other matching pairs. If both oriented sides of its fan are independent,
the pairs admit an alternating path that closes to an actual 2k-cycle.
Replay with `bash replay-matching-cap-bipartite.sh`. The published steps
that enforce both independence conditions (Claims 4.4–4.6) remain to be
formalized, so the global matching cap is still an explicit premise.

The [special matching classification](SpecialMatchingPaths.lean)
verifies the two-edge obstruction and longer paths from the special
shape. The [general path induction](MatchingPathInduction.lean) verifies
the recursive step of Lemma 4.2, leaving two short local repair cases
as explicit premises. Replay with `bash replay-matching-path-induction.sh`.
This is progress toward the cap, not a proof of the cap.

Both short repair cases of Lemma 4.2 now pass Lean, so
[the complete compatible-path lemma](MatchingPathRepairs.lean) has no
repair premise. The [terminal-pair invariant](MatchingPathTerminal.lean)
and [ambient matching-to-pair-label transfer](MatchingPairRelabel.lean)
also pass Lean. Replay with `bash replay-matching-path-complete.sh`.
Claims 4.4–4.6 are still needed for the general matching cap.

The [left-side triangle exclusion for k≥4](MatchingCapLeftLarge.lean)
now verifies Claim 4.4 in that range, including the exact-length path
closure and the endpoint contacts forced by symmetry. The k=3 case
and right-side Claims 4.5–4.6 remain. Replay with
`bash replay-matching-left-large.sh`.

For k ≥ 4, [the full matching cap](MatchingCapAssembly.lean) now
passes Lean on the original ambient graph. Both right-side cases
are verified, including the k=4 length-three repair via exclusion of
special configurations. The theorem
`sharp_coupled_large_no_matching_premise` removes the explicit bound on
the maximum matching. A maximum matching is supplied as a parameter;
the separate k=3 cap is not yet in this bundle.
Replay with `bash replay-matching-cap-large.sh`.

[The end-to-end upper bound](SharpExtremalLarge.lean) now obtains its own
maximum matching. For every k ≥ 4 and Δ ≥ 8(k−1), the upper bound and
the verified attaining graph together give the exact extremal value,
without any matching parameter or external graph-theoretic premise.
The separate end-to-end C₆ proof is in draft PR #177; the k=3 matching
cap itself is not yet in this bundle. Replay with
`bash replay-sharp-extremal-large.sh`.

The [Erdős–Gallai path bound in induced-edge form](PathDensityTheorem.lean)
now passes Lean. In the high-minimum-degree branch, overlapping
endpoint contacts give a cyclic order on a longest path. Rotating it
shows its vertices have no exit, which allows deleting the whole set.
Replay with `bash replay-erdos-gallai-path.sh`.

[The one-degree paper improvement](MINUS-ONE-CUTOFF.md) lowers the
uniform sufficient cutoff to 7(k−1)−1. The Markdown document is the paper proof; the final Lean assembly is linked above.
Replay the finite arithmetic and small-graph controls with
`node minus-one-cutoff-check.js`.

[HeavyCoreErdosGallai.lean](HeavyCoreErdosGallai.lean) applies the
path density bound to the missing edges on the actual heavy core.
[HeavyEvenPathLift.lean](HeavyEvenPathLift.lean) supplies an actual
simple ambient path of any positive even length below the core size
and at most 2k. Its support stays in the core and the free set.
Replay with `bash replay-heavy-density-and-path.sh`.

[The unconditional 7(k−1) theorem](SharpExtremalSeven.lean) now passes
Lean for all k ≥ 4. It extracts a maximum matching internally. When
there is one fewer heavy root than the target, the even path closes
through two roots’ partners and a light port if that port sees every
heavy partner. This saves two incidences per light pair. The other
large-core cases use the Erdős–Gallai complement bound. Combined
with the previously verified attainment family, this gives the
exact maximum at every Δ ≥ 7(k−1). The extra degree improvement to
7(k−1)−1 is now verified by the separate final assembly above.
Replay with `bash replay-sharp-extremal-seven.sh`.

[The refined light-pair budget](LightPairOmittedSaving.lean) passes
Lean: it recovers at least one omitted edge per deficit slot for four
or more slots, and two edges for three slots. Distinct combinations
of large pairs forbid distinct internal edges; the proof also handles
absent matching slots without treating them as actual edges or vertices.
Replay with `bash replay-light-pair-saving.sh`. This is a component of
the final one-degree proof.

[The one-degree reduction](SharpExtremalMinusOne.lean) passes Lean.
For k ≥ 4 it closes all cases of the Δ ≥ 7(k−1)−1 upper bound except
orientations with exactly three missing heavy roots. The theorem
takes that branch as an explicit hypothesis. It is not a proof of
the complete one-degree improvement. Replay with
`bash replay-minus-one-reduction.sh`.

[Equality for the path-density bound at four vertices](PathFourEquality.lean)
now passes Lean, including isolation, exact completeness, and
equality after removing one K₄. The [four-row equality argument](FOUR-SLOT-EQUALITY.md)
gives a simpler paper closure of the remaining case by lifting a
weighted Hamilton order; that ordering and final assembly are now Lean-verified.

[FourEqualityRails.lean](FourEqualityRails.lean) now constructs four
disjoint ordinary paths through the residual equality graph in Lean.
[FourRailsWeight.lean](FourRailsWeight.lean) verifies the exact weight of
the four-path cyclic word, and [HeavyCoreWeightLift.lean](HeavyCoreWeightLift.lean)
lifts any certified exact-weight heavy-core word to an ambient cycle.
The later modules handle initial-pair wiring and the final extremal assembly. Replay with `bash replay-four-equality-rails.sh`.

[FourEqualityCycle.lean](FourEqualityCycle.lean) now verifies the
complete exact-weight ordering for an equality core of more than
four vertices, including the initial alternating pairs and distinct
vertices. The small four-root case and final upper theorem are verified in the final replay above. Replay with
`bash replay-four-equality-cycle.sh`.

The final three-deficit step uses [HeavyThreeStrict.lean](HeavyThreeStrict.lean):
an equality core forces an ambient cycle of length 2k, recovering
the last edge in the bound. At k=4 an empty four-root core forces an
ambient C₈ directly, which gives the required edge instead.

The [equality classification](EQUALITY-STRUCTURE.md) is a written
companion proof for k ≥ 4 at the same cutoff. Every extremal selected
edge graph is the same hairy clique. On its support, unselected
ambient edges are allowed only within individual private-leaf
groups, which must contain no path on 2k−1 vertices. The
classification itself is not yet in Lean.

[Prescribed heavy-root endpoints](MARKED-CORE-PATHS.md) give a
structural paper improvement when the deficit is even and the
heavy-core complement has a small vertex cover. The result
bypasses the parity obstruction to a weighted Hamilton cycle.
It is not a replacement for the unconditional Lean cutoff.

[The one- and two-deficit contact bound](TWO-DEFICIT-CONTACTS.md)
removes the complement-cover assumption in those branches by using
prescribed-endpoint paths. The paper cutoffs there are 4k−2 and
5(k−1)+2, respectively. No new uniform cutoff is claimed.

[Low missing degree](LOW-MISSING-DEGREE.md) gives a larger linear
cutoff improvement on a different branch, regardless of the parity
of the deficit. A maximal missing-edge matching yields either a
density saving or a prescribed-endpoint path after block contraction.
This is also a paper result with executable controls.

[An unconditional square-root improvement](UNIFORM-SQUARE-ROOT.md)
lowers the sufficient cutoff to
7(k−1)−max(1,floor(sqrt(k−1)/80)) for all k ≥ 4.
This is a paper theorem, not a new Lean verification. Its proof
joins large-deficit packing, low-degree block contraction, and
a small-cover dichotomy built from doubled triples.

[UniformSquareRootArithmetic.lean](UniformSquareRootArithmetic.lean)
verifies the quantitative savings, small-deficit geometry, and
low-eligibility density inequalities for the square-root argument.
The graph-theoretic reduction and end-to-end theorem remain paper.
Replay with `bash replay-uniform-sqrt-arithmetic.sh`.

[CoverTriplePaths.lean](CoverTriplePaths.lean) verifies greedy
allocation of disjoint two-neighbor triples, including omitted
vertices, prescribed endpoints, and exact weight. Replay with
`bash replay-cover-triples.sh`.

[An unconditional linear cutoff gain](UNIFORM-LINEAR-GAIN.md)
strengthens the paper theorem further: 7(k−1)−max(1,floor((k−1)/256)).
In the small-cover branch, rich light ports themselves supply
extra length via disjoint four-edge replacements. This avoids
the square-root restriction. The linear theorem and its genuine
cycle expansion are not yet formalized in Lean.

[The linear-gain arithmetic](UniformLinearArithmetic.lean) now
passes Lean: large-deficit packing, small-cover geometry,
the exact cycle-length residue, and the nonrich-slot budget.
The graph construction and final assembly remain paper.

[FreshPools.lean](FreshPools.lean) verifies distinct finite choices
for single and paired requests, with reserved vertices excluded.
[CliqueBlockCycle.lean](CliqueBlockCycle.lean) stitches already
certified disjoint path blocks into a genuine simple cycle of the
specified length. Replay both with `bash replay-clique-block-pools.sh`.
Their instantiation for rich light ports remains unfinished.

[ForcedHubAlternation.lean](ForcedHubAlternation.lean) now proves
that very dense missing-neighbor pools force an alternating simple
path, giving the forced-hub cardinal cap used in the paper linear
gain. Replay with `bash replay-forced-hubs.sh`.

`RichPortBlocks.lean` checks the physical rich-port paths
`[a, mate a, r, mate b, b]` for an arbitrary list of distinct ports. It
allocates all endpoint pairs from their contact pools, shows that no
vertex is reused across the paths, gives the exact flattened length, and
keeps the paths disjoint from a specified reserve. This is the rich-port
part of the cover branch, not the full improved cutoff.

[The sharper denominator-100 paper cutoff](UNIFORM-LINEAR-GAIN-100.md)
refines the sufficient gain to `max(1, floor((k-1)/100))` via exact
large-deficit packing and tighter small-cover constants. It includes
an independent integer control. The stronger cutoff itself is not
yet proved end to end in Lean.

`RichPortFootprint.lean` verifies that the rich-port paths occupy exactly
two clique vertices per selected port, with every remaining vertex in the
mate or port class. This permits the rich endpoints to be allocated before
the hubs at the denominator-100 paper threshold.

`SplitFreshPools.lean` verifies simultaneous allocation of two distinct
representatives per request from separately specified pools. Every
representative avoids a fixed reserve and all other representatives.
It also verifies that the four physical edges of a doubled hub route
give an anchored path. The mixed block pack is not yet assembled.

`CoverBlockGlue.lean` verifies that separate repetition-free projections
certify disjointness, and closes disjoint anchored blocks into a simple
cycle of the specified length using an exact number of fresh clique
vertices. The two closing anchors can be chosen after the blocks.

`HubBlockPack.lean` verifies the combined ordinary and doubled hub paths
from their endpoint and connector assignments. It verifies disjointness,
exact clique use of two vertices per hub and exact length of three
vertices per hub plus the supplied connectors. The assignments still need
to be instantiated together in the cover case.

`AlignedHubConnectors.lean` verifies that connector pairs assigned
to the forced sublist can be reinserted into the full hub assignment
without changing the endpoint triples or losing any connector distinctness.

`AllocateHubBlocks.lean` verifies the mixed hub block allocation
from only the ordinary/missing contact pools and the common-neighbor
pools. Its output is disjoint, has exact footprint and length, and
avoids every vertex of an already occupied clique reserve.

`CoverCycleAssembly.lean` verifies one physical cycle from the hub
and rich-port packs. It proves cross-disjointness, counts exactly
the unused clique vertices, skips a prescribed number of them, and
closes the exact target length. It does not yet establish the abstract
pool hypotheses from the missing-graph cover.

`CoverCycleFromPools.lean` starts directly from contact and
common-neighbor pool bounds and proves an actual simple cycle with
length equal to clique size plus hub count plus twice the forced hub
count plus three per rich port, minus the number of omitted vertices.
No path assignment is assumed. The concrete missing-graph inequalities
are not yet connected to this theorem.

`TriggerCoverCycle.lean` derives the hub pools and the exact forbidden
cycle from the missing-graph path bound and the cover-size inequality.
It chooses the forced hubs implicitly by contact count, selects the
number of rich ports and omitted roots to get the prescribed length,
and requires only the local rich-port and free-connector supplies.

`CoverGraphSupply.lean` verifies that the heavy vertices have the
common-free pools needed by the cycle argument, and that deleting
the cover loses at most its size from each mate-contact pool. Consequently
too many rich ports contradict cycle-freeness for the stated small-cover
inequalities. The matching reduction and final budget remain separate.

`GainHundredArithmetic.lean` verifies the sharper small-deficit
inequalities, including the small exceptional window at gain two,
the strict high-degree deletion budget, and the nonrich contribution.
These are arithmetic lemmas, not the final graph bound.

`GainHundredPacking.lean` verifies the large-deficit packing
inequalities and the denominator-100 saving, including when
the heavy core has zero or one vertex. This is the arithmetic of
the large-deficit branch, not a new end-to-end graph theorem.

`GainHundredLightBudget.lean` proves the stronger large-deficit light-edge
budget directly in a maximum selected matching. It certifies the gain
after counting internal forbidden edges and padding slots even when the
matching is smaller than its cap. The final heavy-root incidence step
and the small-deficit alternative remain separate.

`SharpGainHundredLargeDeficit.lean` proves the full sharp upper bound
at the denominator-100 degree threshold in the large-deficit branch.
It combines the padded matching budget with the heavy-core density
and the actual degree incidence bound. The small-deficit branches
and unrestricted assembly remain separate.

For the sharper paper cutoff, `GainHundredRichIndex.lean` identifies
heavy-root indices with their distinct mates and picks a distinct port
for each rich light pair. `GainHundredNonrichPair.lean` proves the
selected-edge cost bound `floor(q/2) + max(cap, floor(q/2))` when
neither endpoint has more than `floor(q/2)` heavy-mate contacts. Both
replays pass on the pinned kernel. The small-cover branch still
needs to compose these lemmas with its ambient cycle construction and
the total padded incidence count. The full stronger cutoff is not yet
end-to-end Lean.

`GainHundredSmallBudget.lean` now proves the full selected-edge budget
from the cap on rich light pairs and the contact cap for nonrich
endpoints, including padding unmatched slots. The ambient cover
argument still has to supply those hypotheses in the top-level Lean
theorem.

`GainHundredCoverPorts.lean` translates the small-cover cycle
construction into the cap on rich light matching pairs. It derives
the required disjoint vertex classes and counts actual ambient
heavy-mate contacts. This supplies the rich-pair premise of the
selected-edge budget. The cover alternative and final sharper
cutoff are not yet assembled in Lean.

`SharpGainHundredSmallCover.lean` proves the final selected-edge upper
bound at the sharper cutoff for an oriented maximum matching with
a supplied small missing-edge cover. It composes the ambient-cycle
obstruction, padded incidence budget and core density. The dichotomy
that constructs the cover or yields a large missing matching, the
large-matching case, and the single-deficit case are still needed
for the unrestricted stronger Lean theorem.

`GainHundredCoverSplit.lean` now constructs the cover-or-matching
dichotomy and bounds the number of high missing-degree vertices via
the local handshake identity and the induced Erdős–Gallai path bound.
The dense-contraction construction and single-deficit case still
remain for the stronger uniform Lean theorem.

`HamiltonClosureStep.lean` verifies the internal-edge cut used in
the dense-contraction branch. If a simple cyclic order uses a newly
added edge internally, it can be cut there to give a spanning path
in the old relation. The degree-sum splice, closure iteration and
contraction remain to be connected in Lean.

`HamiltonClosure.lean` proves the one-edge degree-sum closure
step, covering both an added internal edge and an added closing
edge. Iterating closure on the real vertices only, extracting a
prescribed-endpoint path, and lifting the dense contraction remain.

`HamiltonClosureIterate.lean` verifies removing any finite collection
of allowed edge additions, provided each missing allowed edge has
the required endpoint degree sum in the starting relation. Edges
outside the target relation are not touched. The two-neighbor dummy
application and dense-contraction lift remain.

`HamiltonDummy.lean` proves there is a spanning cyclic order after
adding a dummy adjacent only to the two prescribed real endpoints,
given the required real degree sums. Extracting the real path and
lifting the dense contraction are separate remaining steps.

`HamiltonConnected.lean` proves the full prescribed-endpoint
spanning-path theorem under the real nonedge degree-sum condition.
It rotates the augmented cycle, removes the dummy, and recovers
the exact prescribed endpoints. The dense-contraction and
free-neighbor lifts to the original graph remain.

`DenseBlockPath.lean` proves that disjoint singleton-or-double
blocks admit a spanning order with prescribed terminal blocks
when each vertex is missing at most D neighbors and there are at
least 4D+3 blocks. Its block adjacencies require all cross edges.
The actual matching partition and free-connector lift remain.

`DenseBlockPartition.lean` constructs the singleton-or-double
partition from a matching, with exact block count and singleton
blocks at unmatched vertices. In the contraction argument these
are matching edges of the complement. The prescribed-endpoint
selection and free-connector lift remain.

`DenseBlockPrescribed.lean` produces the full contracted block
order from a missing-edge matching. It trims exactly the required
number of disjoint missing edges while avoiding the two prescribed
endpoints, which remain as singleton blocks. Lifting the double
blocks through distinct free neighbors is still separate.

**Ambient lift of a dense contraction (Lean).** `DenseBlockLift.lean`
allocates distinct common-neighbor connectors by induction on the ordered
blocks, avoiding a supplied reserve. `DenseBlockAmbientPath.lean` counts
the doubled blocks and combines the lift with the checked prescribed block
order: if the missing matching has at least `m+2` edges, the root set
has at least `4D+3+m` vertices, and each missing pair has at least `m`
common neighbors in a disjoint external pool, there is a simple
`S.card+m`-vertex path with the two prescribed root endpoints. The
four-edge return through a light port, the matching-branch budget, and
the stronger cutoff assembly are not yet supplied by this Lean supplement.
Replay with `replay-dense-block-lift.sh`.

**Four-edge ambient return and light-port cap (Lean).**
`DenseBlockReturn.lean` closes a simple ambient path through the two
matching partners and the light vertex, checking all three are outside
the path and pairwise distinct. Given a `2*k-3`-vertex ambient path
between any pair of low roots, it proves that a light endpoint can meet
at most `X.card + 1` heavy partners in the host: at most one with a low
root, and at most one for each excluded high root. The application of the
dense-path hypotheses to the heavy decomposition and the final sharper
bound remain in progress. Replay with `replay-dense-block-return.sh`.

**Complete small-deficit window at the one-percent cutoff (Lean).**
`SharpGainHundredSmallMatching.lean` uses the lifted paths and the
four-edge return to make every light slot nonrich in the dense matching
alternative. `SharpGainHundredSmall.lean` derives the missing-path
bound, thresholds the complement degrees, constructs the cover or
matching, and combines both alternatives. This proves the upper bound
under the usual heavy decomposition throughout
`2 ≤ ℓ ≤ 2*floor((k−1)/100)+1` for `k ≥ 201`, without supplying a
cover, a missing matching, or an ambient path as an extra hypothesis.
This auxiliary theorem is used by the unconditional sharper cutoff above. Replay with
`replay-sharp-gain-hundred-small.sh`.


**Single deficit and full assembly (Lean).**
`SharpGainHundredSingle.lean` proves the deficit-one branch at
Δ ≥ 5(k−1)+1, sufficient for the full result. It uses the degree-one
complement cap and omits any third root to construct the needed ordinary
prescribed-endpoint path. It does not rely on the sharper paper bound
of one total missing edge. `SharpExtremalHundred.lean` combines this
with the all-heavy, small-deficit, large-deficit and small-k cases and
checks the matching cap internally. The explicit hairy complete
graph is checked at the same cutoff. The equality classification and
degrees below the stated cutoff are not established by this theorem.

**A density-sensitive route toward a substantially lower cutoff
(Lean).** For `n=2k−1`, `q` heavy roots and `ℓ=n−q≥4`, let `b`
count actual missing ambient edges among the roots. Keeping the
full binomial saving in the light-pair budget instead of rounding
it to a prescribed linear saving gives the sharp upper bound if
`ℓΔ ≥ 6(k−1)ℓ + b + ε`, with `ε=1` for `q≥2` and `ε=6`
otherwise. This is a certificate for the usual matching decomposition;
it does not itself bound `b` using cycle exclusion. In particular,
with a complete core it applies at `6(k−1)+1` for these deficits
(the fewer-than-two-root case has `ℓ≥6`). The unconditional
cutoff above is unchanged. Replay with
`replay-density-sensitive-upper.sh`.

**Two end windows for the half-K gain (Lean).** Put K=k−1.
`SharpGainHalfSmall.lean` spends the stronger gain floor(K/2)
when k≥201 and 2≤ℓ≤2 floor(K/100)+1. The same cover/matching
dichotomy suffices because the actual nonrich budget supports the
larger saving. `SharpGainHalfFewRoots.lean` obtains the bound with
degree cutoff 7K−floor(K/2)+1 if k≥5 and q≤k; the actual core
nonedges are at most binom(q,2). Combined with earlier k≥201
all-heavy and single-deficit arguments, this leaves only the middle
window 2 floor(K/100)+2≤ℓ≤K−1 for that degree target. This is
not yet an unconditional half-K cutoff. Replay with
`replay-half-cutoff-end-windows.sh`.

**Cycle completion for mixed path blocks (Lean).**
`DenseMixedCycle.lean` accepts disjoint physical path blocks of
arbitrary size. Only the one or two designated endpoints of each
block enter the density test. If each anchor misses at most D
other anchors and there are at least 4D+3 blocks, their paths
can be combined using ordinary graph edges to form a simple cycle
of exactly the sum of their vertex counts. This permits long
missing-edge paths and four-edge light-port paths in one
construction without bounding the internal vertices' missing
degrees. Extracting a suitable mixed pack from the intermediate
deficit cases is not yet proved. Replay with `replay-dense-mixed-cycle.sh`.

**Rich-port-only dense cycle (Lean).** `DenseWordCycle.lean`
uses endpoints of physical path lists as anchors and obtains
disjointness directly from the flattened word's non-repetition.
`DensePortCycle.lean` selects two distinct root contacts per port,
forms the four-edge paths, and pads unused roots with singletons,
omitting exactly j. It forces an ambient cycle of length q−j+3m from
m ports if each has at least 2m root contacts, q≥2m+j, and
q≥4D+3+m+j under missing-degree cap D. The two roots reserved per
port need not be adjacent. The instantiation in the heavy matching
and the corresponding intermediate-deficit bound remain. Replay with
`replay-dense-word-cycle.sh`.

**Half-K cutoff with capped missing core degree (Lean).**
`DenseRichPair.lean` now connects the anchored cycle construction to the
oriented maximum matching. It proves in Lean that at most floor(l/3) light
pairs have an endpoint adjacent to more than half the heavy mates if there
is no 2k-cycle and the root, pool, and block budgets hold. Replay it with
`replay-dense-rich-pair.sh`. The full upper-bound composition is now in
`SharpGainHalfDense.lean` (`strong_clique_upper_half_capped`), with
`replay-half-cutoff-dense.sh`. It uses a prioritized maximum matching with
the given missing-degree cap, but imposes no matching-cardinality premise.

Put K=k−1, n=2K+1, q=number of heavy roots, l=n−q, and let D be their
maximum missing degree in the ambient graph. For K≥200, the half-K
target Δ≥7K−floor(K/2)+1 holds whenever D≤floor(K/3)−2, with the existing
all-heavy, one-deficit, and few-root results covering their own cases.
For 2≤l≤floor(K/2), take m=floor(l/3)+1 and j=3m−(l+1) in [0,2].
Here q≥3K/2+1, so q≥2m+j, floor(q/2)+1≥2m, and
4D+3+m+j≤3K/2−2<q. The Lean rich-pair bound applies. Because
q≥3 floor(K/2), its conclusion supplies the l floor(K/2) saving in
`light_pair_gain_hundred_small`. Combine the saving with the same
heavy-core incidence and density calculation as in
`sharp_gain_half_small_cover`; that calculation after the rich-pair
bound does not use the small-cover hypothesis.
For l>floor(K/2) and q>k, l≥4 and q≤3l−1.
Write b for the number of missing heavy-root edges. Double-counting
gives 2b≤qD≤3lD≤l(K−6), so b+1≤l(ceil(K/2)+1). This is exactly
the sufficient slack in `density_sensitive_upper` at the half-K
target. The uncapped intermediate case, including concentrated
missing edges, is not resolved by this argument.

**Singleton reservoir for a lower connector cost (Lean components).**
`SingletonReservoir.lean` allocates one distinct reservoir vertex per
ordered pair of exposed anchors when the reservoir has size at least
twice the anchor missing-degree cap plus the number of requests. It
also closes an already joined simple path through every vertex of a
disjoint reservoir of size at least twice the cap plus one, making
a simple cycle with the exact summed vertex count. Both statements
are Lean-verified (`replay-singleton-reservoir.sh`).
For d nonempty double-anchor paths with distinct endpoints,
`SingletonChain.lean` now proves the combination end-to-end: use
d−1 connectors and then close the remaining singleton reservoir.
With at least 2D+d singletons it yields a simple cycle containing
all prescribed path vertices and singleton vertices, with their
total as its exact length. Replay with `replay-singleton-chain.sh`.
Application to a lower extremal cutoff is not yet checked.

**Cheaper rich-pair forcing and two-fifths cap (Lean).**
`SingletonRichPair.lean` proves the same rich-light-pair bound with
geometry q≥2D+3m+j, m=floor(l/3)+1, j=3m−(l+1); replay
`replay-singleton-rich-pair.sh`. The full result is now in `SharpHalfTwoFifths.lean`, and the arithmetic
is in `HalfTwoFifthsArithmetic.lean`. Replay both with
`replay-half-two-fifths.sh`; the integer window checks are supplemental.

The half-K cutoff Δ≥7K−floor(K/2)+1 extends to 5D+15≤2K for
K≥200. As before the 0/1-deficit and q≤k cases use prior Lean
results. Write b for missing edges on q=2K+1−l heavy roots.
For 5l≤3K, port geometry now holds: 2D+3m+j≤2D+l+5≤7K/5−1,
q≥7K/5+1, and 2m≤floor(q/2)+1. Take the saving parameter
100 floor(q/3) in the rich-light-pair edge budget. The resulting
saving is l floor(q/3). Keep l.choose 2 in the arithmetic identity
from the density-sensitive proof: the sufficient inequality is
b+l.choose 2 ≤ l(Δ−6K+floor(q/3)).
If 2l≤K, the heavy-root path bound gives 2b≤ql, so the left
side is ≤lK, while floor(q/3)≥floor(K/2). If 2l>K then q≤3l,
hence 2b≤qD≤3lD; now 3D+l−1≤9K/5−10, while
2(Δ−6K+floor(q/3))≥29K/15 by the same bounds on q and Δ.
For 5l>3K, 2q≤5l (using K≥200) and 4b≤2qD≤5lD≤2Kl.
The density-only bound applies since b+1≤l(ceil(K/2)+1).
This improves the Lean-certified capped range; concentrated missing
degrees beyond it are still not covered. No unrestricted cutoff
improvement is claimed.

**Uncapped large-deficit window via exact path Turán (written).**
The half-K bound also holds with no restriction on D when 5l≥4K.
Cases q≤k are already covered. Otherwise q=2K+1−l with l<K, and
the heavy-root complement has no path on l+2 vertices. Apply
[Faudree and Schelp](https://doi.org/10.1016/0095-8956(75)90080-5)
(the [formula and new proof by Chang](https://doi.org/10.11650/TJM/8101)).
Set t=K−l. Then q=(l+1)+2t with 0≤2t<l+1 and
b≤choose(l+1,2)+choose(2t,2). Since l≥4t,
2b+2≤l(l+1)+2t(2t−1)+2≤l(K+2).
This pays b+1 in the density-sensitive bound at
Δ≥7K−floor(K/2)+1. The exact path Turán input and this graph-level
composition are not verified in Lean here.

**Packing lifted missing pairs (Lean).** `MissingPairWords.lean`
turns a matching of m missing root edges into m disjoint
three-vertex physical paths, using a distinct common free neighbor
for each and exactly 2m distinct roots. This construction does not
ask for any edge between different path blocks. It can therefore
be combined with the singleton-reservoir cycle and a separately
prescribed return path, rather than requiring all four edges
between pairs of blocks. The extremal assembly is still pending.

**Stronger uncapped cutoff (Lean).**
`MissingMatchingReturn.lean` verifies in Lean that m lifted missing
pairs and a prescribed outside return path of length p vertices form
a simple cycle of length |S|+m+p−2. The reservoir needs
|S|≥2D+3(m+1). The submatching avoids both prescribed endpoints by
discarding at most two matching edges. Replay with
`replay-missing-matching-return.sh`.

Put K=k−1≥200. The Lean proof improves the unconditional cutoff
to Δ≥7K−floor(K/56)+1. In fact the half-K upper bound now holds without
a degree cap on the missing-root graph when 2≤l≤floor(K/28).
Let D=floor(7q/20) and X be the roots exceeding D in missing degree.
Write r=|X|. The verified Erdős–Gallai and degree-sum bounds give
(D+1)r≤ql and hence 7r<20l. The existing cover-or-matching split
shows that either there is a missing-edge cover of size c≤2l+3r−2,
or the low-root set S=I minus X has a missing matching of size l+r.

In the cover case use the existing rich-pair argument. Its three
geometry conditions follow from q≥55l+1, c<74l/7−2, and
m'=floor(l/3)+1≤l/3+1:
5c+4m'+floor(l/2)≤q, 3c+2m'+4≤q, and
2m'+c≤floor(q/2)+1. Thus at most floor(l/3) pairs are rich.
In the matching case, two low mate contacts of a light endpoint
make a five-vertex return word. Take m=l+r−2 lifted pairs,
avoiding its two roots. Each missing pair has at least k free
common neighbors, enough because m≤k. The cycle lemma applies
since 2D+3(l+r−1)+r≤q, from 2D≤7q/10, 7r<20l, q≥55l+1.
Its cycle length is |S|+m+3=2k. Therefore each light endpoint
has at most r+1≤floor(q/2) mate contacts, so none is rich.
Both cases feed the earlier half-K incidence argument since
q≥3 floor(K/2). The geometry is also checked in
`check-small-window-28.py`; that is not a proof.

For the unconditional cutoff let g=floor(K/56). Zero/one deficits
and q≤k are already covered by stronger results. For other deficits
l>floor(K/28), l≥2g+1 and q≤2(K−g), so 2b≤ql gives
b+1≤l(K−g+1) for the number b of missing edges on the heavy roots.
The exact density budget closes at Δ≥7K−g+1. The entire composition and attainment
are verified in `SharpExtremalFiftySix.lean`, with the intermediate
window in `SharpHalfWindow28.lean`. The unrestricted half-K cutoff
remains open.

The matching alternative's light-mate bound is now Lean-verified
in `SingletonMatchingContact.lean`: two low mates create the
five-vertex return. `SmallWindow28Geometry.lean` also proves the
explicit cover and matching resource inequalities and converts
the degree-sum inequality to 7r<20l. Replay both with
`replay-singleton-matching-contact.sh`. Run `replay-sharp-extremal-fifty-six.sh` for the whole theorem and
matching-free exact maximum.
