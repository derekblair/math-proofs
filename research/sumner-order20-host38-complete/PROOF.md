# Sumner at order 20: the separate 9–17-leaf tranche

**Claim.** Every orientation of every 20-vertex tree with 9 through 17 underlying leaves occurs in every tournament on 38 vertices. This is a finite, computer-assisted proof, not a Lean formalization. The other leaf strata are separately certified in [draft #270 at its baseline head](https://github.com/derekblair/math-proofs/tree/79cbaa06113693a96c29936892b6585c10b55bce); do not infer them from this tranche alone.

## Exhaustion

Enumerate tree shapes by their unique centroid or centroid edge, gluing sorted rooted branches of order at most nine or an unordered pair of order-ten rooted halves. Independently check accepted shapes via graph-center AHU and reconcile each leaf total with the independent inventory. On each shape traverse every heart-arc orientation; among original leaves with a common parent, charge only the count oriented toward it. Swapping two such leaves is an automorphism of the underlying tree. Global arc reversal commutes with embedding into the reversed host, so it suffices to take one sign of the first heart edge. The heart is connected and has at least three vertices in every stratum here. Automorphisms beyond the interchangeable original leaves may leave more than one grouped orientation in the initial stream. The constructive input roster has 595,174 shapes and 47,151,893,896 grouped sign representatives; independently computed there are 37,934,278,887 signed isotypes up to reversal. The shape and exact rank → leaf partition is explicit in the input receipts; intervals are disjoint and half-open.

The signed-isotype audit counts rooted branch types as multisets, tracks root-child-count leaf offsets, combines vertex-rooted and edge-rooted series by tree dissymmetry, and uses Burnside under global arc reversal. At even order, a reversal witness of a signed tree cannot fix a vertex: iterating its permutation of a fixed vertex’s children exchanges the two incident signs and forces an even total branch mass. Thus it exchanges the endpoints of the central edge, and the halves are mirror planted types. This is an accounting cross-check, not an assumption that grouped labels are already isotypes. See the supplied census code and both output tables.

## Sound finite tests

The primary stream batches heart orientations that have identical subtree path count and leaf-parent directions for the few-leaf bound, without changing the individual candidate when a case needs a concrete mask (see the inherited batch proof, `GAMMA-BATCH-FOUNDATION.md`). The source includes the direct unbatched variant for an alternate replay. Each raw case is either excluded by an embedding theorem or enters the exact signed score-pivot test. A surviving score support is a necessary condition on *every vertex* of an avoiding tournament: a degree at which a signed queue fits supplies the needed embedding at any pivot of that degree. The score-support test uses exact total indegree; both Hall filters use it only as an allowed set, not as an actually realized degree distribution.

The Hall filters embed the connected core via greedy degree deadlines and use exterior Hall for original leaf demands. The multi-anchor strengthening at the end is specified separately in `MULTICORE-PROOF.md`. For proper small hearts, use the already certified smaller-order caps, in `PROPER-CAPS.md`, including the [order-19 / host-36 result](https://github.com/derekblair/math-proofs/pull/268), never the order-20 claim.

All remaining candidates enter the actual 38-seat median window verifier. Each width h enumerates every compatible local tournament model; the window, left and right seating capacities are exactly those for 38 vertices. A successful model collection certifies a copy whatever actual window model occurs. Failure to certify is not a counterexample and is carried literally. The verifier scopes all 587 shard manifests to host 38, binds them to the accepted signed roster/ranges by hashes, and checks the model count per width (2,4,17,108 for widths 3–6 respectively). The three originally capped jobs are repaired with two disjoint contiguous shape-index children each; the exact parent multiset equality and no-crossing range condition are checked, then closed and open children are combined. Signed isomorphism and reversal preserve the underlying tree, so disjoint shape ranges also preclude overlapping signed keys of different children. No additional width or host size is inferred.

After recombining, independently verify the exact literal origin and signed identity of every remaining case. The terminal reducer is analytical: embed a connected subheart in a high-degree vertex set forced by the exact score-support degree sum, extend heart ancestors by deadlines, and use exterior Hall. A separate verifier uses augmenting paths for the Hall coefficients and rederives the score support. It can replay these terminal certificates directly from the supplied compact shape roster:

```sh
python3 verify-high-multicore20.py receipts/TERMINAL-SHAPES.tsv \
  receipts/OPEN38-L9-17.ndjson receipts/MULTICORE.log
```

See `README.md` for the complete generator/replay and exact receipts.
