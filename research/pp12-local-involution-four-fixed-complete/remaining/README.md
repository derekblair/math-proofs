# Completing the four-fixed local involution exclusion

This packet is the remaining four complete invariant-pack checks for
involutions of vertex cycle type 2^4 1^4 in the derived K12
one-factorization of an order-12 elation semibiplane. The earlier
separate source packets rule out the other two packs; see
PREDECESSORS.md for exact hashes and matching roster. It is a condition
on the local graph factorization, not an assertion that graph
automorphisms lift to the quotient or act on chosen partitions.
It does not rule out the fixed-point-free local involution type
2^6, arbitrary involutory planes, or order-12 plane existence.

## Complete census, including normalizer-free coverage

The four fixed vertices require one invariant matching for each of
the three matchings of their K4, since every edge between fixed
vertices has an invariant color and each invariant matching pairs
the fixed vertices internally. The four transposition edges must
also be in these three invariant matchings (each such edge is fixed).
Thus the invariant matching pack covers all ten fixed edges and
four free edge orbits. Moved-vertex transposition-edge counts are
(0,0,4) or (0,2,2), since non-internally matched moved pairs are
crossed in twos. The normalizer independently permutes fixed
vertices and moved pairs and flips each moved pair. Dividing by
the marked common flip gives 4!·4!·2³=4,608 maps. Every marked
invariant factorization consists of such a pack and four nonfixed
matching orbits, disjoint and exactly covering the remaining
24 free edge orbits.

The independently regenerated census checks 972 valid invariant
row packs partitioned into six normalizer orbits. It exhausts
conditional cover orbits by the stabilizer of each chosen pack.
For a fixed vertex each eligible nonfixed orbit covers both
edges from it to a single moved-vertex pair; so a cover has
one starter in each of four partner roles. Matching two pairs
of disjoint support masks by complement enumerates all covers;
multiplicities retained. The second implementation uses distinct
physical edge coordinates and a different fixed vertex and roles.
It independently counts the union of nonidentity-fixed covers
by expanding exact covers of disjoint cycles of matching-orbit IDs.
These cardinalities independently certify the validity, disjointness,
and exhaustiveness of the submitted free representative orbits.
Here a representative is free in the marked normalizer quotient,
not necessarily assumed to have no other automorphisms.

There are 165,888,000 labeled covers, 38,751 marked classes,
156,865,536 free labels and 34,042 free classes. The 38,751
count agrees with [Seah–Stinson, Table 3, case 73](https://doi.org/10.1090/S0025-5718-1988-0929557-1),
but the returned census does not use that count for completeness.
Earlier results gave |Aut|≤2 for every derived K12 factorization.
If a marked candidate has a nontrivial stabilizer in the marked
normalizer quotient, it has a vertex automorphism outside its
marked involution subgroup, violating that bound. Therefore
all 4,709 nonfree classes are forbidden before rooted tests.

## Exact unsigned necessity and adaptive certificates

Use the twelve-by-twelve arrangement of size-six permutation
blocks of an unsigned elation semibiplane, as in
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
At a root row, its twelve neighboring columns are K12 vertices,
one per column class. A row outside the root's class is indexed
by its two neighbors among these columns. Their row classes are
perfect matchings of K12 and define the edge colors.
Each remaining column of class j meets each root column k≠j
in two edge rows, one edge row per matching color, and meets
exactly one row in the root class (its anchor). Thus the five
nonroot columns at j define a partition of K12−j into spanning
rainbow 2-factors. Between columns from distinct classes, the
two common rows consist of their edge overlap and their anchor
iff that anchor is the same. Hence the 5×5 pair overlap matrix
of their partitions has one entry 1 and four entries 2 in each
row and column. The focused test relaxes common naming of anchors,
so verified incompatibility here suffices.

Generate the rainbow factors by taking one edge of each color
with degrees at most two. At completion degree two everywhere
is forced by eleven edges on eleven vertices. Branch on a factor
through an uncovered edge to exhaust partitions. Each of the
two independent solvers applies these exact rejection rules:

1. If a visited deleted domain is empty, reject.
2. If a visited moving pair's representative domain has at most
   500 elements, compare it against its partner's domain. If a
   compatible pair is found, continue; otherwise every Cartesian
   pair was checked, so reject. A domain above the threshold
   is not a rejection.
3. If no early witness is obtained, all four representative
   moving domains have been generated. Sort by their exact
   sizes (then index), choose both vertices of the smallest
   moving pair and a third and fourth from the second smallest,
   and exhaust every compatible path and closure. Reject only
   on empty relaxation.

The primary solver visits moving representatives 4,6,8,10
and translates partner domains as whole sets. The alternate
visits 10,8,6,4 and regenerates partners directly with separate
edge coordinates and search ordering. They never identify
the chosen partitions under translation. The audit checks
all cases one-to-one by exact index, all common domain sizes,
and all common fallback overlap counts. The two independent
early witnesses may differ; neither is a sampled negative.
Any nonempty relaxed quartet is logged as a residual instead
of being counted as an exclusion. Lean verifies the generic
empty-domain, zero-pair, and no-triangle implications.

## Complete checked intervals

| Pack | Free roster half-open interval | Cases | Full fallbacks, each solver | Fallback paths | Triangles and quartets |
|---:|---|---:|---:|---:|---:|
| 1 | [978,5850) | 4872 | 46 | 0 | 0 |
| 2 | [5850,11118) | 5268 | 61 | 0 | 0 |
| 3 | [11118,13234) | 2116 | 13 | 37 | 0 |
| 4 | [13234,23458) | 10224 | 2 | 0 | 0 |
| Total | [978,23458) | 22480 | 122 | 37 | 0 |

Thus both independent exact scans reject every candidate.
The 122 fallbacks give 1,061 first links in total, and none
of the 37 paths closes even a triangle. Among all packs in this
packet, the primary uses 105 empty-domain and 22,253 exact
zero-pair witnesses; the alternate uses 97 and 22,261,
respectively. The two independently visited 27,063 and 26,960
representative domains, compared to a nominal four-domain
instance budget of 89,920 per solver. Every index is present
once and audited; no timeout or degree-cap failure occurs.

With the separately frozen and exhaustively audited pack 0 and
pack 5 results pinned in PREDECESSORS.md, the checked free counts
are 978 + 22,480 + 10,584 = 34,042, exhausting the full free
roster. The exact nonfree pruning makes this a complete
exclusion of every local vertex involution of type 2^4 1^4
in this model, not just a sample result. Combining it with
the previous local order and two-fixed-vertex exclusions,
the only possible nontrivial local group is generated by
a fixed-point-free involution. No case of that remaining
type is scanned here. A separate note
QUOTIENT-CONSEQUENCE.md gives fixed-row/column consequences
for type-preserving quotient automorphisms.

Run `./replay.sh` with Python 3, C++17 and Lean 4 on an isolated
workspace TMPDIR. It rechecks the census then all four independent
pair searches, with at most two concurrent workers. It is slower
than the audit-only metadata check and does not rerun predecessor
pack 0 or pack 5. Lean proves the generic necessary-projection
logic, not the incidence model or finite circuits.
