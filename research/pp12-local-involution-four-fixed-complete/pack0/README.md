# Four fixed vertices: adaptive exact rejections and complete pack-0 exclusion

This packet excludes a second complete invariant-pack subclass of local
vertex involutions of type 2^4 1^4 in a derived K12 one-factorization of
an order-12 elation semibiplane. The subclass has transposition-edge
counts (0,0,4) across its three invariant matchings, and their union on
the eight moved vertices has two components of size four. Those
components are K4 (each has degree three). This is pack 0, uniquely
identified from the exhaustive six-pack classification by that signature.
Only this pack is covered by the full search in this packet. A separate
packet rules out pack 5; the other four packs and arbitrary involutory
planes are not excluded here.

## Complete matched roster

The earlier exact four-fixed-vertex census is bundled unchanged as input
provenance, with an independently generated physical-edge replay.
The marked involution gives exactly three invariant colours, one for
each perfect matching on the four fixed vertices. They cover all ten
fixed edges, including the four transposition edges, and four free edge
orbits. The remaining 24 free edge orbits must be covered by four
two-member matching orbits. There are 972 possible invariant packs;
their six orbits under the marked normalizer have sizes
36,144,144,72,288,288. The included geometry check and independent census
uniquely identify pack 0 by the property above.

On that representative pack, an exact cover counts 172,032 labeled
factorizations of its remaining edges. The pack stabilizer in the
full marked normalizer N(G)/G has order 128; exact canonicalization
gives 1,975 marked classes, 978 free. Independent enumeration on the
66 physical edges verifies its 46,848 distinct nonfree labeled covers,
so 125,184 free labels remain. It also validates that the 978 explicit
free representatives have pairwise-disjoint 128-element orbits, hence
exhaust free coverage. The prior unsigned local automorphism bound
|Aut|≤2 excludes all nonfree cases: a relabeling in N(G) outside the
marked order-two group would contradict it. This is not an assumption
about any action on chosen partitions.

## Exact certificate design

In the unsigned elation semibiplane model of
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf),
the twelve columns of a root row serve as graph vertices. Other rows
correspond to the pairs of root columns, one row class per matching
colour. For every deleted vertex j, the five nonroot columns of that
class must give a partition of K12−j into five rainbow spanning 2-factors.
Degrees follow from intersections with the other root columns;
one edge of each colour and coverage follow from permutation blocks.
Each nonroot column also has a unique anchor in the root row class.
Two nonroot columns of different classes have two common rows, exactly
one a common anchor iff their anchors match. Consequently the overlap
table between any two different deleted-class partitions must have
each row and column a permutation of (1,2,2,2,2). Ignoring agreement
of anchor permutations over triples only relaxes this condition.

Generate every factor by choosing one edge per colour with degrees
at most two (eleven edges on eleven vertices force all degrees to be
two). List all partitions by choosing the covering factor of an
uncovered edge at every branch. The two programs use different edge
indexes and alternate branch orders. They record distinct, exact
per-case certificates:

* Visit one representative of a moved-vertex pair and compute its
  full deleted domain. If it is empty, reject immediately.
* If the domain has at most 500 partitions, ask whether the exact
  pair join to its marked involution partner is empty. Search every
  Cartesian pair if needed. Reject only when every pair fails.
  If a single compatible link is found, it is merely a reason to
  continue. A count above 500 also only continues. No exclusion
  is inferred from exceeding the threshold.
* If no early certificate arises, generate all four representative
  domains. Take both first roots in the minimum domain moved pair,
  then take the representative of the second minimum domain for
  the third vertex, and its partner for the fourth if needed. Search
  all compatible choices; reject only when the final relaxation has
  no candidates. No later domain is omitted from a fallback search.

The primary order is 4,6,8,10 and its partner domains translate the
whole corresponding original domain. The alternate order defaults
to 10,8,6,4 and can be supplied as any permutation. It independently
regenerates all needed partner domains rather than translating them.
Translation permits independent choices, never identifies selected
partitions. Since either solver can produce a different early witness,
the audit verifies every close-or-reject decision separately and
all common domain counts. If both reach fallback, it compares the
unique selected vertices and every overlap count. Any residual
quartet is output and fails the all-excluded audit.

## Complete result, not an extrapolation

All 978 free pack-0 cases are independently ruled out. Both solver
traces have 958 complete zero-link pair rejections and 20 fallbacks.
The fallbacks have 139 first links and nine two-step paths; none
closes even a triangle. Primary visited 1,409 representative domains,
alternate 1,323, instead of 3,912 per solver in an unconditional
four-domain approach. Each candidate index is logged.

On the exact same archived 288 stratified pilot inputs (48 per pack),
the historical always-generate-four solvers needed 8.739s and 3.492s
aggregate elapsed time on this host. The adaptive solvers took 2.811s
and 1.622s, observing respectively 348 and 344 representative domains
rather than the baseline 1,149 each (the old solvers also stop at a
certified empty domain). This is a point measurement (~2.76× aggregate),
useful for planning, not a complexity guarantee or any new claim on
the four other packs. The full proofs in this packet concern pack 0
only. Primary and alternate pack-0 scan wall times were 13.953s and
7.486s.

Run `./replay.sh` with Python 3, C++17, Lean 4 and isolated workspace
TMPDIR. The census, exact case witnesses, and probe/fallback traces are
manifested. Lean verifies the generic necessity projections behind
empty-domain, zero-pair, and no-triangle rejection; it does not
formalize the incidence geometry or the finite search circuits.
