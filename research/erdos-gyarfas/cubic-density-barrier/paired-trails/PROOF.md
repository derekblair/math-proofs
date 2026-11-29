# Exact cycle lengths in a paired high–cubic core

Let M be a finite simple graph. At some vertices h, designate pairs of
incident edges, with each edge occurring in at most one pair globally.
Construct K by subdividing every M edge once and joining the two
midpoints of each designated pair. In a deletion-minimal C4-free
min-degree-three graph with independent high vertices, the induced
graph on H and L2 is exactly such a K: each L2 vertex has its two
high neighbors and at most one L2 neighbor, and adjacent L2 vertices
share a unique high neighbor of degree four by Bisch's restriction.
This theorem only concerns cycles entirely in H union L2. In
particular it does not characterize cycles using L0 or L1.

## Exact spectrum

Besides the triangles of individual designated pairs, the simple cycle
lengths are exactly the union of the following intervals.

Take a nonempty closed edge-simple trail in M. A visit to h uses the
pair of successive trail edges meeting there, including the cyclic
seam. Call that visit paired when its two edges are a designated
pair. Admit the trail if at each h at most one visit is unpaired.
Define:
- t = number of trail edges,
- P = number of paired visits,
- f = number of visited vertices all of whose visits are paired,
- q = number of individual edges at mandatory unpaired visits whose
  designated mate at that visit's vertex is absent from the ENTIRE
  trail.

The interval is [2t-P, 2t-P+f+q], endpoints included.

### Realization

Give each trail edge its subdivision midpoint. At each paired visit,
put the pair edge directly between the midpoints (1 edge). At each
unpaired visit, go through its high vertex (2 edges). This produces
a simple cycle: midpoints of distinct trail edges are distinct; each
high has at most one mandatory unpaired visit; the shores of midpoint
and high types are disjoint. Nonempty closed trails in a simple M
use at least three edges, and the resulting cycle uses distinct
midpoints and is not a pair triangle. The length is 2t-P.

At each all-paired high, optionally restore that high on any one of
its visits, replacing one direct pair edge by the original 2-edge
path, to gain one edge. Different such sites have distinct high
vertices, none already used on an unpaired visit.

For each of the q eligible edges at a mandatory unpaired visit,
replace high-to-midpoint (or its reverse) by high-to-mate-to-midpoint.
This gains one edge and uses the midpoint of the globally omitted
mate edge. Distinct eligible edges have distinct omitted mates, since
pairing is a matching of the M edges. These omitted midpoints cannot
be any of the trail's own midpoints. A mandatory high can be used
only once, but both sides of that visit may receive detours if they
have separate omitted mates. Restorations and detours use disjoint
added vertices, so all f+q binary choices are independent.

### Exhaustion

Consider any simple cycle in K other than a pair triangle. A used
midpoint-pair edge has one other edge of the cycle at each endpoint.
If both these edges use the common high of the pair, the entire
cycle is the excluded triangle. If neither uses that high, the pair
edge is a bypass: insert the common high as a formal vertex between
the two midpoints, allowing repeated formal high sites. If exactly
one uses the common high, this is a detour: delete the midpoint
on the common-high side, and replace the two-edge leg through it by
the direct high-to-other-midpoint edge. The latter is an actual edge
of K. These local operations are unambiguous and do not interfere on
midpoints since pair edges form a matching. At each remaining
midpoint the other relations now lead to its two distinct high
endpoints (possibly formal copies); suppressing the midpoint gives
one edge of M. No repeated edge results because remaining midpoints
were distinct vertices of the given cycle. The resulting trace is a
nonempty closed edge-simple trail. Nonemptiness also follows from
the fact that any used detour retains its other midpoint and if the
cycle has no detours all its midpoints remain.

The only visits recreated with repeated high sites are paired
bypasses. Each high was actually used at most once in K, hence any
unpaired visit is unique, verifying the admission condition.
A retained high at an all-paired site accounts for at most one
optional restoration and cannot carry a detour: a detour attaches to
a used edge whose designated mate was deleted and hence does not use
a paired turn. All detours are therefore at mandatory sites and
use currently omitted mate edges. The cycle has exactly a length
in the asserted interval.

## Two consequences

For a simple M cycle of length t, let k be its number of paired
turns and q its number of pair ends used whose mate is absent.
Here P=f=k, giving all lengths [2t-k, 2t+q]. In particular if every
trail edge (on this simple cycle) is designated at exactly one
endpoint then q=t-2k. Avoiding dyadic cycles requires this entire
interval to miss the powers of two. The criterion is strictly
stronger for trails than for simple cycles; see the literal
figure-eight example in verify.py.

Take a family of simple t-cycles in M whose intersection graph
is a tree. For adjacent petals the intersection is a single high
vertex, with all these high centers distinct; there are no other
overlaps. Assume at each shared high a designated pair mixes the
two petals (takes one of the two incident edges from each).
For any connected j-node subtree take the subdivided petals.
At each of its j-1 joins cut the original connections through
the common high and use the crossed connections: connect the
designated pair by the direct midpoint edge, and the other
two midpoints through the high. This merges the two cycles with
a loss of one edge. One can verify connectedness inductively
by attaching a new leaf petal to an already merged cycle;
unused future shared sites have not yet been changed. Simplicity
follows from distinct centers and all other petal vertices being
private; at a join one of the two appearances of the shared high
is removed and only the other retained. The result has simple cycle
length j(2t-1)+1. No other adjustment at a common center is assumed.
As m=2t-1 is odd, let d be the multiplicative order of 2 modulo m.
A tree with at least (2^d-1)/m petals supplies a dyadic cycle,
since a tree has a connected subtree of any smaller positive size.
For t=3, three petals suffice; for t=5, seven suffice.
This is a global forcing condition, not an assertion that dense M
contains such a tree. This packet proves neither a density increment
for general minimal counterexamples nor a full dyadic clique of
window lengths.

## Reproduce exact controls

Run python3 verify.py. The verifier independently builds the
unweighted simple graph K and exhaustively walks its simple cycles,
then compares to the separate edge-simple trail interval implementation.
It tests a literal simultaneous shortcut+detour, a strict
figure-eight giving C16 although no simple M window includes a
dyadic length, and 500 deterministic bounded transition decorations.
The graph theorem is written mathematics plus exact controls.

Prior: Ducoffe–Dumitru, https://arxiv.org/html/2609.28594v1 ,
Lemma 3.5 gives the pure doubling auxiliary. Bisch's restriction:
https://ajbisch.github.io/papers/erdos-gyarfas.html .
No priority claim for general length-adjustment techniques.

The standalone LengthWindow.lean checks the numerical
interval decomposition, the simple-cycle specialization, and the
petal length recurrence in ordinary Lean 4.27.0. It does not
formalize the trail/cycle correspondence or the graph controls.
