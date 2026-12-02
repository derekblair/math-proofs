# Terminal peeling of balanced exact-five articulation sides

Let D={4,8,16,…}, and suppose a finite simple unrestricted
Erdős–Gyárfás counterexample of least order N exists. Let H be a
connected dyadic-free graph of order h with 2h≤N, with two marked degree
two portals, all other degrees ≥3, and exactly five distinct simple
portal path lengths S. Assume no length in S+2 is dyadic. This last
condition holds for either component of G−c in the balanced
articulation setting of [Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1):
adding the two old incident edges at c closes each terminal path
in the original counterexample. The proof does not require the
two sides to be isomorphic, and applies to any pole with these
assumptions.

An admissible peel deletes a portal whose two internal neighbors
are one cubic and one of degree at least four. The cubic neighbor
becomes the marker in place of the deleted portal. Peels can take
place at either end, changing the chosen end between steps.

## The exact peeling rule

Use the established unrestricted half-size result (PR #233): a
dyadic-free degree-two two-pole of order at most N/2 has at least
five distinct terminal lengths. An exact-five pole is biconnected:
the previously established chain of nonbridge tiles of any
articulated pole would already yield at least 4+4−1=7 via independent
paths in two tiles. Its portals are nonadjacent: deleting adjacent
portals leaves a connected pole at the two distinct old external
neighbors, or a smaller graph with at most one degree-two defect
if an external neighbor retained degree ≥3. The latter is
impossible by directly using it or doubling at that defect. In the
pole case it has ≥5 terminal lengths, and in the original pole their
translate by +2 together with the old portal edge gives ≥6. (If
the two external neighbors coincided, biconnectivity excludes any
other vertices, and the resulting triangle would have a low nonportal.)
The same facts apply at every step.

Deleting the chosen portal leaves a connected graph (by
biconnectivity), preserves all other ordinary degrees except at the
two distinct neighbors, and makes only the cubic neighbor a new
degree-two defect. It cannot be the other portal because they are
nonadjacent. The resulting smaller graph still has exactly two
defects and no dyadic cycles. Every one of its at least five actual
terminal path lengths lifts by prepending the deleted portal's edge
to the new portal. Thus its *entire* spectrum is exactly S−1, since
its lift is a subset of the old five-element set. Inductively, after
j admissible peels the spectrum is exactly S−j. This is an equality
of actual spectra, not only an available subset or parity statistic.

A portal cannot have two high-degree internal neighbors: deleting
it would leave the other portal as the sole degree-two defect;
identifying the defect of two disjoint copies of the residue gives
minimum degree three and order ≤2h−3<N, with no new simple cycles
across the identification. Therefore a terminal that cannot be
peeled has two cubic internal neighbors. A finite complete peel
process ends with both portals of this kind.

## Arithmetic screens and finite ranges

Write (H_j) for the result after j peels and (S_j=S-j).
The usual add-edge, fusion, and one-edge/one-fusion two-copy repairs
(lower order than N) imply (S+1) hits D and that (S_j) and
(S_j+S_j+1) hit D for each (0≤j≤k). In particular S−r hits D
for every r=−1,0,…,k and (S+S+1-2j) hits D for j=0,…,k.
Nonadjacency at the last level gives min S≥k+2. The initial
S+2 avoidance remains an initial constraint only. We do not
invoke any third-copy budget. These necessary tests in
(S+S+1-2j) mean the two actual lengths may differ, as they
must here by parity.

Set L=max S and Δ={L-s : s∈S}, with zero included. Let e≤3 be
the number of positive even deficits. The two-copy +1 hit
forces both parities. Strictly shortening chord or selected power-ear
intervals whose open interiors are disjoint, including touching
intervals, give independent replacements with all subset sums in
Δ. There are at most four such intervals; at most three unless S
is a five-term progression. For the latter assertion, if four
interval deficits are not all equal, start with two unequal ones
and obtain four subset sums before adding the other positive
deficits, which each add a larger sum. Each class is therefore
stabbed by at most p=4 open half-integer gaps (p=3 off AP).
Power ears from each outside component are the usual cap witnesses:
a shared inside neighbor gives length two, or use a fresh cap vertex
for at least three distinct inside neighbors; for only two edges
cap by a one-defect midpoint and double at that defect. The sizes
are all strict; all noncontact vertices of the outside component
have retained internal degree at least three. Such a power ear is
strictly shortening: neutrality closes a dyadic cycle, and a
lengthening ear contradicts L.

Every outside component has at most five distinct spine contacts.
Choose one inside neighbor per contact and a spanning tree. Its ear
deficits satisfy for i<j<k both (d_{ik}≥d_{ij}+d_{jk}+2) and
(d_{ik}\equiv d_{ij}+d_{jk}\pmod 2), by the tree triangle and
parity formulas. With six contacts, any adjacent pair can be
extended in a five-interval strict nesting chain, showing every
adjacent deficit is zero. Parity then forces every deficit even,
and a chain uses all five allowed deficits, contradicting both
parities. This proves the contact bound regardless of contact
multiplicities.

At a gap and fixed positive deficit, at most e+1 chords occur:
equal spans and earliest start differences give distinct even
positive deficits through the crossing formula (start gap 1
would be C4). At most e+2 power ears occur: intervals cannot be
nested or equal (twice the outer power), so starts and ends
increase; each later start determines one of e+1 overlaps with
the first end. A spine has at most (4p(e+1)) chords and
(4p(e+2)) components, counting at most two extra covered
scaffold vertices per chord and five per component. Every spine
vertex needs such coverage, so
[
L+1≤4p[2(e+1)+5(e+2)]≤528.
]
This bound applies to the initial **and** peeled five-spectra.

For k=3,4,5 the width of a single hit window [a−k,a+1] is at
most six. A single length a can cover at most two of the required
shifts, and can cover two only via 4 and 8, so
(max(7,k+2)≤a≤k+4). At least k−3 such lengths must be used.
Enumerate a choice of that many double hitters, then for every
uncovered required shift choose a length realizing it. Finally
fill any uncommitted positions freely, sort, deduplicate, and filter
by all stated tests. This is an exhaustive finite arithmetic
generation, not numerical sampling and not a realizability claim.

## Finer exact covering of the peeled spectra

The source applies tighter necessary contact capacity to each final
candidate (S_k). For deficit d, its own interval family can use
at most as many gaps as the largest r with 0,d,2d,…,rd in Δ:
r mutually disjoint selected replacements must realize these sums.
For a chord with deficit d, fixed span is d+1, so a later start
differs from the earliest by at most min(d,L−d−1); the crossing
cycle and its new route impose the exact old admissible
differences. For a selected power ear of deficit d and minimum
allowed span w, later overlaps with the first end are at least
2w−L, and are consecutive in a list only when differing by
at least two (start gap one causes a lengthening route).
One more cap is 1+floor((L−w)/2) since all starts are at most
L−w. These apply separately per chosen gap (each selected interval
is assigned to one of its gaps).

At most one outside component has exactly two contacts here.
This is the established saturated two-contact lemma, which transfers
to exact five: its three boundary count cases give smaller genuine
poles; each now has ≥5, so the entire five-element terminal
spectrum is reproduced when substituting that component's ear.
If there were two such components, their two full spectra give
≥9 on disjoint/touching intervals, neutral selected ears lengthen
a crossing route, and for nested intervals one can choose the
same deficit as an outer power ear to get its doubled cycle.
In the count above, a class whose selected power deficit appears
only in a two-contact matrix contributes to this single shared
at-most-one slot. Otherwise the maximum possible contact count
for that deficit is the maximum dimension of a compatible deficit
matrix having that value in a pair.

The matrix generator incrementally adds the column of the last
contact, requiring the displayed triangle with +2 slack and all
parity identities for triples using that contact. The remaining
entries are already validated from the preceding matrix. It
therefore enumerates every allowed necessary matrix, without
assuming that a numeric matrix is a graph. No five-contact
matrix occurs for any exact-search profile here. For three/four
contacts, reconstruct length-two-shifted integer tree metrics by
triangle/even-sum or the three possible quartet splits; contract
zero internal stems, and keep positive boundary arm lengths.
Choosing a spanning tree containing the selected power ear, with
one actual chosen neighbor for each distinct contact, ensures every
literal candidate survives this representation. A two-contact
component has its full five-length alternate set in pairwise tests;
only a single actual power route of it is stored in the literal
shortened graph.

The exact weighted search branches on an uncovered vertex and
enforces no forbidden weighted cycle, no actual terminal path
outside the assumed S, and at most one extra incidence at each
portal. A representative need not realize every old path length.
When min S=2, the unique common neighbor is forced:
if on the spine, force its terminal chords not already on the
backbone; if outside, the exact degrees of both portals pin that
same outside neighbor under every possible representative
choice, forcing the length-two between-terminal power ear.
No shortest-path anchor is used when min S>2, a safe relaxation.
All search claims concern these necessary compressed graphs.

The second capacity screen in the three-peel case combines chords
and power ears of each deficit within one gap. Candidate intervals
must have allowed weight (one or a power ≥2), positive deficit,
and a nondyadic cycle with the spine. If intervals of the same
deficit at that gap nest, the outer power ear creates its doubled
cycle with the inner item. An outer chord cannot properly contain
an equal-deficit interval (it already has least span), and two
identical chords are impossible. Thus pairs must cross strictly.
For deficit d the crossing route gives deficit (2d-2\,overlap),
and the corresponding cycle has length (2\,envelope-2d). Keep
only pairs passing these tests, and maximize over all compatible
interval cliques the number of **distinct** endpoints plus the
upper bound on private contacts per power ear. Pairwise strict
intersection entails a common open gap for intervals. Multiplied
by the number of necessary gap classes this upper-bounds the whole
deficit group; no compatibility *sufficiency* is claimed. Components
which can have only two contacts still use one shared slot. This
finite cap removes the remaining worst longest-spine domain
(60,61,62,63,64): its cap is 59, below its required 65 covered vertices.

## Result and scope

Three peels give 200 arithmetic profiles, 46 span-cap survivors
and 25 exact cover inputs. All 25 fail, with 4,283 exact search states.
Any longer sequence has a three-step prefix, so **no sequence
of three or more admissible peels is possible**. Every complete
peel process ends after at most two operations, with both terminals
having two cubic inside neighbors. As independent additional
checks, the four-peel screen gives 65→14 and fails all 14
(100 states), and the five-peel screen gives 40→9 and fails
all nine (23 states). These arithmetic tables have abstract
survivors before exact coverage; there is no claimed actual
graph witness or general elimination of articulation. Exactly
five terminal lengths without three peels is not excluded.

## Mixed two-copy context

In [iis:2612.00582](https://isitsolved.com/journal/2612.00582/a-lean-formalization-of-iis-2611-00573-and-a-path-length),
the narrow-detour characterization concerns a wider equivalence,
not a guarantee that its ring order is smaller than the starting
balanced counterexample. [iis:2612.00613](https://isitsolved.com/journal/2612.00613/a-lean-formalization-of-iis-2611-00573-and-an-exact-two-copy)
gives the same-side ordinary shifts and an atlas of trim/trim
connectors. The ordinary 0,1,2 ring constructions also apply to
a pair of distinct balanced sides, since their orders are equal
and the constructions only use path sets; this alone cannot
exclude equal abstract spectra.

For a separate mixed trim/full test, let R be one adjacent side
trimmed at its two portals (order h−2, spectrum T), and H the
other full side (order h, spectrum S). The local safety sets are
3 and 4 for R, and 2 for H, by the old portal closures. Connectors
with m vertices including q distinct ports lead to order
(2h−6+m), so m≤6 is strict. The small labeled atlas atlas.py
finds eight connectors total in this class: one at each of
(q,m,j)=(2,2,0),(3,3,1), two at (4,4,2), and four at (4,5,3).
Here j is the singleton two-copy offset (there were no others).
In particular j=3 can be checked directly: R ports 0,1, H ports
2,3, add one fresh z adjacent to 0,2,3 and edge 1–2. The two
single-piece offset paths are of lengths 3 and 2 respectively,
and the only disjoint crossing connector pairing has total 3.
Thus (T+S+j) hits D for each j=0,1,2,3. This auxiliary
conclusion is not used in the peeling exclusion, and does not
by itself exclude any general articulation branch.
