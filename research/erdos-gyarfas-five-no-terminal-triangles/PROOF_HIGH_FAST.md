# One-high terminal triangles in the balanced exact-five chamber

Use the earlier generic half-size ≥5 result and the exact-two
unit-translation exclusion from #233. Let H be a connected simple
dyadic-free two-pole (ports a,t, order h with 2h≤N), with exactly five
terminal path lengths S and no hit in S+2, where N is the least
unrestricted counterexample order and D={4,8,16,…}. This includes
each side of [Ducoffe–Dumitru's balanced articulation](https://arxiv.org/html/2609.28594v1).
The earlier cubic-terminal-triangle packet handles both internal
neighbors cubic. Two high neighbors at a are already impossible:
delete a and double at the sole defect t. The remaining triangle
case is a–x–y–a, where x is cubic and y high. This note concerns
the exact case, not all articulation sides of larger spectra.

## Forced degrees and exact root placement

Let K=H−a. It is a proper exact-five pole at x,t, and its whole
terminal spectrum is S−1 (every K length lifts by adding a–x,
so its five or more lengths exhaust S). Its terminal x has two
cubic neighbors: if it had a cubic/high split, a second ordinary
peel would contradict the two-unit-translation result, and two
high neighbors are impossible by one-defect doubling. One neighbor
is y, which lost the edge a–y and so had degree exactly four
in H; the other is x's external neighbor u, cubic in H.
Both ports of an exact-five pole are nonadjacent and the pole is
biconnected by the earlier closure and block-chain lemmas.

At least one of y's two neighbors outside the triangle is cubic
in H. Otherwise K−{x,y} is connected: each remaining component
would have to meet both x and y by biconnectivity, and x has only
one edge out, to u. The two high external neighbors of y keep
degree ≥3, the surviving t loses no edge (x and t are not adjacent,
and y–t would give terminal length two in H), and only u and t
have degree two. Its ≥5 terminal lengths lift to K by +1, providing
a second exact unit translation from H, impossible. The analogous
argument rules out both non-x neighbors of u lying high: under
that assumption neither can be t, and x has only one edge out
after deleting u. This latter extra degree fact is not required
by the exact search.

The opposite old terminal t has two cubic neighbors in H:
the old a and t neighbor sets cannot overlap since S+2 misses D,
so if t were originally peelable then it would still be peelable
after deleting a, a forbidden second peel. Two high neighbors at
t were already impossible. Both terminals and all ordinary cubic
spine vertices so identified have exactly one nonbackbone incidence.

Pick a longest terminal path beginning a→x; it exists from
S(K)=S−1. It necessarily contains y, since if it did not then
starting a→y→x would lengthen it. Let j be y's index on the
spine, whose first indices are a=0, x=1. Either j=2, when chord
0–2 is mandatory, or j≥5, when both chords 0–j and 1–j are
mandatory. The omitted indices j=3 and j=4 would make C4
using chord 0–3 or 1–4. In the latter placement the two spine
neighbors of y are precisely y's external neighbors, so at
least one is cubic; the index-2 vertex is u and is also cubic.
In the j=2 placement, if x's unused neighbor u lies on the
spine it is a chord endpoint and has its own cubic incidence
cap. In either case y has exactly two extra incidences:
in j=2 it has one mandatory chord and one other extra, which is
preserved because an outside choice keeps at least one edge
at every represented contact; in j≥5 both extras are preserved
chords. The opposite terminal's spine neighbor and its other
neighbor if represented as a chord endpoint have their cubic caps.

## A real fusion forces a pair next to a dyadic value

Temporarily use the rooted half U=H+c, adding only c–a and c–t.
It is dyadic-free by the forbidden S+2 translate. Vertices c,y
are nonadjacent and their only common neighbor is a: c has only
a,t, and y–t would give a length-two a–t path in H. Fuse c,y into
w, suppressing the duplicate edge to a. The order is h, and only
a has degree two. Double by identifying the two copies of a,
so minimum degree reaches three at order 2h−1<N. A dyadic cycle
must therefore already appear inside one copy of the quotient.

Such a cycle cannot use the duplicate-projection edge w–a:
whichever original preimage produced its other incident edge
at w, choose that same preimage for the shared edge and lift
the entire simple cycle to U, impossible. Nor can the cycle
avoid w or use two edges from one preimage. It must therefore
open into a c–y path via c→t, and it never uses y–a. This yields
a simple y→t path in K of length P−1 for a dyadic P (it cannot
visit a internally, since a's other neighbors in U are c and x,
and its old usable y–a edge is excluded). More directly, once
c is the start, the residual path lies in H; a has only the
neighbors x,y there, so going through a would require y–a.

If this y→t route avoids x, prepending x–y gives length P in
S(K), while prepending a–y to the route gives P in S and hence
P−1 in S(K). Thus S contains (P,P+1).
If the route uses x, it starts y–x (because x has degree two
with neighbors y,u; using x later would have to return to
its start y). Dropping that first edge gives P−2 in S(K);
prepending a–y gives P in S and hence P−1 in S(K).
Thus S contains (P-1,P). This common-adjacent dyadic pair
is a graph-imposed condition, independent of arithmetic-only
summing. We also reuse the proven exclusion of ≤1 positive even
deficit in the proper midpoint budget (research/erdos-gyarfas-five-one-even-midpoint/);
K has 2(h−1)+1<N and exact translation leaves deficits invariant.

## Independent finite domain and exact five-contact geometry

The generic spine bound is L≤527. Add (S+1,S,S-1) hitting D;
the last follows from K. The two mixed copy tests are
(2S+1,2S-1) hitting D, respectively from H and K.
The old (S+2) misses D. The mandatory triangle anchors force
either (L-1\in S), or (L-j+1,L-j+2\in S) for some j≥5 with
neither j nor j+1 dyadic; in either case S has consecutive values.
The C++ generator selects one witness for each of the three
distinct zero/±1 dyadic translates, and fills the two remaining
slots. If the three chosen witnesses do not already contain a
consecutive pair, at least one extra is consecutive to a witness,
or the two extras are consecutive; these branches are explicitly
exhaustive. The source applies the positional anchor test before
emitting the complete canonical sorted domain. A separate brute
test on all five-subsets through maximum 24 checks this enumeration.

Then apply the earlier cheap span cap with at most five contacts
per selected ear, require the new paired dyadic/e≥2 constraints,
and refine by exact deficit-rank contact capacities and grouped
contact union. No bound on graph order h is used in this finite
spectrum calculation. These necessary filters do not assert
existence of a side realizing any of their outputs.

Unlike the cubic triangle chamber, a five-contact shape cannot
be categorically omitted here. The source builds every admissible
deficit matrix by the successive parity/triangle rule; for a
matrix and five ordered spine contact positions (x_0<\cdots<x_4),
the inside-neighbor distances are (d_{ij}=x_j-x_i-\delta_{ij}-2).
For every quartet i<j<k<l, the two crossing four-point sums
have the same span part. If their fixed deficit sums differ,
the noncrossing sum must tie the larger distance, prescribing
the internal gap (x_k-x_j). If the crossing sums agree, the
same comparison gives a lower bound on that gap. The positioning
generator applies these safe equalities/lower bounds, positive
ear length, and the literal single-ear cycle check before
reconstructing the tree. All translations are then allowed.

Any weighted tree on five marked points is represented by one
of 15 labeled binary topologies, allowing zero arms and internal
stems; a marked internal point can be adjoined as a zero arm,
and polytomies resolved with zero stems. In such a topology
there is a central leaf and two cherries at opposite ends,
so there are five times three choices. The source solves arms
and stems using their pair-distance differences and verifies
all ten distances. It contracts zero stems, adds the positive
unit boundary edges to each leaf arm, and thus represents every
actual tree choice. The included 1,000 known random metric
controls (including zero arms/stems) and a concrete five-contact
weighted spine/tree verify positive reconstruction. The latter
expanded graph has terminal lengths 7,9,11,13 and cycles
6,10,14,18; it lacks the degree completion and is **not** a
witness for an exact-five side.

All candidate layouts use the proved root anchors and cubic
incidence caps. The exact degree-four incidence is checked at
y, and in the j≥5 mode both exterior neighbors cannot each
consume two extras. The remaining weighted-cover logic is the
previous validated one: cover every spine vertex, pairwise
independent interval/cycle checks (with at most one saturated
two-contact component), and exhaustive checks of literal weighted
portal paths and dyadic cycles. The source need not retain all
old path lengths, only represent every actual graph by a
necessary skeleton. Three/four-gap masks are omitted without
weakening the correctness of rejection (the relaxation still
checks every actual weighted path).

## Analytic star comparators (independent of the search)

For a portal a with two nonadjacent cubic neighbors x,y and four
distinct cubic outward neighbors, put R=H−{a,x,y}. It has the
four degree-two exits and degree-two t. Contracting the three-vertex
star into one vertex gives a degree-four vertex, no duplicate edges,
and only t low. A strict one-defect double forces a dyadic cycle
which crosses between the two arms (same-arm routes lift unchanged).
Thus the cross-exit spectra in R collectively hit offset +2.
Removing a and instead adding xy gives the same conclusion for
offset +3: the forced dyadic cycle uses xy, and the remaining old
pieces from x and y lead to opposite R exits. Both comparators have
strictly smaller order after doubling. The old routes through a
exclude cross offset +4.

In fact **each arm separately has a dyadic terminal path in H**.
For one designated arm (say x), attach its two exits to fresh p
(one edge each) and the other arm's two to fresh q, add p–r–q
with fresh r, and add edge t–p. In the resulting order-h graph
p,q,t and all exits have reached degree at least three; only r
is low. Double at r to get order 2h−1<N and a dyadic cycle
inside one copy. Each simple cycle uses at most two local connector
paths, each between two distinct boundary contacts in R. A single
such path between exits has length two on one arm (safe by the
old cubic neighbor), or four across arms (safe by the old a-star).
A local path from t to the q-arm has length four, safe because
the complementary R path plus two is an old terminal length
and its +2 is forbidden. A t-to-p local path of length two gives
an actual dyadic a→t path via x. For two disjoint local paths,
one uses p, the other q. If both join their same-arm exit pairs,
the cycle can be lifted unchanged in H via x and y, impossible.
The only other possibility uses the length-two t-to-p-arm path
and the length-two q-arm pair. The two disjoint R paths pair
t with one q exit and the p exit with the other q exit. Replace the
connector path between q exits by the old two edges through y,
and replace the t-to-p path by the old two-edge prefix from a
via x to that p exit. The result is a simple a→t path of the
same dyadic length through x. Swap roles to get a witness for
the y arm; equality of the two powers is not asserted.

Consequently **H−a is nonbipartite** in this cubic-four-exit
case. Otherwise the two arm dyadic paths each give an odd path
from x or y to t inside H−a. The original x,y would have the
same color (opposite t), and adding a would preserve bipartiteness,
contradicting the mixed double forcing both terminal parities.
This does not assert that each arm has a t-colored exit when
R is bipartite: one of the constructed paths may take the
opposite arm as an internal detour.

A conditional two-portal packing variant concerns a bipartite
Q=H−{a,t} when the four distinct portal neighbors are cubic
and each old portal's own neighbor pair has opposite colors.
There are two monochrome cross pairs. If one pair A,B has its
Q-path lengths +2 avoiding D (its +4 is already safe via the
old route through a,c,t, equivalently by S+2-miss), cap that
pair by A–p–q–B with new vertices and extra edge p–B, and
cap the other monochrome pair by one edge. The local offsets
for A,B are two (protected) and three (odd), and the other
edge case is odd. The internal gadget triangle has length
three. The only defect is q, so one-defect doubling gives
order 2h−1<N. A dyadic cycle must use both local paths, with
two vertex-disjoint Q paths in the complementary pairing.
Every Q-pairing length sum is even, so only total local
offset four is possible. A cross Q pairing would then lift
to an old dyadic cycle through a and t; the remaining pairing
uses the two same-side portal-neighbor pairs. Both such
Q paths are odd, giving two vertex-disjoint odd cycles
through a and t separately when closed by their old caps.
Thus in the absence of this particular packing, **both
monochrome cross pairs must hit +2**. No claim that either
pair must miss +2 is made.

## Analytic rooted-layout filters and final result

There are 484,003 canonical arithmetic profiles, of which 12,315
meet the cheap span capacity, 10,187 also meet the new common
dyadic adjacency and e≥2 requirements, 5,263 meet the exact
deficit contact bound and 1,597 meet the grouped contact-union bound.
Of the last set, 469 have at least one necessary five-contact
rank matrix. The 1,597 profiles together give 2,157 anchored
layouts, of which 452 have j=2. Two independently justified
analytic categories substitute for weighted cover in 116 of
those layouts, as follows.

**A2 (114 layouts).** In mode j=2 with exactly three positive
even deficits, anchor chord 0–2 has deficit one, the only odd
positive deficit. Any shortcut ear whose endpoints are both
at indices ≥2 is disjoint in open span from the anchor;
taking both replacements therefore requires its deficit d
and also d+1 in Δ. This implies (d\in\{0,1\}). No
outside component wholly at indices ≥2 has three contacts:
the tree triangle would make its outer deficit ≥2. Nor can
it have two, because saturation gives all of Δ and the
largest deficit cannot be incremented by one. Index 0's
sole extra incidence is already occupied, so every outside
component must meet cubic index 1 and there is at most one.
Any further chord with both ends ≥2 has deficit 1 (span 2).
Two span-two chords with start separation 1 would give C4.
Hence these further chords have disjoint open intervals, and
at most one can occur along with the mandatory chord;
three independent deficit-one replacements would give the
forbidden odd deficit 3. Consequently all nonbackbone
incidences cover at most 2 vertices at the anchor, 2 at one
farther chord, and 5 at the unique outside component.
If there is no outside component, one additional chord
through index 1 instead contributes at most two. In either
case L+1≤9, so L≤8. Since minimum length is at least three
and length six is forbidden by S+2, the only conceivable
five-spectrum would be {3,4,5,7,8}, which does not have three
positive even deficits. This excludes the layout directly.

**A5 (2 layouts).** For j=5, L=67 and
(Delta=\{0,2,3,4,m\}) with (m\in\{6,8\}),
anchors 0–5 and 1–5 have deficits 4 and 3 and fill the
extra incidences of 0,1,5. Assume for contradiction there
is any such side, and among witnesses of its *same* h,
S and one-high triangle geometry choose H with minimum
edge count. It has no adjacent ordinary high vertices:
deleting an edge between them leaves H connected (it is
biconnected), leaves all degrees at least as required, and
cannot shrink S (the smaller-edge pole still has ≥5).
If this reduced the high triangle neighbor y from four to
three, it would give the already excluded cubic terminal
triangle; otherwise it remains a smaller witness in the
same family. Re-select the rooted longest orbit in this
edge-minimal graph. If it is not of type A5, the generic
certificate for its other anchor (A2 or weighted exact)
already rules it out. This justifies using the extra
edge-minimal degree fact in the remaining type.

Both anchor chords are disjoint from any pair with endpoints
at indices ≥5. Such an ear must therefore have (d+3,d+4)
in Δ, forcing d=0. This rules out every chord wholly in the
suffix (strict deficit positive) and any entirely-suffix
outside component (triangle for ≥3 contacts, saturation
for exactly two). A prefix–suffix ear uses start
(k\in\{2,3,4\}) and end u≥6. Its two crossing route
deficits (d+2k-6,d+2k-7) must both be in Δ. The only
consecutive pairs in Δ are {2,3} and {3,4}, hence possible
d are respectively {6} if present for k=2, {3,4} for k=3,
and {2} for k=4. For a fixed k this has width at most one.
Therefore no outside component can have one prefix and
two suffix contacts (a tree triple demands their two
prefix–suffix deficits differ by at least two). A
saturated two-contact component cannot connect these ranges
either, as all five deficits do not fit width one. Hence
each outside component meeting suffix indices ≥6 has exactly
one suffix contact and at least two of the available prefix
indices 2,3,4. Index 2 is cubic; indices 3,4 are adjacent
and cannot both be high. Thus each such component spends
at least one cubic prefix incidence, and there are at most
three of them. Cross chords, whose spans are d+1, can
only reach suffix endpoints 7,8,9. All vertices 10,…,67
then must be covered by the same at most three outside
components, each with just one suffix contact, impossible.

The remaining 2,041 anchored layouts are all rejected
by weighted exact cover (4,414 branch states; no reduced-cover
survivors among those exact layouts). In total:
[
               2157=114\ (A2)+2\ (A5)+2041\ (exact).
]
No profile or anchor is omitted. The solver considers all
candidate anchors independently of the proof, recording
the precise justified analytic categories instead of
running weighted search for them. This closes the one-high
triangle branch. Together with the previous cubic terminal
triangle exclusion and the one-defect argument against
two high neighbors, neither terminal of any balanced
exact-five side lies in an internal triangle, or in a
triangle through the old cut vertex (the two side portals
are nonadjacent). This says nothing about triangles elsewhere,
exact-five triangle-free sides, or full articulation.

Cubic terminal triangle companion SHA-256:
e40a41cda3badef33682e8daf8eaeac6b54753c4e1fe6b54cbc5d7f293b2f062.
