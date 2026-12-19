# Parity projection for arbitrary asynchronous supports

Let M be any finite simple graph without a simple C4 or C8.
Let B be any set of s vertices of degree at most four; no layer,
no bipartiteness of M, no synchronized cuts and no assumption
that B is independent. At each outside vertex u, pair up its
neighbors in B into disjoint pairs, with precisely one left
over if their number is odd. Each pair is an edge of a projected
graph F on B, owned by u.

F is simple: two edges with identical endpoints from different
owners give M C4, and an owner cannot repeat a pair. F has no C4.
A hypothetical projected C4 cannot use the same owner on
consecutive edges, since an owner's pairs are disjoint.
If a repeated owner appears on opposite edges of the C4 it meets
all four distinct B sites. Another edge's different owner then
shares its two endpoints with the repeated owner, giving an
M C4. If there are no repeated owners, the four owners are
distinct outside B, and the ordinary length-two expansion
of the projected C4 gives a simple M C8. In every case a
contradiction. In particular adding two disjoint projections
from one owner of degree four is sound; requiring all owners
to have degree exactly two is unnecessary.

Let o(B) be the number of outside vertices having an odd
number of neighbors in B. Since each owner discards exactly
one incidence if its B-degree is odd,

  D = 4s - 2|E(F)|
    = Σ_(v in B)(4 - d_M(v)) + 2|E(M[B])| + o(B).

The maximum degree of F is at most four, because at each B
vertex, each projected incident edge consumes a different
outside owner incidence. Write E4(s) for the maximum number
of edges of a simple C4-free graph on s vertices of maximum
degree at most four. Thus for arbitrary B,

  D >= 4s - 2 E4(s).

One elementary bound follows by counting wedges in F:
6s - 3D <= Σ_v C(d_F(v),2) <= C(s,2), since the loss from
a missing incident edge is at most three and each unordered
pair has at most one common neighbor. Consequently

  D >= ceil(s(13-s)/6),

rounded up to the nearest even integer if desired. The
constrained extremal E4(s) gives a sharper bound.

## Exact parity-code consequence and sharpness

Take any bipartite finite Tanner graph, the vertices in one
part regarded as variables, each of degree four. Assume the
Tanner graph has no C4 or C8 (C6 is allowed). For any set of s
variables, the Hamming weight of its binary syndrome is exactly
o(B), since its graph edges to checks are all cross-part and
each variable has degree four. Therefore its syndrome weight
is at least 4s-2E4(s).

This constant is sharp for every s across this class. Take a
maximizing F, subdivide each of its edges by its own check,
and attach 4-d_F(v) different leaf checks at each variable v.
The resulting Tanner graph has no C4 or C8 because its only
non-leaf cycle edges are subdivisions of the simple C4-free F.
The support on all variables has syndrome weight precisely
the number of leaf checks, 4s-2E4(s). This is an exact
extremal equivalence, not a claim of optimal expansion in
any one fixed graph or arbitrary left degree.

In particular every nonzero kernel support has size >=15.
Indeed syndrome zero makes the projection 4-regular. The
wedge bound gives s>=13; s=13 would force each edge to lie
in a unique triangle (26 edges, impossible). For s=14 each vertex has precisely one site not sharing any
common neighbor. Hence at most one incident edge can fail to be
in a triangle. But the incident triangle edges occur in pairs
(each triangle contributes two, with no overlap since C4-free).
The number of nontriangle edges at the degree-four vertex is
even, so zero. All 28 edges would belong to unique triangles,
impossible since 3 does not divide 28.
A connected C4-free 4-regular graph on 15 sites, supplied in
BOUNDS.log, attains distance 15 by edge subdivision. In its
Tanner graph the check at each edge forces equality of the
two endpoint bits, so connectedness makes the only nonzero
kernel word the all-one word. The lower distance argument
also suffices to establish minimum weight for this witness.

This gives a real obstruction on any independent even-neighborhood
set of degree-four clean sites in an asynchronous strip, and
a boundary-defect lower bound for arbitrary site sets. It does
NOT assert that such a small support is unavoidable in bounded
cutwidth, and does not resolve the Erdős–Gyárfás conjecture.

## Minimum-support rigidity (exact 15-vertex catalog)

There is an additional finite refinement using the two unlabelled
15-vertex 4-regular C4-free graphs. On each, check all 345 disjoint
edge pairs ab,cd. In no case does completing the vertices by
each of the three perfect matchings on {a,b,c,d} produce a
simple 4-regular C4-free graph each time. The script rigidity.py
checks this directly; with --geng it also regenerates the catalog.

It follows that at any zero-syndrome support of size 15, every
check with any support neighbor has exactly two such neighbors.
For if one had at least four (its support degree must be even),
take two disjoint pairs in that check's projection. Holding all
other pairs fixed, freely re-pair these same four sites in all
three ways. The projection theorem forces each to be simple
4-regular and C4-free, contradicting the recorded switch test.
Thus on the support together with all interacting check sites,
the Tanner subgraph is literally the subdivision of one of
the two isotypes. The conclusion does not constrain edges from
those checks to variables outside the support.

## Replay: small exact extremal table

BOUNDS.log lists s, E4(s), minimum syndrome, and a literal graph6
witness for s=1..17. 'python3 verify.py' rebuilds and checks every
literal projected and Tanner graph. To confirm maximality of each
E4(s) in addition, 'python3 verify.py --geng /path/to/geng' runs
the standard nauty exact generator with '-f -D4' for every higher
edge count, checking actual successful no-output completion.
No timeout is treated as negative evidence. No Lean claim.
