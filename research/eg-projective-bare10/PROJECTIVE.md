# Projective ten-bare theorem

A finite connected simple cubic graph with a polyhedral
cellular embedding in the projective plane whose second
quotient has ten bare vertices contains a simple cycle
of length 4, 8, 16 or 32. The
[previous corrected theorem](https://github.com/derekblair/math-proofs/pull/233/commits/5a960d8cb3dea64b8e5062419075512231fc1529)
handles at most nine bare vertices, hence the new cutoff
is at most ten. Bare is defined in [CONTRACTION.md](../eg-crossing-hall-dual-cut/CONTRACTION.md).
This is not the unrestricted conjecture.

Under avoidance, [the cap-free degree bound](../eg-crossing-hall-dual-cut/PROOF.md) with
χ=1,b=10 gives N<28. The simple cubic second core has even
N. Its simple dual has F=N/2+1 vertices and 3N/2 edges,
so F≥6 by the simple graph edge bound and N≥10. Run the
model of [FINITE.md](../eg-crossing-hall-dual-cut/FINITE.md) on N=10,12,…,26, with two
projective-order-specific constraints.

## The seven-face octahedral-link obstruction

If the N=12 second core has six pentagons, the remaining
face is a hexagon by total degree 36. There cannot be seven
pentagons, also by 36. Thus a simple dual in this case
would be K7 minus three disjoint edges: one vertex is an
apex adjacent to all six others; each of the other six has
degree five and misses one other of the six. The induced
graph of apex neighbors is the octahedron, with eight
triangle triples (one vertex from each opposite pair).
They are the only candidate non-apex triangular facets.

The simple dual is a triangulation: each original cubic
vertex gives a three-distinct-vertex facet. These facets
are combinatorially distinct. Indeed, a repeated triple
would mean the same three primal faces met at both
vertices. The edge shared by each pair would then need
both vertices as endpoints, forcing three distinct
parallel edges, contradictory. The apex link is a simple
six-cycle, since the primal hexagon has six distinct
neighboring faces in cyclic order. There are six apex
triangles and six non-apex triangles. The two omitted
octahedral triangle triples cannot share an edge: each
octahedron edge lies in exactly two of the eight triples
and can be in at most one apex triangle. The edges of the
two omitted triples must therefore be exactly the edges
of the apex link, since every edge has two incident
facets. But the union of these two edge-disjoint
triangles is either disconnected or has a degree-four
vertex. Neither is a six-cycle. So at N=12 the pentagon
count is at most five.

## Neighbor presence in the eleven-face dual

At N=20 introduce a binary indicator p_f for each candidate
face state f of degree d≥8. Impose p_f≤x_f≤F p_f, which
makes p_f=1 exactly when f occurs. Write I_f for the set
of states incompatible with f in the all-endpoint pair
test. Since the dual is simple, any one f face has d
distinct neighbors, none in I_f. Besides those neighbors,
its own vertex is not a possible neighbor and may itself
have a state in I_f if f is self-incompatible. Whenever
p_f=1 we get

`Σ_{g∈I_f} x_g ≤ F−d−1+[f∈I_f]`.

When p_f=0 the left side is at most F. Both branches satisfy
the single necessary inequality

`Σ_{g∈I_f} x_g+(d+1)p_f ≤ F+[f∈I_f]`.


All variables in the finite model are nonnegative integers.
Replaying the rational leaves verifies infeasibility at every
listed N, using 490 exact Farkas leaves. Topology is proved here on paper and is not
Lean-formalized.

Replay: `python3 check.py` from a repository checkout containing the pinned base packet.
