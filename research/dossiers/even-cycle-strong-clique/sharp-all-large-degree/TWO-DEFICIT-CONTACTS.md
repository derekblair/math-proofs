# All light ports are sparse at deficit one or two

Let n=2k−1, with heavy roots and light matched pairs as in the
[sharp upper bound](COUPLED-CUTOFF.md), and write q=n−ℓ for the
number of heavy roots. For ℓ=1 and k≥4, and for ℓ=2 and k≥5,
**every light endpoint has at most one selected contact to the
heavy partners**, without any extra cover hypothesis. Consequently
the sharp upper bound is valid at Δ≥4k−2 in the ℓ=1 branch and
Δ≥5(k−1)+2 in the ℓ=2 branch. Other deficits are not treated here.
This is a paper proof with exact controls, not a Lean claim.

## When prescribed ordinary Hamilton paths exist

We use the following elementary observation. If a graph on q
vertices has degree sums at least q+1 on all nonadjacent pairs,
it has a Hamilton path between any two prescribed vertices u,v.
To see it, adjoin a vertex adjacent precisely to u,v. In this
new graph of order q+1, any missing edge ab among the original
vertices may be added without changing Hamiltonicity. If a
Hamilton cycle uses the added edge, remove it to get a Hamilton
path a=x₁,…,x_N=b in the graph before adding it. The two
sets of indices i with axᵢ₊₁ or xᵢb an edge have combined size
at least N and lie in {1,…,N−1}. An overlapping index closes
the original Hamilton path into a Hamilton cycle without ab.
Add all missing edges among the original vertices one by one.
At the end a Hamilton cycle exists since the originals form
a clique. Removing the new vertex from the recovered original
cycle gives the required path.

## Deficit one

The core complement has no path on three vertices and hence is
a matching plus isolates. In fact it has at most one edge:
[EQUALITY-STRUCTURE.md](EQUALITY-STRUCTURE.md) constructs an exact
weight-q+2 cycle otherwise, which lifts to C₂ₖ. For any two
prescribed roots, omit a third vertex, leaving q−1≥5 vertices.
The ambient graph on these vertices is a clique minus at most
one edge, so the degree-sum observation applies. Its Hamilton
path has weight q−2=2k−4.

## Deficit two

The core complement B has no path on four vertices: this is the
heavy-core missing-path lemma, since q=n−2>k. As established in
the [equality analysis](EQUALITY-STRUCTURE.md), B is a disjoint
union of stars (including isolates) and triangles. Here q is odd
and at least seven. The following shows there is a simple path
of weight q−1=2k−4 between **any** two prescribed distinct roots.

If every complement component has order at most (q−1)/2, its
maximum degree is at most (q−3)/2. The ambient graph therefore
has minimum degree at least (q+1)/2 and the prescribed ordinary
Hamilton path exists. Otherwise there is just one large
component. It must be a star. Write c for its center, L for
its leaves and A for all other vertices. Thus |L|≥|A|.
In the ambient graph, L is a clique complete to A, c sees A
but not L, and we do not use edges within A.

If c is not a prescribed endpoint and |A|≥2, insert c between
two vertices of A in a red route, treating those two as an
ordered block. When both endpoints belong to A and |A|≥3,
take the first endpoint and an A vertex other than the final
endpoint for the block. When exactly one endpoint is in A,
start there and use another A vertex for the block. If both
endpoints are in L, use any two A vertices for the block. The
remaining A vertices can be separated by L vertices; extra L
vertices extend any of the resulting L runs. More precisely,
with two, one or zero endpoints in A, the number of L vertices
needed to separate the ordered A blocks and start or end the
route is |A|−2, |A|−1 or |A| respectively. In each feasible
case an ordinary Hamilton path results. The excluded case
|A|=2 with both A vertices prescribed is covered below.

If c is prescribed and |A|≥1, put a vertex of A immediately
after c, different from the other endpoint. The same alternation
works: after starting in A and ending in A or L it needs at
most |A| leaves. The only exception is |A|=1 with that sole
A vertex prescribed. In that exception, or when A is empty
and c is prescribed, start c with one doubled edge to an L
vertex and follow an all-ordinary path to the other endpoint.
Omit one L vertex. This uses q−1 vertices and one doubled
edge, giving weight q−1.

It remains to treat routes with c unprescribed that did not
admit the ordinary block construction. In each, include c and
omit exactly two vertices:
* Both endpoints are in L and |A|≤1. Use c and q−3 leaves,
  including both endpoints. Start at the first endpoint, go
  through c to a leaf different from the final endpoint, then
  finish through the remaining leaves.
* One endpoint is the only A vertex and the other is in L.
  Use both specified vertices, c, and enough leaves for q−2
  total vertices. Start at A, go to an L vertex, through c to
  a different L vertex, then finish at the specified leaf.
* Both endpoints are in A and |A|=2. Start at the first A
  vertex, go to a leaf and through c to another leaf, then
  through all the other chosen leaves to the other A vertex.

These routes have exactly two doubled steps, q−2 vertices,
and hence weight q−1. The leaf counts above follow from q≥7.

## Transfer and bounds

With two contacts from a light endpoint to heavy partners,
lift the prescribed exact-weight path between their roots using
distinct free vertices. The heavy-root supply is at least k for
every doubled step, and the path has weight 2k−4. Return via
the two heavy partners and the light endpoint, using four edges
and no repeated vertices. This gives the forbidden 2k-cycle.
Hence every light endpoint has at most one mate contact.

If a light pair has an outside neighbor, the opposite endpoint
has no selected mate contacts by five-edge augmentation. The
pair then has at most n−2 outside edges and at most one mate
contact. Without outside edges the pair has at most two mate
contacts. Thus the coupled cost is ≤n−1 per light pair. For
ℓ=1 the omitted budget is at most 1+n−1=n, while the missing
core contribution to the target is at most
binom(n,2)−binom(n−1,2)+1=n. This gives Δ≥2n=4k−2.
For ℓ=2 the omitted budget saves ℓ(q−1) from the nominal
7(k−1) budget; the Erdős–Gallai core bound is unchanged. This
gives Δ≥7(k−1)−(q−1)=5(k−1)+2.

The control enumerates every star/triangle-component multiset
through odd order thirteen and uses exact subset dynamic
programming for endpoint weights. It finds no failures at
odd orders seven through thirteen. At order five a single
K₂+K₃ complement template rules out the unrestricted
prescribed-endpoint statement, so the k≥5 hypothesis in the
two-deficit result is intentional.
