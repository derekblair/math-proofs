# Prescribed-endpoint paths in dense complement covers

This paper result improves the large-degree bound on a structural branch
that contains the standard bipartite obstruction to a weighted Hamilton
cycle. The ambient graph is still only assumed to forbid C₂ₖ. The extra
hypotheses concern the complement of the heavy core, not the host as
a whole. No new unconditional cutoff or Lean verification is claimed.

## Exact paths with both endpoints specified

In a complete graph with weights 1 and 2, partition the q vertices into
S of size s≥1 and L of size b. Suppose all edges inside L have weight
1. Each vertex of S has at most d weight-1 neighbors in L. Assume
b≥s+5 and b−2d≥s+3. Then any two distinct prescribed vertices are
the endpoints of a simple path of weight q+2s−3.

For every adjacent pair in an ordering of S, a vertex of L with
weight 2 to both is available in a set of size at least b−2d. The
same lower bound applies to the candidates for a vertex required
to have weight 2 to just one specified S vertex. The following choices
are greedy: before each choice, fewer than s+3 vertices of L are
forbidden by previous choices and prescribed endpoints.

1. **Two endpoints in L.** Order S arbitrarily and put one L vertex
   before and after the ordered S block and one in every gap.
   This uses s+1 chosen vertices of L, none a prescribed endpoint.
   All 2s transitions involving S have weight 2. Attach the
   prescribed endpoints on the outside via weight-1 edges.
   Omit any two remaining L vertices and insert the rest into
   the L–L edge at the first endpoint. Exactly q−2 vertices
   and 2s doubled steps are used.
2. **One endpoint in S.** Start the S order at that endpoint, put
   an L vertex between consecutive S vertices, and choose an L
   vertex after the last S vertex, distinct from the prescribed L
   endpoint. This gives 2s−1 doubled steps. Attach the L endpoint
   with a weight-1 edge. Omit one remaining L vertex and insert
   the others into that weight-1 edge. The path uses q−1 vertices.
3. **Two endpoints in S.** They are the first and last S vertices
   (so s≥2). For one gap choose two L vertices: the first has weight
   2 to its preceding S vertex, the second weight 2 to its following S
   vertex. Choose one common weight-2 L vertex in each remaining
   gap. Insert all unused L vertices between the two consecutive L
   vertices in the special gap. All q vertices are used, with exactly
   2s−2 doubled steps.

In every row, weight is the vertex count minus one plus the doubled
step count. No step uses the weights inside S.

## Implication for strong-clique extremality

Use n=2k−1, a maximum matching of selected edges, and the heavy roots P
of the [sharp upper bound](COUPLED-CUTOFF.md). Their matched mates
form Y, and the deficit is ℓ=n−q. For ℓ=2s≥2 the prescribed weight
above is n−3=2k−4. If the complement of the heavy core has a vertex cover
S of size s and satisfies the two inequalities above (L=P−S), any
light endpoint with contacts to two distinct mates in Y would close
a C₂ₖ. Lift the exact path between their two roots with distinct free
neighbors, then use the four return edges through the two mates and
the light endpoint. All return vertices are distinct and outside the
core and free set. The original heavy-root supply is at least k per
doubled step, and the target weight needs fewer than k such steps.

Hence every light endpoint has at most one selected contact to Y.
A light pair with an outside edge has at most n−2 outside edges
and no contact to Y from the opposite endpoint by five-edge
augmentation. Without outside edges it has at most two mate
contacts. Either way the coupled cost is at most n−1, down from
2q+ℓ−2. Padding t≤ℓ light pairs and using binom(2ℓ,2) for the
internal edges bounds the omitted budget by ℓ(n+2ℓ−2). This saves
ℓ(q−1) relative to the nominal budget ℓ(2n−1+ℓ−2).
For q>k the original density deficit is at most ℓ(n+2q−1)/2.
Combining these yields the sharp upper at Δ≥5(k−1)+ℓ on this branch.

## A square-root gain without the dense-neighborhood hypothesis

Suppose k≥17, q>k, and ℓ=2s≥2. If the complement on the heavy
roots has a vertex cover of size at most s, then the sharp bound
holds for this branch whenever

    Δ ≥ 7(k−1) − floor(sqrt(k−1)/2).

Extend the cover to size s. Let K=k−1 and r=floor(sqrt K), so r≥4.
The goal is a saving of ℓ floor(r/2) against the nominal 7Kℓ
budget (floor(r/2)=floor(sqrt K/2)).

If ℓ≥2r, the original large-pair refinement suffices. Write a
for the number of large pairs and x=ℓ−a. Since q≥2, its saving
is at least x(ℓ−2)+binom(a,2)=binom(ℓ,2)+x(x−3)/2, at least
binom(ℓ,2)−1. For ℓ≥2r this is at least ℓ(r−1).

Otherwise ℓ≤2r−2, so b−s=n−2ℓ≥2r²−4r+5≥5. If the dense
case applies, the savings ℓ(q−1) suffice. If it fails, a vertex
of S has d>(b−s−3)/2, hence d≥K−ℓ weight-1 neighbors in L.
The missing-edge graph then has at most s b+binom(s,2)−d edges.
Its shortfall from the original bound s q is at least
s(s+1)/2+d. For ℓ≥6, s(s+1)/2≥ℓ and the saving is at least
K≥r²>ℓ r/2. For ℓ=2,4 the saving is at least K−1≥4 floor(r/2).
In either case the density gain alone suffices.

The branch includes complements K_(s,q−s), which cannot use an odd
number of doubled edges on a weighted Hamilton cycle. The exact
prescribed-endpoint path bypasses that parity issue by varying how
many L vertices are omitted. It does not cover all nearly
Erdős–Gallai-tight complements: a next step is to handle residual
edges outside the cover, and the disconnected union of large cliques.
Related primary work on long-path stability is [Füredi–Kostochka–
Verstraëte](https://arxiv.org/abs/1507.05338) and [Füredi–Kostochka–
Luo–Verstraëte](https://arxiv.org/abs/1704.02866); no stability theorem
from those papers is used as a premise here.
