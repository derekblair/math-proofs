# Two further core-codegree slices at n=64

Let G be K4-free on 64 vertices, Δ(G)≤12, and F an edge-minimal
subgraph not admitting a triangle-monochromatic-free edge 2-coloring.
The pinned Bikov/Seymour core lemmas give F-degree≥8 on its support,
F-codegree≥2 on its edges and T(F)≥e(F). The following conclusions
concern ambient-free 13-sets, not a complete theorem at n=64:

- If every F-edge has F-codegree at least three, there is an
  ambient-free 13-set.
- If every F-edge has F-codegree in {2,4}, there is an
  ambient-free 13-set.

The source for the core and anchor framework is
[Palomar 71e8ad9, Proofs/Twelve.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean).
The exact one/two-residual reductions are in this project's corrected
[H13≥65 proof](../erdos151-corrected-finite-band/through65/PROOF.md), with numerical inputs from [Goedgebeur–Radziszowski](https://arxiv.org/abs/1210.5826)
and [McKay–Zhang](https://doi.org/10.1002/jgt.3190160111).
The previous local square and high/cube star arguments are in
the companion [CUBIC64](../erdos151-h13-remaining/CUBIC64.md) and [SQUARE34](../erdos151-h13-remaining/SQUARE34.md). No discarded assertion
that a local Wagner square has only one cone is used.

## Common star bookkeeping

Take a G-independent 4-set J in the F-neighborhood of a center b.
Choose any three J vertices as leaves, reserving q in J as the
fourth. Retain J at b and b plus an independent r_x-subset among
F-neighbors of each leaf x outside {b} and N_G(b)∩N_G(x).
If d_x is the ambient codegree of bx, this candidate pool has size
at least 7−d_x. The total deletion, including four anchors, is
at most 4+(12−4)+sum_x(12−1−d_x−r_x) = 45−sum_x(d_x+r_x).
Here D≤29 follows if the total leaf score is at least 16.
The independent triple retention keeps all neighboring anchors,
and q survives because J is G-independent. Each kept edge is
in F and hence ambient nonlone.

The basic score lower bound is 4 for d=2 (independent pair among
at least 5); 5 at d=3 (independent pair among at least 4); 6 at d=4
(independent pair among at least 3), and also 6 at d=5 (singleton
from at least 2). At d≥6 simply taking no extra leaves suffices
for score at least six. All claims of independent pairs use
triangle-freeness of the relevant neighborhood.

If D≤29, the retained active q lies in a 35-vertex residual
containing ambient-free nine by the corrected H13 proof, giving
4+9. If D≤30 and some retained active loses at least five ambient
neighbors through the deletion, use the 34-residual lemma in
SQUARE34.md to get the same conclusion; its proof actually bounds
all ambient neighbors across the cut by at most 4, not just F edges.
A residual of either size can always be restricted to exactly that
size while retaining the designated active q.

## Minimum F-codegree≥3, one edge of F-codegree≥4

Take such an edge bv. Its F-common neighborhood X has ≥4 vertices
and is G-independent (otherwise the adjacent pair and b,v would
give a K4). In F-link N_F(v), any x∈X has at least three neighbors,
one b. Its other neighbors in this link are outside X by independence.
If these non-b sets were pairwise disjoint for four selected x,
the link would contain at least 1+4+4*2=13 vertices, contrary to Δ≤12.
Thus two selected a,q share an additional neighbor z in the F-link
of v. This z is outside N_F(b), since otherwise it too is in X,
contrary to its F-adjacencies to a,q.

Choose those four as J, reserve q, and make a a leaf. At each
leaf use the score d+r≥5, specifically r=max(0,5−d). At a it is
possible to avoid z: when d=3 at least 4 candidates leave an
independent pair after excluding z; at d=4 at least 3 candidates
leave a singleton; for d≥5 retain only b. Hence D≤30. The vertex
z is erased at a or, if already adjacent to b in G, centrally.
It is distinct from b and all original F-common neighbors of bq.
The surviving q loses b, at least three original F-common
neighbors of bq, and z. The 34-residual criterion applies.

## All F-codegrees exactly three, unrestricted ambient codegree

Every F-link is cubic. If an extra ambient edge uv appears within
the F-neighborhood of b, the ambient induced link's neighbors of u
contain at least its three F-link neighbors and v. They are
G-independent by K4-freeness; take four of them as J including v.
Then d_G(b,v)≥4: u is a fourth ambient common neighbor, distinct
from the three F ones. Make v a leaf, with any other two leaves.
Their scores are ≥6,≥5,≥5, hence D≤29.

We can therefore assume that the ambient graph induced on each
F-neighborhood equals the F-link there. The high/cube-link star
argument of CUBIC64.md uses only this induced equality to choose
the independent J, not equality of ambient and F codegrees.
Its deletion move explicitly handles any ambient wing codegree
≥3. Thus all non-Wagner links resolve by that argument. If all
F-links are Wagner, use scope (2) of CUBIC64.md, including the
excess-cone incidence accounting when an ambient edge codegree
exceeds three, and the exact local square routine otherwise.
Hence the whole exact-F-codegree-three regime is covered without
any ambient equality or F-regularity premise.

## F-codegrees in {2,4}

Call codegree-4 F-edges high and codegree-2 edges low. At any root b
of an F-link, mark a link vertex x high iff bx is high. If some
high vertex v had two high neighbors x,y within that F-link, then
the four common F-neighbors of bv are a G-independent J of size four.
Include x,y among the three leaves; their scores are ≥6 each.
The third leaf has score ≥4. This yields D≤29.

Otherwise, at every root b, high vertices induce a matching plus
isolates. Each high vertex has four F-link neighbors, at least three
low; each low vertex has just two F-link neighbors. Counting high-low
edges gives 3H_b≤2L_b in every link. Summing counts every high/low
F-edge twice, so 3H≤2L globally. But Seymour gives
2L+4H≥3(L+H), i.e. H≥L. Therefore L=H=0, contradicting nonempty F.
This completes the {2,4} regime.

The general mixed case, including simultaneous F-codegrees 2,3,4,
is not claimed. No new end-to-end Lean verification is claimed.
