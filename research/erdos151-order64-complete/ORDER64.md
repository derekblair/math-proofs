# Completing the K4-free H(64)=13 case

For Erdős #151 let G be K4-free on 64 vertices with H(64)=13,
maximum degree at most 12, and no ambient-free 13-set. A set is
ambient-free if it contains no triangle and no ambient edge
lying in no triangle. The edge-minimal triangle-Ramsey core F
has support at least 21, active degree at least 8, and minimum
F-edge codegree at least two.

**Conclusion.** Every K4-free graph on 64 vertices with H(64)≤13
has an ambient-free set of size H(64). Thus n=64 is removed from
the possible exceptional orders in the H(n)=13 band. This uses
published computational Ramsey bounds, the pinned Palomar
reductions, and the companion #179 codegree papers. It does not
assert H(64)=13 as a known exact Ramsey fact. If H(64)≤12 the
already-completed band applies; for H(64)=13 prove fixed size
thirteen below.

The one-anchor cut rules out any F-edge of ambient codegree ≥5;
the two-anchor R48 transfer then rules out ambient codegree 4.
Seymour's inequality forces equality of all ambient and core
codegrees at three, handled by the companion cubic-link proof.

## Cut inequality at R56

Take an anchor b retaining an independent set J of nonlone
ambient neighbors, deleting b and all other neighbors. The
retained neighbors compatible with a core-free set lie in
R=V(G)∖D. If |D|≤7, the already established R57-active
residual lemma applies because |support F|≥21; this gives 12
and then 13 with b. Assume instead |D|=8, |R|=56, and G[R]
does not have ambient-free size twelve. Then Δ(G[R])≤11.
If it is not edge-colorable with no monochromatic triangle,
the pinned Palomar star-or-square four-anchor routine supplies
12 directly: delete at most 26, leaving at least 28 from
which it obtains 8. Hence assume there is a good edge 2-coloring.

Augment each color by all ambient lone edges of G restricted to R.
Each augmented graph is triangle-free and has no independent
set of size 12, so by Goedgebeur–Radziszowski Table 8 it has
at least 283 edges. Thus the combined degree sum is at least
1132. At a residual vertex x the combined degree is
d_{G[R]}(x)+ℓ_R(x) (ℓ_R counts ambient lone edges in R).
The generic upper bound is 22; for each active x it is 15.
More precisely if c_x=d_G(x,D), then
  d_{G[R]}(x)+ℓ_R(x) ≤ min(11,12−c_x)+4
                     = 15−max(0,c_x−1).
The equality is elementary since c_x≤12. In particular each
retained active with three erased neighbors saves two additional
units beyond the seven generic active units.

Write k for the number of residual core-active vertices and E for
the sum of max(0,c_x−1) over them. The two combined degree bounds
give 7k+E≤100, in particular k≤14. Each F-crossing has an active
endpoint in R, so the number c_F of crossings is at most k+E.

At least 21−k active vertices lie in D, contributing total F-degree
at least 8(21−k) there. Since b is adjacent to every other vertex
of D, the remaining seven induce a triangle-free graph. Mantel
gives e_F(D)≤e_G(D)≤7+floor(7²/4)=19. Combining
8(21−k)≤2e_F(D)+c_F, the crossing upper bound and 7k+E≤100 yields

    168 ≤ 8k + 38 + c_F ≤ 9k + 38 + E ≤ 2k + 138 ≤ 166,

a contradiction. This one-anchor conclusion does not require any
particular active vertex among the retained neighbors.

## Ambient codegree at least five

The ambient common neighborhood of any ambient edge is independent
and consists of nonlone neighbors of either endpoint. Retain any five
of them at one endpoint. The deletion costs at most eight, so the
previous argument applies, using R57 when the cost is seven or less.
In particular, there is no ambient edge of codegree five or more in
a remaining counterexample.

## Final transfer with Angeltveit's bound

Suppose some F-edge bv has ambient codegree exactly four. Use two anchors b,v, each retaining its other
anchor and an independent pair from its F-neighbors outside
the other anchor and their four ambient common neighbors.
Each such pool has at least 8−1−4=3 vertices; triangle-freeness
gives an independent pair. The four common neighbors are
erased by both blocks. Total deletion with both anchors is
at most 2+9+9−4=16. Each of the two retained pairs is disjoint
from the other anchor's neighborhood, so its members survive
the entire deletion. Select exactly 48 residual vertices
including some member x of the pair retained at b.

If these 48 vertices lack an ambient-free 11-set then their
induced Q has maximum degree at most ten (otherwise an open
neighborhood suffices). If Q has no good edge 2-coloring, the
pinned Palomar three-anchor degree-ten routine gives a
relative-Q free set of size 11: at most 19 deletions leave
at least 28 for eight more free vertices. Relative-Q freeness
implies ambient G freeness. Thus suppose Q is well colored.
Augment both colors with the ambient lone edges of G as above.
Each augmented triangle-free graph A has no independent 11.
In such a 48-vertex graph every vertex has degree at least
seven: if the degree is at most six, there are at least
48−1−6=41 nonneighbors other than the vertex, whose induced
triangle-free graph contains independent ten by Angeltveit's
published R(3,10)≤41. Adjoining the original vertex gives eleven.

At the chosen retained active x, the original anchor b plus
at least two F-common neighbors of the edge bx were erased
(they are G-neighbors of x and b, so cannot belong to the
independent retention at b). Thus d_Q(x)≤12−3=9. Because
x is F-active, it is incident to at most 12−8=4 ambient lone
edges even in G. The sum of its augmented degrees is therefore
at most 9+4=13, contradicting the lower bound 7+7=14.
We obtain eleven ambient-free residual vertices and glue both
anchors to get thirteen, completing the order 64 case.

## Branch coverage

If H(64)≤12 use corrected H12 band, including its repaired n53
case; if Δ(G)≥13 use a free open neighborhood at once. An
ambient good edge 2-coloring gives H(64) via a lone-augmented
triangle-free color. Otherwise pinned Bikov/Seymour gives an
edge-minimal triangle-Ramsey subgraph as assumed above. The
two transfers above exclude all F-edges of ambient codegree at least
four. Since F≤G, every F-codegree is then at most three. But
Seymour gives 3T(F)≥3e(F), which is the sum-of-core-codegrees
inequality, so equality at three holds on every F-edge, in F and G.
[Scope (1) of the companion cubic-core proof](../erdos151-h13-remaining/CUBIC64.md) settles just
that case, using the analytic cube/high-link star argument, and
the corrected Fano-inclusive local square checker for all-Wagner
links. Thus no other branch is omitted. No assertion is
made for n=61–63 when H(n)=13 or for instances H(n)>13.

## Sources and replay

[Palomar proof pin](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd)
for its K4-free core and four-anchor construction.
[Goedgebeur–Radziszowski, Table 8](https://arxiv.org/abs/1210.5826)
for e(3,12,56)≥283.
[Angeltveit, EJC 32(4), P4.30, 2025](https://doi.org/10.37236/12936)
for the decisive improvement R(3,10)≤41.
[Bikov–Nenov's support lower bound](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf).
Mantel's theorem is used for the seven-vertex link of the anchor; the earlier corrected #179 packages provide
[R57](../erdos151-corrected-finite-band/through65/PROOF.md) and the cubic-link case.

`lean Counts.lean | diff -u ORDER64.LEAN.log -` replays the nine
arithmetic lemmas (Lean 4.27.0). The companion `Residual48.lean` also checks the finite-set Ramsey step into minimum degree seven (using the published Ramsey property as a named premise), the deletion-set union bound, and both strict counting contradictions. The rest of the graph argument is in prose.
The full theorem uses the cited literature premises and companion proofs,
not an end-to-end Lean formalization.
