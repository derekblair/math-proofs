# Odd-cycle witnesses restrict colors across a three-port cut

Let G be a smallest-order counterexample to the Erdős–Gyárfás
conjecture. Suppose a three-edge cut between A and B is a matching,
with ports labelled x,y,z. Assume all three port-pair path spectra
inside A are nonempty contiguous integer intervals with respective
minimum lengths m(x,y), m(x,z), m(y,z). Assume B is bipartite.

**Necessary condition.** In the graph on the three ports that joins
i,j when their B colors are equal exactly if m(i,j) is odd, no port
is isolated. More precisely, each port i can be paired with some
other port j for which B has a path of length
2^k - 1 - m(i,j), for some k at least 2.

### Proof

Each cut edge is triangle-free. A triangle crossing the cut would
need two cut edges with a common endpoint, which a matching forbids.
Contract one cut edge. Since it is triangle-free, the two endpoints
have no common neighbors; the contraction introduces no parallel
incidences at neighboring vertices and preserves minimum degree
at least three. A dyadic cycle in the smaller graph is guaranteed
by minimality. If it avoids the contraction or uses only one
original endpoint, it lifts unchanged to G, impossible. Otherwise
it lifts to a simple cycle of length 2^k+1 using the cut edge.
This is the particular case of Ducoffe–Dumitru's
[Lemma 2.1](https://arxiv.org/html/2609.28594#S2) used here.

That lifted cycle crosses exactly two cut edges, since the cut
has three edges and every crossing cycle uses a positive even
number. If its A path had length s>m(i,j), replace it by a path of
length s−1, available by contiguity. The replacement is simple
because the shores are disjoint and only the two cut edges join
the chosen internal paths. It gives the forbidden dyadic length
2^k. Therefore s=m(i,j), and the B path has length
2^k+1−2−m(i,j). In a bipartite graph that length is even exactly
when the endpoints have the same color. ∎

### Application to the cubic Halin shores

Use the [exact Halin port spectra](../erdos-gyarfas-halin-three-ports/PROOF.md)
from the preceding reduction. At shore order 3 the minima are
(1,1,1), and at order 15 they are (3,3,5). In either case every
pair requires equal colors. A nonmonochromatic three-port
coloring isolates its minority vertex, so all B ports must have
the same color.

At shore order 7 the minima are (2,2,3) in the xy,xz,yz order.
A monochromatic coloring isolates x. If x agrees with exactly
one of y,z, that agreeing port is isolated. Thus the only
possible pattern is x opposite to both y and z. This is necessary,
not sufficient. In that pattern x must have a witness involving at
least one of y,z; the lemma does not require both mixed links to
supply witnesses, since yz is compatible too.

The color restriction does not exclude all bipartite opposing
shores or prove the general conjecture. This extension is not
Lean-verified. The separate replay checks the finite color-pattern
classification.
