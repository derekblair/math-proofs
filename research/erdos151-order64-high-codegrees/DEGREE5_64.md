# High-codegree restrictions at the unresolved order 64

Under the assumptions of CODEGREES64.md, suppose a K4-free ambient
64-vertex graph G, Δ(G)≤12, has no ambient-free 13-set and F is its
edge-minimal triangle-Ramsey core. Then every F-codegree is 2, 3,
4, or 5, and all three of the categories low (2), middle (3),
and high (4 or 5) occur. Quantitatively, if L,M,H4,H5 count F-edges
of those types, then
  L ≤ H4+2H5,
  3H4+5H5 ≤ 2L+3M,
  H4+H5 ≤ 3M.
In particular every no-codegree-3 core is resolved at order 64.

## Large common neighborhoods

If an F-edge bv has at least six F-common neighbors, keep any
six of them as its independent retention at the anchor b: all
are F-neighbors, and G-independence follows from K4-freeness with
b,v. Delete b and the rest of its ambient neighbors, at cost
≤1+12−6=7. There are ≥57 residual vertices and at least one active
vertex (|support F|≥21 by Bikov–Nenov). Pick 57 including an active,
use the corrected H13 first residual lemma to get free12, and
glue b. This rules out codegree≥6.

Now let c_F(bv)=5 and X be its five F-common neighbors.
If either endpoint has ambient degree≤11, keeping the five at
that endpoint costs at most seven and solves. Thus both
endpoints have ambient degree12. Keep X at b; deletion costs
eight and leaves 56, with every x∈X retained. If there were no
ambient-free 12-set on that residual, it must be edge-2-colorable
after the standard Palomar Δ≤11 residual case (if Δ≥12 its
open neighborhood solves; if no good coloring, Palomar's
four anchors leave ≥28 for a free12). Both augmented colors
then have minimum degree≥56−R(3,11)≥6. For a residual active
x, writing d_G,d_F for its ambient and F degrees and ℓ for its
residual ambient lone degree, this yields
  d_D(x) ≤ d_G(x)+ℓ−12 ≤ 2d_G(x)−d_F(x)−12.
But x loses the anchor b and all its d_G(b,x) ambient common
neighbors with b, since the retained set X is independent.
Thus 1+d_G(b,x) ≤ 2d_G(x)−d_F(x)−12. In particular
d_G(x)=12 (if ≤11, RHS≤2, whereas c_F(b,x)≥2),
d_G(b,x)≤3, and d_F(x)≤9; if d_G(b,x)=3 then d_F(x)=8.
These conclusions also hold with b,v exchanged. This excludes
a codegree-five marked vertex meeting any high marked vertex
in a core link, and gives stronger geometric restrictions.

## The weighted core count

In an F-link rooted at b, mark a link vertex x according to the
F-codegree of bx, which is its degree in that link.
A degree-four marked vertex v cannot meet two high marked
neighbors: otherwise J=N_F(b)∩N_F(v) is G-independent of size
four, and choosing those two neighbors as leaves plus any third
gives total leaf score≥6+6+4=16. The common star bookkeeping
leaves an active 35-residual, so solves. Every degree-four
marked vertex thus has at least three low or middle neighbors,
and every degree-five one has five low or middle neighbors.
The degree-two and degree-three marked vertices can account for
at most two or three such edges respectively. Summing link
inequalities over all active roots counts every F-edge-mark
twice, hence 3H4+5H5≤2L+3M. Seymour's T(F)≥e(F) means
2L+3M+4H4+5H5≥3(L+M+H4+H5), giving L≤H4+2H5.
Together they yield H4+H5≤3M. If M=0, first H4=H5=0 and
then L=0, impossible. The complete min-F-codegree≥3 result
forces L>0; Seymour then forces a high edge too.

Literature and source definitions: [pinned Palomar 71e8ad9](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean),
[Bikov–Nenov support bound](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf),
[Goedgebeur–Radziszowski R(3,11)≤50](https://arxiv.org/abs/1210.5826).
This is a paper-proof supplement to the corrected H13≥65 and
order64 bundles, not an end-to-end Lean formalization.
