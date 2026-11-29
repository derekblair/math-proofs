# Eliminate every core edge of codegree at least five at order 64

Consider the K4-free H=13 case of Erdős #151 on 64 vertices. Use the
[pinned colorable split and anchor rules](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean).
If G has a vertex of degree at least thirteen, its open neighborhood
already contains an ambient-free thirteen-set. Otherwise take the
minimal triangle-Ramsey core F from the noncolorable branch.
Every active vertex has F-degree at least eight, every F-edge has
at least two F-common neighbors, and F has active support at least
twenty-one by [Bikov–Nenov](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf).

Suppose an F-edge bv has at least five F-common neighbors. Choose
five of them as a set X. The set X is G-independent by K4-freeness:
an edge between two choices, together with b and v, makes a K4.
Retain X at the single anchor b, deleting b and its other ambient
neighbors, at a cost of at most eight. If fewer than eight are
removed, enlarge the deletion arbitrarily to eight, still keeping
X. The residual R has size 56 and contains at least 13 F-active
vertices, including X. Every x in X loses b and all ambient common
neighbors of b,x, because the retained set X is independent. The
F-edge bx has at least two F-common neighbors, so each x in X loses
at least three ambient neighbors and has degree at most nine in R.

Suppose R has no ambient-free twelve-set. Then its induced graph Q
has maximum degree at most eleven (otherwise the open neighborhood
already suffices). If Q is not edge-2-colorable without a
monochromatic triangle, the pinned four-anchor case at ambient
degree at most eleven gives a relative free twelve on any order at
least 54, including R. Any set that is free relative to an induced
subgraph is ambient-free: every ambient maximal clique contained
in the restriction is still maximal there. Thus Q is colorable in
the remaining case.

Augment each of the two edge colors by every edge of Q lying in no
ambient-G triangle. Each resulting graph is triangle-free, and an
independent twelve-set in it would be ambient-free, since each
ambient triangle has each color and every ambient maximal edge is
included. By [Goedgebeur–Radziszowski, Table 8](https://arxiv.org/html/1210.5826#S7),
each color must have at least 283 edges: these are the
triangle-free 56-vertex graphs of independence number below 12.

At any vertex the sum of the two augmented degrees is its degree
in Q plus its residual ambient-lone degree. This is at most 22.
At an active vertex of the original F, the lone degree is at most
12−d_F, hence at most four, because no F-edge is ambient lone.
The combined degree at such a vertex is at most 15, and at the
five protected vertices X it is at most 13. The two total degree
sums are therefore bounded by

    56·22 − 13·7 − 5·2 = 1131.

But the cited edge count and the handshake lemma require the same
sum to be at least 4·283 = 1132. This strict one-unit contradiction
forces an ambient-free twelve-set on R, and the anchor b extends
it to thirteen: every possible retained neighbor of b lies in X,
where each anchor wing belongs to a triangle and no pair of X
is adjacent. Thus b creates no ambient maximal clique.

This rules out every F-codegree five or larger in a hypothetical
order-64 counterexample, without assuming the core has more than
21 active vertices or that ambient and core codegrees agree.
Combined with the separate minimum-codegree-three and no-middle
exclusions, a remaining order-64 core must contain all three of
the codegrees 2, 3, 4 and no others. It does not solve that
remaining case. Lean checks the strict aggregate contradiction
for the stated arithmetic hypotheses, not the graph reductions
or the imported Ramsey count.
