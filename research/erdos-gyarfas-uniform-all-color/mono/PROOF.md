# Monochromatic contact cuts: bare cutoff nine or six

Every finite connected simple cubic graph with a polyhedral
cellular embedding in the projective plane whose second
quotient has at most nine bare vertices has a simple
cycle of length 4, 8, 16, or 32. When the connected closed
surface has Euler characteristic zero (torus or Klein
bottle), the same conclusion holds with at most six bare
vertices. There is no original order, face cap or edge-width
restriction. Bare vertices are the unmarked vertices of
the first quotient outside its facial triangles, as in
[the two-contraction proof](../uniform/CONTRACTION.md).

Assume all four target lengths absent. The [prior exact
pilot](../pilot/PROOF.md) excludes projective b≤8 and χ=0,b≤5.
The [cap-free density bound](../uniform/PROOF.md) gives
\[
 N=|V(G_2)|\le(309197/78681)b-(311090/26227)\chi .
\]
The second quotient is simple cubic, and its simple dual
has \(F=N/2+\chi\) vertices and \(3N/2\) edges. Thus the
remaining finite candidate orders are 10,12,…,22 for
projective b=9, and 14,16,…,22 for χ=0,b=6.
For the projective b=9 case, also use the [pinned nine-unmarked
theorem](https://github.com/derekblair/math-proofs/blob/f453b4c16a165b11315dac8cda86b4c8ce25bb0c/research/erdos-gyarfas-projective-nine-unmarked-complete/README.md):
\(u=b+T\ge10\), so the first quotient has T≥1 and
the total S incidence is at least three. Do not impose
this cut for χ=0.

Keep the integer model and cuts of the prior pilot.
Here are two further necessary conditions.

## Monochromatic contact demand

Choose a color i among U, M, and S. Restrict the
[face-pair compatibility test](../uniform/PROOF.md) to the
shared edge having two endpoints of color i.
The endpoint count and long-flag updates remain
the same, with shared S endpoints only when i=S.
Two states incompatible under this test cannot touch
along a color-i monochromatic edge (though they may
meet along other types).

Each d-face with c_i color-i vertices needs at least
\(2c_i-d\) color-i edges on its boundary, because the
\(2c_i\) endpoint incidences give at most one per other
edge and two per monochromatic edge. At most \(c_i-1\)
such edges exist when another color is present (at
least one block of color-i vertices lacks its last
edge), and at most d if all vertices have color i.

Among the states with positive color-i demand and
degree at most eight, form families pairwise
incompatible on an i-monochromatic edge, including
self-incompatibility. For any such family, no counted
color-i edge can be internal to it. Therefore its
demand (sum of the minimums times face counts) must
be met by compatible outside face states, with
each state having the above maximum. Allow all such
compatible supplies regardless of realizability.
The script uses all maximal families, although any
subcollection would give valid inequalities.
Unlike the earlier whole-boundary family cuts, this
argument does *not* say these faces are disjoint on
vertices or on nonmonochromatic edges.

## Bare vertices on second-core triangles

Let τ count facial triangles in the second quotient.
Under the cycle exclusions their only state is U S²
with both S corners long, as follows from the finite
triangle interval test and the absence of unchanged
triangular faces. They are disjoint: at a shared
vertex they would have a shared edge, which must
contain S, and both old corners at that S cannot
be long. Each of their τ bare vertices lies on no
S-free face: all three sectors there use one of the
two U–S edges of its triangle. Hence
\[
 \sum_{\{f:s_f=0\}}u_f x_f+3\tau\le3b.
\]
This explicitly links the bare-triangle constraint
to long faces as well as small ones.

## Exact finite exclusion

The resulting twelve fixed-order integer systems
are all excluded by 237 exact Farkas leaves. Leaves
combine row multipliers into nonnegative coefficients
and a strictly negative right-hand side; branches
split a single integer variable into complementary
integer intervals. This is the same verifier protocol
as in FUSED.md. It does not require a numerical solver,
any map census, or a database during replay.

Run \`python3 verify.py\`. Topology is written, not
Lean-formalized. The unrestricted conjecture remains open.
