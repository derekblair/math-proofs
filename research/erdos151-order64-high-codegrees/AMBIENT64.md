# Ambient one-anchor restrictions at order 64

Assume G is K4-free on 64 vertices and H(64)=13, with no
ambient-free 13-set. Then Δ(G)≤12, and G must have an edge-minimal
triangle-Ramsey core F, by the pinned Palomar colorable reduction.
Write P(b) for the ambient neighbors x such that bx belongs to a
triangle of G. The corrected H13≥65 57-residual lemma implies:

- Every vertex b has ambient degree d_G(b)≥7 and
  α(G[P(b)]) ≤ d_G(b)−7.
- Every ambient edge uv, not just each F-edge, has ambient
  codegree at most min(d_G(u),d_G(v))−7, in particular at most 5.
- Every F-active vertex has ambient degree≥10. If some F-active
  b has ambient degree10, then d_F(b)=|P(b)|=8; its other two
  incident G-edges are lone. Every F-neighbor x of b has ambient
  degree12, F-degree≤9, and F-degree8 whenever the ambient
  codegree of bx is three.

Proof: any G-independent set J⊆P(b) can be retained at a single
anchor b, deleting b and all other ambient neighbors, at cost
1+d_G(b)−|J|. If this cost is ≤7, at least 57 residual vertices
remain including an F-active vertex (the support has ≥21 vertices
by Bikov–Nenov); restrict to 57 including such a vertex, use the
corrected residual lemma for 12, and glue b. Taking empty J proves
minimum degree seven, and arbitrary maximum J gives the
independence cap. For an ambient edge uv, its entire ambient
common neighborhood is an independent subset of P(u) and P(v):
K4-freeness gives independence and uv supplies the triangle
on each incident wing to that common set. This proves the
ambient codegree cap.

Every active b has at least eight vertices in P(b), and its
triangle-free induced neighborhood has independence at least
three, so d_G(b)≥10. In the case d_G(b)=10, the independence cap
is at most three, and R(3,4)=9 shows that P(b) consists of exactly
eight F-neighbors. Its induced triangle-free graph has maximum
degree at most three, since a four-neighborhood there would
be independent. Thus any of its vertices x extends to an
independent triple J in P(b): at least four vertices lie outside
the closed neighborhood of x, so two of them are independent.
Retain such J at b at cost 8, leaving 56 vertices containing x.
The 56-residual argument in DEGREE5_64.md forces
  1+c_G(b,x) ≤ 2d_G(x)−d_F(x)−12.
Here all ambient common neighbors of b,x are erased since J
is independent. As x is F-active, d_F(x)≥8 and c_G(b,x)≥2.
It follows that d_G(x)=12, d_F(x)≤9, and if c_G(b,x)=3
then d_F(x)=8, as claimed.

All notation matches DEGREE5_64.md. This is a graph-level
paper proof reusing the residual facts, not an end-to-end
Lean theorem. The same arithmetic crossing step is compiled
in that supplement's DegreeFive.lean.

## Score criterion for ambient degrees eleven and twelve

For an F-neighbor x of b, put d=d_G(b), p=|P(b)| and c=c_G(b,x).
Every common neighbor of b,x lies in P(b), so the triangle-free
graph induced by P(b) outside the closed link neighborhood of x
has exactly p−1−c vertices. If

    p−1−c ≥ R(3,d−8),

take an independent d−8 among them and add x. Retaining this
independent set of d−7 costs exactly eight, so the same 56-residual
bound forces d_G(x)=12 and d_F(x)≤9 (and d_F(x)=8 if c=3).
In particular, if b is active of ambient degree eleven and has
no lone incident edges, every F-neighbor meets the sufficient
condition: p=11, c≤4, and R(3,3)=6. If b is active of ambient
degree twelve with no lone incident edges, every F-neighbor
on an edge of ambient codegree two meets it as well: p=12,
c=2, and R(3,4)=9. This is a necessary local condition in the
remaining case, not a contradiction for all such configurations.
