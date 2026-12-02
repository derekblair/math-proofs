# Signed-projective obstruction for two-defect dyadic-free graphs

**Proposition.** Let H be a connected simple graph with minimum degree at
least two, total degree deficit sum_v max(0,3-d_H(v)) at most 2, and no
4-cycle. Give every edge negative sign. There is no embedding of H in the
real projective plane in which an embedded cycle reverses local surface
orientation exactly when the cycle has odd length. In particular this
applies to every Erdős–Gyárfás two-pole with two exact degree-two ports
and all other vertices of degree at least three. This is a statement
about the signing, not a claim that the unsigned H is nonprojective.

**Proof.** Use the standard orientation double cover of the projective
plane by the sphere. The restriction of that cover to H is its canonical
bipartite double cover: its monodromy is the parity of the number of edges
in a closed walk. To see that the hypothesis for simple cycles suffices,
delete immediate reversals and split closed walks at repeated vertices;
both surface-orientation monodromy and length parity are additive under
these operations, with an immediate reversal contributing zero. Connected
graph double covers are determined by this closed-walk character: fix a
base-vertex lift, transport sheet labels along a spanning tree, and use
the tree path plus each nontree edge to determine its lift. Thus we can
write the vertices as (v,i), i in {0,1}, with lifted edges from (u,i) to
(v,1-i) for each edge uv.

The lifted graph is simple and bipartite, and C4-free. Indeed, a putative
lifted 4-cycle that projects to a nonsimple closed walk repeats opposite
base vertices; their sheets are equal as those positions are two steps
apart, repeating the same actual lifted vertex. Otherwise the projection
is a C4 in H. Vertex degrees are preserved; total deficit across the lift
is at most 4. Every component therefore has minimum degree at least two
and total deficit at most 4. The lifting of the embedding makes each
component spherical. Consider a component with n vertices and m edges.
Each facial boundary walk is nonbacktracking (at least two incident
edges at every vertex), hence contains a cycle and has length at least
six. Euler and twice counting facial boundaries give 2m <= 3n-6, but the
deficit bound gives 2m >= 3n-4. Contradiction.

**Scope.** This rules out exactly the projective-planar branch of an
orientation-compatible signed structural theorem, should its other
hypotheses hold. It does not give those hypotheses, eliminate balanced
small-separator summands containing one or both portals, or rule out
an ordinary vertex whose deletion balances H.
