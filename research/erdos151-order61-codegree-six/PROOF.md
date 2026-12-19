# An ambient-codegree-six restriction at Erdős #151 order 61

Suppose G is K4-free, has order 61 and maximum degree≤12, and lacks
a 13-set containing neither an ambient triangle nor an ambient lone
edge. Let F be a minimal triangle-Ramsey core, with minimum active
degree eight and all F-edge codegrees at least two. Consider an F-edge
bv of ambient codegree six. Write
C_b=N_F(b)∩N_G(v), X_b=N_F(b)∖({v}∪N_G(v)), and similarly at v.
These sets concern the indicated F-edge, not every adjacent G-edge.

An anti-pair exists at either endpoint by the #179 anti-pair lemma.
The valid two-anchor cut costs at most d_G(b)+d_G(v)−6−4, retaining
two anti-neighbors on each side. If either ambient degree is ≤11,
the cost is at most 13; the #179 48-residual argument then supplies
an ambient-free 11-set, which extends by both anchors. The same
holds if one anti-pool contains an independent triple, retaining the
triple instead of a pair on that side. Thus d_G(b)=d_G(v)=12 and both
anti-pools have independence number exactly two.

For any allowable pair cut, the cost is at most 14, and we take 47
residual vertices keeping the four protected anti-neighbors. The
previous R47 tight-wing lemma applies unchanged: at any selected x at b,
its core degree f(x) and ambient wing codegree c_G(bx) obey
f(x)+c_G(bx)≤11. In brief, each lone-augmented color of Q has minimum
degree six by Angeltveit's R(3,10)≤41; a protected x loses b and all
its c_G(bx) common neighbors with b, and can have at most 12−f(x)
lone neighbors. A noncolorable Q is handled by the pinned Palomar
noncolorable H11 branch, as in the existing R47 lemma. These facts
are necessary because an 11-set in Q would extend by the two anchors.

If |X_b|=5, its ambient induced graph is a C5: every vertex's
neighborhood is independent and so has size at most two, and if
a vertex had degree at most one, its at least three nonneighbors
would contain a nonadjacent pair by triangle-freeness, giving an
independent triple with the vertex. Thus each x∈X_b is selectable
in an independent pair and spends two of its permitted at most
three ambient b-link neighbors on this C5. It has at most one
ambient b-link neighbor in C_b. On the other hand the vertices of
C_b are independent; each must have at least two F-link neighbors,
and exactly c_F(bv) of them are F-link-adjacent to v. Thus:

    2 |C_b| − c_F(bv) ≤ e_F(C_b,X_b) ≤ 5.

If f(b)=12, then |X_b|=5 and |C_b|=6, and c_F(bv)=6,
requiring at least six such edges. Thus no endpoint can have
f(b)=12. If f(b)=11 and |X_b|=5 then |C_b|=5 and the
display forces c_F(bv)=5 and equality: these five attachments
are a matching between C_b and X_b. Every x∈X_b therefore
has c_G(bx)=3 and f(x)=8, and equality of the R47 wing bound applies.
It forces such x to have ambient degree 12, exactly four lone
edges, and no ambient nonlone edge outside F incident with x.
In particular all five edges of the ambient anti-pool C5 belong to
F (they lie in triangles with b), as do the five marked
matching edges. The same applies swapping b,v.

Finally, if c_F(bv)=6, both endpoints have core degree≥10:
an anti-pair requires size at least two, and if it had exactly
two, that pair is independent and the core link at the endpoint
is bipartite, with parts C_b and {v}∪X_b. Any two-colored edges
in a bipartite link permit extending the rest of the graph's good
coloring, by assigning opposite star colors on its bipartition.
This would contradict F-minimality. Thus in the exact ambient/core
six branch both endpoint core degrees are 10 or 11.

In the exact-six branch with f(b)=11 there are four anti-neighbors
and six common vertices. The only triangle-free graphs on four
vertices with independence number two are 2K2, P4 and C4 (at least
two edges, and two edges must be disjoint; any three-edge alternative
to P4 is a claw or contains a triangle). Every anti vertex is
selectable, since no vertex can have three mutually nonadjacent
neighbors. Each selectable vertex can spend at most three ambient
link edges in total. Hence at least six required attachments to the
common set imply 12−2e_G(X_b)≥6, ruling out C4. For P4 there is
equality: the attachment capacities and counts are (2,1,1,2),
every common vertex attaches exactly once, and all four anti
vertices have ambient wing codegree 3 and core degree 8. Their
tight wing implications again force that every ambient nonlone
incident edge at them already belongs to F.

The statements above do not rule out all codegree-six edges and
do not establish the order-61 conjecture. They reuse validated
#179 R48/anti-pair mechanisms and the independent R47 wing result.
The new counting proof is local. Lean checks arithmetic only.

Public references: [Erdős #151](https://www.erdosproblems.com/151),
[Angeltveit Theorem 1](https://doi.org/10.37236/12936),
and [Palomar public benchmark](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-29-000001).
