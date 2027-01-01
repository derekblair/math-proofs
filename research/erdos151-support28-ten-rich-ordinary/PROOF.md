# The surplus-ten ordinary high vertices have private inactive neighbors

Use the [order-62 support-28 hypotheses and atlas](../erdos151-order62-support28-surplus-bound/PROOF.md). Take the active \(F\)-degree surplus to be \(A=10\). An ordinary active vertex \(b\) has degree eight in \(F\); call it rich here if some \(F\)-edge at \(b\) has four common \(F\)-neighbors. Such a vertex has exactly eight active neighbors and four inactive lone neighbors in \(G\). Each of those four inactive neighbors has no other active neighbor. Thus there are at most eight rich ordinary vertices. Every private inactive neighbor also has at most eight nonlone neighbors, and no ambient codegree-four edge incident to it.

More precisely, if \(b\) is rich, every active vertex has ambient degree 12 except possibly the two high neighbors of \(b\). Among the eight active neighbors of \(b\), the only ones that can have a non-\(F\) edge to any other active vertex are the two common low neighbors of the high pair in the link at \(b\).

## Exact rich charts and tight cuts

Run the same local atlas at the actual value \(\Delta=10\) for ordinary degree eight. The independent direct and subcube precoloring checks give the same three rich placements. In all three, the entire nonisolated ambient link equals the \(F\)-link on the eight active neighbors, and its other ambient positions are inactive and isolated in the link. The four \(F\)-triangles at a high edge give four independent nonlone wings. Once the anchor degree is at most 11 this is ruled out by the [R54 cut](../erdos151-r54-anchor-below-support29/PROOF.md); hence \(d_G(b)=12\). All four inactive neighbors therefore exist and are joined to \(b\) by ambient lone edges.

For a legal independent four-set \(J\) of active wings delete \(b\), the four \(F\)-neighbors outside \(J\), and its four inactive lone neighbors. Let \(U=N_F(b)\setminus J\) and let \(e\) be the number of link edges inside \(U\). This leaves 53 vertices and 23 active marks. The arithmetic lower bound for the total mark deficit is \(H_0=19-2e\) by the exact active cut count. A tight choice here means that raising the lower bound \(H_0\) by one would trigger the R53 contradiction (using the same designated wing bounds and bonuses). The independent cut scan finds four, two and two tight choices in the three charts. Their union is exactly the six nonhigh slots in each chart; their intersection is exactly the two common low slots. In particular both high slots are deleted by every tight choice.

## Any extra incidence kills a tight cut

If a retained active \(u\) loses \(x_F\) incident \(F\)-edges and \(x_{NF}\) incident non-\(F\) edges, and \(l_Q(u)\) is its retained ambient-lone degree, then
\[
d_Q(u)+l_Q(u)\le 2d_G(u)-d_F(u)-x_F-2x_{NF}.
\]
Indeed \(d_Q\le d_G-x_F-x_{NF}\) and all retained lone edges are among the \(d_G-d_F-x_{NF}\) retained edges not in \(F\). This improves the ordinary lower bound on the total mark deficit by at least two for an additional lost non-\(F\) incidence, or for a retained active vertex of degree at most 11. Thus neither can occur in any tight cut.

An inactive lone neighbor of \(b\) has no neighbor in \(N_G(b)\) (otherwise its edge to \(b\) lies in a triangle). If it had another active neighbor outside that neighborhood, that vertex would survive every tight cut and lose a non-\(F\) edge. This is impossible. The four inactive neighbors are therefore private to \(b\); the sets for distinct rich vertices are disjoint. Their total fits among the 34 inactive vertices, giving the bound eight.

For such an inactive private vertex \(x\), any legal four-wing anchor cut erases at most one active vertex, since \(b\) is its only active neighbor. If needed, pad the deletion to nine using inactive non-wings. A 53-vertex residual with 27 active marks is already excluded by the inherited R53 inequalities: the upper penalty at \(H=0\) is \(33\cdot488-15794=310\), below \(17\cdot27=459\). Thus \(x\)'s nonisolated link has independence at most three. Its nonlone degree is at most eight by \(R(3,4)=9\), and the maximum link degree is at most three since link neighborhoods are independent. This proves the claimed codegree restriction.

Every active vertex outside \(N_G[b]\) survives all tight cuts. Each nonhigh slot survives at least one, and \(b\) itself has degree 12. Their ambient degrees must therefore be 12. Finally, every slot outside the intersection of the tight choices is erased by at least one tight cut. It cannot have a non-\(F\) edge to any active vertex outside \(N_G[b]\), since that edge would be lost at a retained active vertex. Within \(N_G[b]\) the exact link already lists all its edges to active vertices. Thus the only neighbors of \(b\) that can have any non-\(F\) edge to another active vertex are the two common low slots.

Run bash replay.sh. This is a structural reduction of the remaining surplus-ten case, not a complete support-28 exclusion, not Lean verification, and not a solution of Erdős #151.
