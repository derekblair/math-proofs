# R54 anchor recovery at support 27 for every even surplus

Let G be K4-free on 62 vertices, of maximum degree at most 12, and
suppose there is no 13-set containing neither an ambient triangle nor an
ambient-lone edge. Let F be an edge-minimal triangle-Ramsey core with
active support S of size 27, minimum active degree at least eight, and
every F-edge in at least two F-triangles. Write A for the even
degree surplus over eight on the active support. In this branch the
nonisolated part of every ambient link has independence and maximum
degree at most four, and a degree-at-most-eleven vertex has no four
independent nonlone neighbors. This is an anchor reduction, not a
support-27 exclusion.

Use the inherited [R54 marking and penalty inequalities](../erdos151-r54-anchor-below-support29/PROOF.md).
For any anchor b and independent nonlone wings J for which the deletion
D={b} union (N_G(b) minus J) costs at most eight, the old proof pads
with inactive non-wings to size eight. Put p=|D∩S| and k=27−p.
For active b there are at least j=9−p protected active wings; for
inactive b use j=0. If M bounds the F-edges with both ends deleted,
use H0=max(0,2j,8p−k+A−2M). A contradiction follows from
`27k+9H0+3j > 32 floor((1188−7k−H0)/2)−16092`.
The usual Mantel bounds are M=p−1+floor((p−1)^2/4) for active b and
M=floor(p^2/4) for inactive b. The resulting calculation works for
every A≥0 and every p except possibly p=8 at an active anchor.
The strict inequality becomes only easier as A or H0 increases.

When p=8 the original deletion already has size eight, so all seven
erased neighbors U are active and no padding occurred. By Mantel,
F[U] has at most 12 edges, while there are at most seven F-spokes to U.
Equality e(F[D])=19 forces F[U]=K3,4. In fact whenever F[U]=K3,4, the
ambient link on U∪J is bipartite: U is complete bipartite and
triangle-free, each wing in J meets at most one of its parts (else
there is a K4 with b), and J is independent. Thus the F-link at b is
bipartite. This contradicts minimality: color F−b well, and give
opposite spoke colors to the two parts to extend all precolored
link edges. Consequently M=18 suffices, yielding H0≥11 already at
A=2 and therefore at every positive even A.

It remains A=0, when all active F-degrees are eight. If e(F[D])=18,
either F[U] has 12 edges and only six erased F-spokes, already ruled
out by the preceding complete-bipartite case, or it has 11 edges and
all seven erased F-spokes. Any triangle-free seven-vertex graph with
11 edges is bipartite: a shortest odd cycle of length five is chordless
and the two exterior vertices can each meet at most two cycle vertices,
giving at most 5+4+1=10 edges; a shortest odd cycle of length seven
uses all vertices and has no chord, giving just seven. A bipartite
seven-vertex graph with 11 edges must be K3,4 with one cross edge uv
missing, since every other shore size permits at most ten edges.
Exactly one retained wing w is an F-neighbor of b, since seven of its
eight F-spokes are erased. If w has neighbors only in one part of
F[U], the F-link is again bipartite. If it meets both parts, its
F-neighbors in U are precisely u and v: any other cross pair is an
F-edge, hence gives a K4 in G with b and w. For any precoloring of the
11 edges of F[U] and the two edges wu,wv, color U's spokes by opposite
colors on its two shores. Of the two global orientations at most one
agrees with both precolored wing edges. Choose the other. Each wing
edge only rules out its own color for the new w-spoke if the
corresponding spoke at u or v already has that color, so at most one
w-spoke color is forbidden. This extends the coloring, contradicting
minimality. Thus M=17 suffices at A=0, again giving H0≥11. The
strict margin at the amended p=8 row is 3 in both checked cases.

The successful R54 cut applies to every five independent nonlone wings
(since d_G≤12), and every four such wings when d_G≤11. The ambient link
is triangle-free, so its nonisolated maximum degree is at most its
independence number, now at most four. The inherited deletion input,
scalar inequalities, and extension by b are unchanged. This proof
does not exclude any degree roster by itself and is not in Lean.

Run `bash replay.sh` for independent literal enumeration of the 420
and 35 labeled dense triangle-free links on seven slots, comparison
of spoke extensions on all 8,192 mixed-wing precolorings, and the
exact scalar inequalities at A=0 and A=2.
