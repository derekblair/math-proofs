# Global join structure of the remaining P1 components

Work in the third core under no original simple cycles of length
4, 8, 16, 32, or 64. Consider only P1 pentagons (four ordinary
vertices and one first-round mark), whether or not P0 is present.
No cleanliness of a P1 or of a surrounding ring is required.

In the P1-induced subgraph of the core dual, label an adjacency
edge *marked* when its two pentagons share an edge containing
their first-round mark. These marked edges connect only faces
with the same unique mark. At each primal mark the P1 sectors
form a clique of at most three dual vertices. Contract each
such clique to a block vertex, remove loops and parallel edges,
and call the resulting simple graph Q. Since Q is a minor of
the embedded dual, it is projective-planar.

## Exact induced-path restriction

On an induced path of r P1 faces, consecutive attachments give a
disk with simple boundary, of core size 2+3r. Nonconsecutive
faces are disjoint, since in a cubic polyhedral map any two
faces sharing a vertex share an edge. Let e count shared marked
edges along the path. The boundary carries r-e marks, because
each face has exactly one mark and all overlaps occur across
consecutive shared edges. No two consecutive shared edges are
marked (the middle face's single mark would be common to all
three faces, forcing a chord). Thus the original length
interval is [2+4r-e, 2+5r-2e]. The verifier exhausts all
0/1 adjacency words, requiring this for every subpath. The
counts at path sizes 1 through 5 are 1,2,2,1,0. The unique
allowed size-four word has marked middle edge, namely 010.

Suppose four distinct block vertices formed an induced path in
Q. Consider just the P1s belonging to these four blocks. Because
each block is connected, there is a path between some face in
the first block and some face in the last. Take a shortest
such path in this induced subgraph, minimizing over the endpoints.
It is an induced face path also in the full P1 graph (edges between
its vertices cannot be lost by the restriction). Since no
nonconsecutive blocks meet, it must visit all four blocks.
It cannot have five or more vertices. With exactly four it
uses only unmarked interblock edges, violating the unique
size-four word. Thus Q has no induced four-vertex path.

## Elementary join and projective bound

For clarity, a connected graph of at least two vertices with
no induced four-vertex path has a nontrivial join split into
two sides with all cross edges. Here is a direct proof. Pick
a vertex v. Its nonneighbors lie at distance two, because a
longer shortest path would contain an induced four-vertex path.
Let L be those nonneighbors and N its neighbors. If L is empty,
v gives the join split. Otherwise for a component C of the
graph on L, any u in N is adjacent to all or none of C: partial
adjacency along a crossing edge x-y in C gives the induced
path v-u-x-y after choosing x adjacent to u. The sets S(C)
of fully adjacent vertices in N are nonempty. Each vertex u
in S(C) is adjacent to each w in N outside S(C), since otherwise
x-u-v-w is induced. The sets S(C) are nested: if two were
incomparable, pick u, w in their two opposite differences
and take x, y in the corresponding distinct components of
L. Then x-u-w-y is an induced four-vertex path. Their nonempty
intersection is complete to every remaining vertex, yielding
the claimed split. This is the cograph join property.

A block of size one, two or three has respectively 5, 8 or 9
edges on the boundary of its primal union. At size two it is
two pentagons sharing one edge. At size three their three
pairwise shared edges are incident to the common mark, and
the union is a disk with nine boundary edges. Each distinct
neighbor block consumes at least one different boundary
edge. Thus Q has maximum degree at most nine.

In a join split of a Q component, with side sizes a,b, each
size is at most nine. Also Q contains an embedded K_{a,b}.
For a,b>=2, lift that bipartite graph to the sphere through
the orientation double cover. The lift is simple and bipartite
and has 2(a+b) vertices and 2ab edges. In any connected
component its minimum degree is at least two, so planar Euler
gives e<=2v-4 per component; summing gives ab<=2(a+b)-2
even if the lift is disconnected. (For a=1 the same lower
constraint is immediate.) Hence a,b cannot both be at least
four, or one at least five and the other at least three.
If both are at least three the total is at most seven; if
one is at most two the total is at most eleven. A singleton
component already meets the bound. Thus every P1 component
has at most eleven marked blocks and at most 33 P1 faces.

This is a global structural reduction in the P1-induced graph,
independent of dirty or overlapping annuli. It does not turn
those rings into clean ones, pay the component, or prove the
unrestricted Erdős--Gyárfás conjecture. The two finite
combinatorial checks replay with python3 check.py.
