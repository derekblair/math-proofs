# Exact extension bounds for a complete bipartite strong-clique core

Let $k\ge4$ and $\Delta\ge k+1$. In a finite simple $C_{2k}$-free
host $G$ of degree at most $\Delta$, suppose the selected strong
clique $H$ contains every edge of a $K_{\Delta,k-1}$.
Write $B$ for the side of size $\Delta$, $A$ for the other side,
and $r=\Delta-k+1$. The exact maximum size of $H$ under this
hypothesis is
$$
(k-1)\Delta + 2r - \mathbf{1}_{\Delta\ge2k-2}.
$$
For $C_{10}$ this gives 28, 34, 39 and 45 at caps 6, 7, 8 and 9.
This is a paper proof conditioned on the **whole selected core**,
not a general upper bound for those caps and not a Lean theorem.

## Structural restrictions

Every vertex of $A$ has all its degree slots occupied by the core.
An outside vertex with two neighbors in $B$ would close a core path
of length $2k-2$ to a forbidden cycle. Hence any edge between two
outside vertices can have at most two contacts into $B$ through its
endpoints and no contact into $A$. It cannot be a selected edge
strong to every core edge. The only extra selected edges are inside
$B$ and spokes from $B$ to outside vertices.

There is at most one ambient edge inside $B$. Two incident edges
form a two-edge path that closes through the core via a length
$2k-2$ path avoiding its middle vertex. This is possible because
$\Delta\ge k+1$. Two disjoint edges can be joined by internally
disjoint core paths of lengths 2 and $2k-4$, using exactly
$k-1$ vertices of $A$ and $k+1$ of $B$ in total.

At most two vertices of $B$ own selected spokes. If three owners
$x,y,z$ have outside endpoints $a,b,c$, those endpoints are
distinct, each with only its own core contact. Strength gives
$xy$ or $ab$, and $yz$ or $bc$. With neither inside
edge, the path $x,a,b,c,z$ has length four. With one inside edge,
concatenate that edge and the other pair's three-edge outside
path, also giving length four. There cannot be two inside edges.
An alternating return path of length $2k-4$ can avoid the
interior vertices already used. This closes a $2k$-cycle.

## Counting and attainment

If the single ambient inside edge exists and there are two spoke
owners, it joins them. Otherwise their spokes force a three-edge
outside path between them. If the inside edge shares an endpoint
with this path, their four-edge concatenation closes via a core
path of length $2k-4$ avoiding the middle owner. If the two are
disjoint, core paths of lengths 2 and $2k-6$ join opposite ends,
using $k-2$ vertices of $A$ and $k$ of $B$ altogether.
Both give forbidden cycles. Each of the two allowed owners can
then have only $r-1$ spokes. With one owner there are at most
$r$ spokes. In either case there are at most $2r-1$ extra
selected edges, since $r\ge2$. Attain it with the inside edge
and $r-1$ private leaves at each endpoint. A cycle using the
inside edge is odd, and the bipartite core has no $2k$-cycle.

If there is no inside edge, let $p,q\le r$ count the spokes
at the two owners, allowing zero. Strength forces all edges
between their outside sets. The induced gadget includes
$K_{p+1,q+1}$ minus the edge between owners. If both counts are
at least $k-1$, this contains $C_{2k}$: in $k$ vertices per
side with the missing edge labelled $(0,0)$, use the cyclic
sequence $x_i,y_{i+2},x_{i+1}$ with indices modulo $k$.
Thus at most $\min(2r,r+k-2)$ spokes are possible. Attain it
with outside sets of sizes $r$ and $\min(r,k-2)$, adding all
edges between those sets as unselected ambient edges. The
gadget has at most $k-1$ vertices on one of its bipartite sides.
A cycle using both the gadget and core consists of an odd
gadget path and an even core path between the two owners, so
is odd. The degree cap and strength hold in both constructions.

Comparing the two counts gives the formula. The examples are
independently checked for a range of small parameters using
`python3 check_bipartite_core.py`; the general claim uses the paper
argument, not that finite census. This is a structural restriction
on a potential counterexample to the
[Cames van Batenburg–Kang–Pirot conjecture](https://arxiv.org/html/1903.06087#S1),
not a priority claim.
