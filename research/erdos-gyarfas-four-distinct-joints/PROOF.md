# The exceptional hexagon has four distinct exterior joints

Use the [articulation setup of Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1). Let $G$ be a least-order counterexample, $H$ a shore of order $m$, and $J=H+c$ the rooted shore on $m+1$ vertices, where $c$ is adjacent to the two degree-two terminals $a,b$ of $H$, and $|G|=2m+1$. Assume there is no simple $a,b$-path in $H$ of length $2^k+1$ for $k\ge 2$, and the exceptional hexagon $a,x_1,y_1,b,y_2,x_2,a$ has four cubic socket vertices with no other opposite-side socket edges. The [chord reduction](../erdos-gyarfas-chorded-hexagon/PROOF.md) excludes same-side socket edges. Write $p,q,r,s$ for the unique exterior neighbors of $x_1,x_2,y_1,y_2$.

**All four exterior joints are distinct.** Equality of same-side joints gives a 4-cycle through $a$ or $b$. Equality of a matched pair $x_i,y_i$ is excluded by the [strict rooted replacement](../erdos-gyarfas-shared-matched-arm/PROOF.md). For the remaining type, suppose an exterior vertex $z$ is the neighbor of both $x_1$ and $y_2$. Then
$$
c,a,x_2,y_2,z,x_1,y_1,b,c
$$
is already a simple 8-cycle of $J$, since $z$ is exterior. Exchange indices for the other unmatched pair.

Let $F=H-{a,b,x_1,x_2,y_1,y_2}$. Every vertex of $F$ has degree at least three except possibly $p,q,r,s$, which have degree at least two. Each of these vertices has degree two in $F$ exactly when it is cubic in $H$.

**Exterior path exclusions.** Removing all edges of $F$ from $J$ gives the finite scaffold. For a simple exterior path of length $Q$ between two joints, each scaffold path of length $t$ between them forbids $Q+t=2^k$ ($k\ge 2$). This concatenation is simple because all joints have degree one in the scaffold. Also, disjoint scaffold prefixes and suffixes in $H$, without $c$, forbid $Q+t=2^k$ whenever they extend the exterior path to an $a,b$-path of length $Q+t+1$. The exact resulting offset sets are:

| Joint pair | Forbidden offsets $t$ |
|---|---|
| $p,q$ or $r,s$, same side | $4,6,7$ |
| $p,r$ or $q,s$, matched | $3,6,7$ |
| $p,s$ or $q,r$, unmatched | $3,5,6,8$ |

The accompanying finite replay builds the original scaffold and verifies both types of witnesses. Thus no joint pair is adjacent or has a common exterior neighbor. Unmatched joints also have no exterior path of length three, and same-side joints have no such path of length four. The four joints and their first exterior neighborhoods give at least $4+4\cdot 2=12$ vertices of $F$, hence $|G|\ge 37$ in this exceptional case.

**Cubic joints and disconnected exteriors.** At least two joints must be cubic in $H$, since otherwise $F$ itself is a smaller minimum-degree-three graph, or doubling $F$ at its unique degree-two vertex gives a smaller such graph. A simple cycle cannot traverse two copies joined at one vertex, so the doubling preserves the absence of all forbidden lengths. If $H$ is bridgeless, as in the one-tile case, every component of $F$ meets at least two joints: zero would disconnect $H$, and a single joint would attach by a bridge. Hence if $F$ is disconnected, it has exactly two two-joint components, and all four joints are cubic. Indeed a component with fewer than two cubic joints admits the same reduction.

For either two-joint component $K$, let its joints be $e,f$. Adding $ef$, adding a fresh degree-two vertex adjacent to $e,f$ and doubling at it, or identifying $e,f$, respectively, forces a simple $e,f$-path in $K$ of length $2^k-1$, $2^k-2$, or $2^k$ for some $k\ge 2$ in each repair. Each repaired minimum-degree-three graph has smaller order than $G$; the operations are simple because $e,f$ are nonadjacent and have disjoint neighborhoods. An added-edge or added-path cycle must use the entire addition. After identification, a new cycle through the merged vertex uses one edge from each original joint, lifting to a simple $e,f$-path of unchanged length. No comparison of the three exponents is assumed. If the two components pair the same-side joints, each forced $2^k$-path has length at least 8, since length 4 is separately excluded. Thus each component has at least nine vertices and $|G|\ge 49$ in that subcase.

This leaves the general four-distinct-joint exception, and does not prove that a least-order counterexample is biconnected. The open graph problem is not resolved. The structural argument is written, not Lean-checked.
