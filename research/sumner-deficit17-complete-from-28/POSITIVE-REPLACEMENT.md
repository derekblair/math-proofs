# Same-order replacement for all ordinary positive inward forests

Let p be a marked vertex with at least one outgoing leaf, and write n for
the tree order. Let D be the total number of vertices in its inward
branches, not including p. Replace all of those branches by D inward
singleton leaves, keeping the rest of the oriented tree unchanged.
The replacement still has order n, the same marked p, and the same
outgoing leaf. If D≥n−16, the already verified deficit-16 family
furnishes an embedding into any tournament of order 2n−3 (for n≥27).

In that embedding, the images of the D replacement leaves form a
D-vertex tournament all of whose vertices point into the image of p.
Keep every other assigned image and discard only the leaf assignments.
If the original inward forest embeds disjointly into every tournament
on D vertices, put it into this exact free p-in-neighborhood. In each
branch, whichever vertex is the specified attachment root already maps
to an in-neighbor of p. Extra arcs between branches are irrelevant to
a non-induced copy. The result is an embedding of the original tree
into the very same host. No median-order witness or old root position
needs to be preserved.

At deficit 17 normalized order 28, the number of inward branches is
d=11 and D=11+e, where e is inward excess. For every e≥1, D≥12=n−16.
Thus all ordinary positive inward cases follow from just a packing of
their inward forest in exactly D seats. Give each branch of order b
its known seat cap U_b, and place it in decreasing order of surplus
U_b−b. A prefix through that branch of total mass P fits when
P+U_b−b≤D. Only actual branch vertices, not unfilled buffer seats,
are consumed. The [independent high-inward arithmetic](../sumner-deficit17-order28-high-inward/arithmetic.js)
checks every admissible size partition with maximum branch order 15:
669 total including e=0, and exactly five failures. The [high-inward
proof](../sumner-deficit17-order28-high-inward/PROOF.md) embeds those
five original tree types directly, as well as the separate B16 case.
This completes all positive inward words without relying on any
smaller-order marked predecessor or the finite positive structural atlas.
That independently verified atlas provides an alternative certificate
route, not a premise of this simplified positive join.

The argument cannot handle e=0 using the earlier cutoff: the replacement
in that case is the same inward singleton forest with only n−17
opposite arcs. The separate zero-inward exact proof is still needed.
