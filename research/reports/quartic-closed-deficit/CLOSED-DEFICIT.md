# High girth can impose a linear deficit on closed blue domination

For every g≥3, put G equal to the least even integer at least g+1.
There are arbitrarily large simple quartic graphs of girth at least g
that are unions of two Hamilton cycles R and B, in which every
red-independent set S that dominates the **closed** blue neighborhoods
satisfies

    |S| ≤ (1/2 − 1/(6G)) n.

In particular high girth does not ensure a maximum, or even an
o(n)-deficient, red-independent set that dominates blue, for any
fixed target girth. This is not a counterexample to the existence of
a smaller set in [Goedgebeur et al.'s Question 3](https://arxiv.org/html/2211.08105#S4).

## Protect alternating windows

Choose a sufficiently large even number w of consecutive windows on
R, each of length 3G; thus n=3Gw. Number the vertices in red order
starting at 0. In window j protect the blue two-edge path through

    3Gj + δ_j,  3Gj + δ_j + G,  3Gj + δ_j + 2G,

where δ_j=j mod 2. All three positions in a window have red parity
δ_j. The protected paths are disjoint. The gap on R between any
successive protected vertices is at least G−1≥g, including between
windows and at the wrap. A cycle of the graph consisting only of R
and protected edges either is R itself or contains a red path between
distinct protected vertices, hence has length at least g. The paths
can all extend to one blue Hamilton cycle by treating each as a block
and adding the unused vertices as singleton blocks.

Now use the [protected-edge version of the two-switch construction](../quartic-total-domination/TOTAL-VS-CLOSED.md).
Its sufficient size condition holds for large w since n−2w=(3G−2)w
tends to infinity with g fixed. We obtain a simple union of two Hamilton
cycles of girth at least g, with every protected path intact.

## Count compulsory phase changes

The middle vertex of each protected path has its two blue neighbors
fixed. Blue closed domination forces S to meet that path's triple of
vertices. Choose a selected vertex s_j in each triple. These selected
vertices occur in window order on R and alternate in parity.

The forward red arc between successive picks, including the wrap, has
odd length; n is even and the two picks have opposite parity. If it
contains k gaps between successive members of S, its length is at least
2k by independence, hence at least 2k+1 by oddness. The arcs partition
all red-edge lengths and partition the gaps of S. Summing gives

    n ≥ 2|S| + w.

Substitute n=3Gw to obtain the stated deficit. The same argument only
charges windows whose prescribed parities change, if δ_j is allowed
to vary instead of alternating.

## Checks and scope

[Lean](ClosedDeficit.lean) proves the odd-arc and summed budget
inequalities. The graph construction is written. The [exact replay](replay-deficit.py)
constructs a girth-at-least-five order-756 example with 42 windows.
It checks the shortest-cycle switches and all protected incidences.
The bound 357 on any solution's size is theoretical; the script can
also audit a proposed witness but does not decide existence or the
exact optimum for this example. This only rules out near-maximum sets, not all red-independent
closed-dominating sets. No priority claim is made.
