# Binary-weight uniquely restricted matching is hard at bounded clique-width

**Theorem.** Given a simple bipartite graph supplied with a linear
clique-width expression and edge weights in $\{0,1\}$, deciding
whether a uniquely restricted matching has weight at least $T$ is
W[1]-hard parameterized by the expression width. Counting the
matchings of weight exactly $T$ is #W[1]-hard. Counting maximum
weight matchings is #W[1]-hard via a single count-only query and
subtracting one, even when the optimum is known. For a
$k$-color source instance the width is at most
$\max(4T,6)$ where $T=k+\binom{k}{2}$. Hardness therefore also permits
the target weight as part of the parameter.

Here weighted means sum of selected weights, and a matching $M$
is *uniquely restricted* when no other perfect matching exists
on the subgraph induced by its endpoints, without any restriction
on the alternative matching's weight. This is not the weighted sum
over all matchings with product weights. The edge labels are input
weights and are not part of the clique-width expression.

## Source and graph construction

Let $G$ be a simple graph with named independent color classes
$V_1,\ldots,V_k$; edges internal to a color can be ignored. A
solution chooses one vertex $x_i\in V_i$ per color and requires
every pair to form a graph edge. Multicolored Clique is W[1]-hard,
and the source reduction can be parsimonious for counting. For an
ordinary Clique instance, put a fixed total order on its vertices,
make $k$ named copies, and for colors $i<j$ place edges only
between copies of adjacent original vertices $x<y$ in that order.
Then every ordinary $k$-clique gives exactly one increasing colored
clique. For the canonical source see Flum–Grohe, [*The Parameterized
Complexity of Counting Problems*](https://doi.org/10.1137/S0097539703427203).
The fixed-target counting reduction below is also parsimonious.

Create $T$ types: one selector $S_i$ per color, and one pair type
$P_{ij}$ per $i<j$. Each type has separate left and right sides.
The two sides of $S_i$ are both indexed by $V_i$; the left side of
$P_{ij}$ is indexed by $V_i$, and the right by $V_j$. A type's
two sides are joined completely regardless of the source adjacency.
The positive weights are:
- inside $S_i$, the edge from its left copy of $x$ to its right
  copy of $x$, for each $x\in V_i$;
- inside $P_{ij}$, the edge from its left copy of $x\in V_i$
  to its right copy of $y\in V_j$ iff $xy\in E(G)$.

All other edges have weight zero, including all cross-type edges.
For each $i<j$, add exactly the following four cross-type families
(arrows are notation for left-to-right edges of the bipartite graph):
\[
\begin{array}{ll}
S_i^L\to P_{ij}^R & \text{complete},\\
P_{ij}^L(x)\to S_i^R(z) & \text{if }x\ne z,\\
P_{ij}^L\to S_j^R & \text{complete},\\
S_j^L(z)\to P_{ij}^R(y) & \text{if }z\ne y .
\end{array}
\]
There are no other cross-type edges. The construction has
$O(k |V(G)|)$ vertices; its dense edges, weights and expression
still have polynomial size. The unweighted adjacency is independent
of the source edge set (edges of $G$ only decide weights).

## Weighted ceiling and consistency

A uniquely restricted matching can select at most one positive
edge of each type. Two such edges in the same type would be
disjoint matching edges of a complete biclique, and swapping partners
inside its $K_{2,2}$ gives another perfect matching on the same
endpoints, regardless of all other selected edges. Hence weight is
at most $T$, and weight $T$ forces exactly one positive edge per type.

Write $v_i$ for the diagonal choice of selector $S_i$. If a chosen
positive pair edge in $P_{ij}$ is indexed on the left by $x\ne v_i$,
then the complete cross edge from the chosen $S_i$ left endpoint
to the chosen $P_{ij}$ right endpoint, and the unequal cross edge
from the chosen $P_{ij}$ left endpoint to the chosen $S_i$ right
endpoint, form an alternating $4$-cycle with the two positives.
This is impossible. The same argument between $P_{ij}$ and
$S_j$ forces the right index to be $v_j$. The positivity of the
chosen pair edge now requires $v_i v_j\in E(G)$.

Conversely, for a multicolored clique choose every selector diagonal
at its clique vertex and every pair's edge at these two indices.
On just these selected endpoints all unequal cross families vanish.
Contract each selected matching edge to one block, orient each
remaining cross edge from its left block to its right block, and
obtain only arrows $S_i\to P_{ij}\to S_j$. This is acyclic: assign
level $2i$ to $S_i$ and $2i+1$ to $P_{ij}$. An alternative perfect
matching would differ in a union of alternating even cycles,
each of which contracts to a directed cycle. Acyclicity therefore
makes the chosen matching uniquely restricted.

## Extra zero edges cannot occur at the ceiling

To make the counting statement parsimonious with the same
nonnegative weights, any edge beyond all $T$ positives must be
ruled out. Assume all positive choices are present and consistent,
and consider a proposed extra zero edge disjoint from their endpoints.

- A within-type zero edge swaps partners with the positive edge of
  its type by that complete biclique.
- A zero edge from one of the complete cross families $L(A)\to R(B)$
  swaps partners with the positive edge of its source type $A$:
  both the within-$A$ and the cross swapped edges exist.
- If a zero edge is $P_{ij}^L(x')\to S_i^R(z')$, its disjointness
  from the selected left endpoint of $P_{ij}$ requires
  $x'\ne v_i$. Swap it with the positive diagonal of $S_i$:
  the new edges $P_{ij}^L(x')\to S_i^R(v_i)$ and
  $S_i^L(v_i)\to S_i^R(z')$ both exist.
- If a zero edge is $S_j^L(z')\to P_{ij}^R(y')$, disjointness
  from the selected right endpoint of $P_{ij}$ requires
  $y'\ne v_j$. Swap it with the positive diagonal of $S_j$:
  the new edges $S_j^L(v_j)\to P_{ij}^R(y')$ and
  $S_j^L(z')\to S_j^R(v_j)$ both exist.

Each swap replaces two disjoint selected edges by swapped edges and
preserves all other chosen endpoints. Thus any such extra edge
would violate unique restriction. All edge families have been
covered. The weight-$T$ matchings are exactly the canonical
clique matchings, with no zero-edge multiplicity. This proves
the decision and fixed-target counting reductions. The following fallback gadget strengthens this to one query for
the number of optima, with no numerical optimization oracle.

## A supplied linear clique-width expression

There are $2T$ slots (one for each type and each side). Use two
labels per slot, *new* and *past*. Give each source vertex a distinct
index within its color, and process one global batch per index
(omit absent slots for shorter classes). Add all copies of the
batch as successive singleton unions on their slot's new label.

For each unequal cross family, its two compared indices come
from the same color. Join the family's new left slot to its past
right slot and its past left slot to its new right slot. Their
indices are automatically distinct. Do not join new to new for
this family. Then relabel all new labels to the corresponding past
labels. This creates exactly the unequal-index family: equal indices
once met when both were new, and distinct indices meet when the
later index is new and its other endpoint is past. Add all within-
type and prescribed complete cross joins among the past labels
at the end. All unions used in this construction attach a singleton,
so this is a linear expression on at most $4T$ labels. Edge
weights are listed separately. This construction uses no width
recognition or approximation.

## Counting optima using only an optimum-count oracle

Adjoin $T$ new disjoint edges $L_F^aR_F^a$, each of weight one,
with no other edges internal to the fallback vertices. Add all
cross edges from every original left vertex to every fallback
right vertex, and from every fallback left vertex to every
original right vertex, with weight zero.

An original positive and a fallback positive cannot both be used:
the two universal cross edges make an alternating four-cycle
with them. The all-fallback matching is uniquely restricted
on its endpoints and has weight $T$, while the nonmixing claim
and the original ceiling imply no larger weight can occur.
Every optimum therefore contains either all $T$ fallback
positives or $T$ original positives.

In the fallback mode all fallback vertices are matched. Any
extra edge would be an original zero edge and together with
any fallback positive forms an alternating four-cycle via
the universal cross edges. Thus this mode contributes one
matching.

In the original mode the original positives are consistent
and no original zero edge can be used by the preceding argument.
An added zero edge from an original left endpoint to a fallback
right endpoint would swap with the positive of the type of that
left endpoint: the new original-original edge lies within its
type biclique, and the other edge is a universal cross edge.
An extra zero edge from a fallback left endpoint to an original
right endpoint swaps with the positive of the latter endpoint's
type in the same way. There are no fallback internal zero edges.
Thus this mode contributes exactly the original clique count.

Consequently the number of optimum matchings in the augmented
graph is exactly $1+\#\mathrm{MCC}(G)$, for every source input,
at a known optimum $T$. A single query to the optimum-count
oracle therefore suffices. The expression remains linear:
after constructing the whole original graph, merge its live
labels by side into two base names. Use four additional
new/past left/right labels to add the $T$ disjoint fallback pairs
one at a time, and add the two universal cross joins at the end.
This needs at most $\max(4T,6)$ labels in the entire expression.

## Related variants and scope

- For $k=1$ the construction consists of one complete bipartite
  selector, the threshold is one, and there is exactly one
  weight-one matching per source vertex. If a color is empty,
  its selector has no positive edge and weight $T$ is impossible.
  One may treat $k=0$ separately.
- The same decision and fixed-target count reductions would also
  work with zero weights replaced by $-1$, but this is not
  needed.
- Orient every bipartite edge from left to right to view these as
  height-two posets. Required-bump sets in this orientation are
  precisely the alternating-cycle-free matchings, hence unique
  restricted matchings. This gives the analogous weighted lower
  for optimization and fixed-target counting of feasible required
  bump subsets. It does not count optimal linear extensions.
- The boundary does not contradict an unweighted port automaton:
  arbitrary edge weights are not revealed by the unweighted
  label expression, and here encode all source adjacencies.
  Compare Chaudhary–Sau–Zehavi [*A Parameterized Perspective on
  Uniquely Restricted Matchings*](https://arxiv.org/pdf/2508.12004),
  §1.3, for the unweighted clique-width question.

## Optional strictly-positive weights

The same construction works with both weights strictly positive,
$\{1,4\}$, by giving the original positive edges weight 4 and
all original zero edges weight 1. The threshold becomes $4T$.
The following reinforces the charge argument when only some
types have a selected high edge.

**Endpoint capacity.** At most two selected edges can meet the
left side of any original type, and at most two its right side.
For the left case, suppose three selected edges have their left
ends in the same type. Each of their right endpoints is adjacent
to its partner, and because its neighborhood in that left slot
is complete or excludes just one index, it is also adjacent to
at least one other among the three selected left endpoints.
Hence the directed quotient on these three matching blocks has
minimum indegree at least one, so contains a directed cycle,
contradicting unique restriction. The right case is the dual.
Adding universal fallback edges does not change this argument.

Call an original type present if it has a selected high edge,
and missing otherwise. Any selected low edge in the original
graph touches a missing type. A low edge inside a present type
or in a complete join touching a present type swaps with that
type's high. For an unequal cross family with both types present,
the local high endpoints already satisfy the requisite equality
(the two inconsistent highs would swap). The 0/1 purity
argument therefore yields a swap for a low edge as well.

Moreover, on a fixed left side of a missing type $A$, at most
one selected low can meet any present type. A complete family
to a present $B$ is impossible by swapping with the high of $B$.
For an unequal family $L(A,x)\to R(B,y)$, if its low does not
swap with the high of $B$ then $x$ must equal the index $x_B$
of $B$'s selected high right endpoint; call that block $H_B$.
Suppose two such lows $Q_1,Q_2$ are selected on this side
with indices $x_1\ne x_2$. Their target types $B_1,B_2$ must
be distinct since $x_\ell=x_{B_\ell}$. Each inequality join
also gives $Q_1\to H_{B_2}$ and $Q_2\to H_{B_1}$ in the
matched block quotient, because the compared indices are
different. Each within-type complete biclique gives
$H_{B_\ell}\to Q_\ell$. These four arcs form a directed
cycle, impossible. Dualizing gives at most one selected low
from present types per missing right side.

If there are $d$ missing types, let $a$ be the number of lows
meeting one missing type and one present type, and $b$ the
number meeting two missing endpoints (possibly in one type).
Then $a\le 2d$ and $a+2b\le 4d$. Hence the number of lows
is at most $3d$, and the weight is at most
$4(T-d)+3d=4T-d$. Equality at $4T$ is therefore attained
exactly by the canonical clique matchings.

**Fallback still works.** Give the fallback pairs weight 4 and
the universal cross edges weight 1. A fallback high and an
original high still cannot coexist. If there is at least one
fallback high and $f$ total fallback highs, every original
internal edge is forbidden by a swap with a fallback high.
Any low uses a free fallback endpoint, so there are at most
$2(T-f)$ of them and score at most $4f+2(T-f)$, reaching
$4T$ only with the unique all-fallback matching.

If there is at least one original high but no fallback high,
a universal low cross edge cannot touch a present original
type (it swaps with that type's high). Count a universal
cross low in $a$ above, as using exactly one missing endpoint.
The bound of one such or present-target low per missing side
still holds. Two universal lows from the same side would
swap. If a missing left side uses a universal low $Q_F$ and
an unequal low $Q_B$ to a present type $B$, then the left
index of $Q_B$ is forced to equal $B$'s high right index,
and the left index of $Q_F$ differs. In the block quotient
this gives $Q_F\to H_B\to Q_B\to Q_F$, the last edge coming
from the universal cross family. This is impossible; the
right case is dual. The score is again at most $4T-d$.

Finally with no high edges, there are at most two universal
cross lows in total (one in each direction, by the complete
biclique swaps), and every other low uses two original
endpoints. The $4T$ endpoint capacity permits at most
$2T+1<4T$ low edges total, for $T\ge 1$. Thus the
strictly-positive fallback instances again have known optimum
$4T$ and exactly $1+\#\mathrm{MCC}(G)$ optima.


## Verification boundaries

The Lean module URMWeightedSelector.lean verifies the exact acyclic-assignment equivalence with multicolored clique choices. It does not verify the full weighted reduction, the linear-expression size, or the complexity import. The exact replays include 126 full small weighted instances with 72,015 literal matchings, 4,128 target inputs, 4,152 extra fallback test inputs, 132 full strictly-positive weight histograms, and a separately materialized expression construction. The proof and independent tests do not establish literature priority. Live indexed searches were repeated; direct Google result pages were unavailable.
