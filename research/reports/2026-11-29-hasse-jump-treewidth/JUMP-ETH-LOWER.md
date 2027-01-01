# An ETH lower bound for Jump Number on height-two posets

Here height is the maximum number of elements of a chain, and the
parameter is the treewidth of the **undirected Hasse graph**.

**Theorem.** Assuming the Exponential Time Hypothesis, there is no
algorithm of running time $2^{o(t\log t)}N^{O(1)}$ for unweighted Jump
Number on $N$-element posets of height at most two, where $t$ is the
treewidth of the cover graph. The same lower bound holds for maximum
uniquely restricted matching on bipartite graphs. This is a direct
short proof of a lower bound already established by Philip and
Vågset in the matching formulation, not a priority claim.

**Source.** Bonamy, Kowalik, Nederlof, Pilipczuk, Socała, and Wrochna,
[*On Directed Feedback Vertex Set Parameterized by Treewidth*](https://arxiv.org/pdf/1707.01470),
Theorem 2, rule out $2^{o(w\log w)}n^{O(1)}$ time for the minimum
directed feedback vertex set, where $w$ is the treewidth of the
underlying undirected graph (their footnote 2). We may take their
source digraph $D$ to be loopless with at most one copy of each
ordered arc. Parallel arcs do not affect cycles; a looped vertex
must belong to every directed feedback vertex set and can be removed
with a known additive offset. These preprocessing steps do not
increase treewidth. Opposite arcs are allowed.

## Construction

Let $D$ have $n$ vertices and $m$ arcs. For each vertex $v$ create
a minimal element $L_v$, a maximal element $R_v$, and the cover
$L_v<R_v$. Call these $n$ covers the diagonal covers.

For each directed arc $a=(u,v)$, create two fresh minimal elements
$A_a,B_a$ and two fresh maximal elements $C_a,D_a$. Add the six
covers forming the undirected cycle

```
L_u — C_a — A_a — D_a — B_a — R_v — L_u.
```

Each cover is directed from the minimal side to the maximal side.
The closing edge $L_u<R_v$ is distinct from every diagonal because
the digraph is loopless, and arc gadgets share no edges. The poset
has $N=2n+4m$ elements. Every comparison is a cover because all
arrows go directly from the minimal side to the maximal side.

## Upper bound on bumps

Bumps in a linear extension of a height-two poset are a matching:
each minimal element can head no bump, and each maximal element can
tail no bump. More generally a matching with an alternating cycle
cannot consist of bumps. Contracting its prescribed adjacent matched
pairs turns the unmatched edges of that cycle into a cyclic sequence
of strict precedences between the corresponding consecutive blocks.
For a cycle with aligned names, an unmatched cover from the left
endpoint of one selected block to the right endpoint of another
forces the former block to occur before the latter.

Let $S$ consist of the vertices $v$ whose $L_v<R_v$ is a bump. For
every input arc $(u,v)$ internal to $S$, the direct cover $L_u<R_v$
forces the $u$ block to precede the $v$ block. Thus $D[S]$ is
acyclic, so $|S|\leq n-\operatorname{dfvs}(D)$.

Within an individual six-cycle, a matching uses at most three edges,
and any three edges form one of the two alternating perfect
matchings of the six-cycle. This is impossible for a bump matching by
the preceding argument. Hence there are at most two bumps from each
arc gadget. Since diagonal covers and the individual arc gadgets
partition the set of covers, the total number of bumps is at most

$$ 2m+n-\operatorname{dfvs}(D). $$

## Achieving this bound

Choose $S$ such that $D[S]$ is acyclic, select the diagonals for $S$,
and select the two private covers $A_a<C_a$ and $B_a<D_a$ in every
arc gadget. These selected covers form a matching. For any height-two
poset, such a matching can be realized as prescribed bumps exactly when
the quotient digraph formed by treating each matched pair as a block is
acyclic: one direction follows from the order of actual blocks in a
linear extension; conversely, take a topological order of the quotient
and expand each pair in its original precedence order.

Here each arc gadget, after the private-pair contractions, gives the
direct arrow $L_u\to R_v$ and one parallel directed path
$L_u\to (A_a,C_a)\to(B_a,D_a)\to R_v$. Its two private contracted
vertices have one incoming and one outgoing external arrow and do not
meet any other gadgets. Forgetting the inserted paths preserves
acyclicity. Every unpaired $L_u$ is a source and every unpaired $R_v$
is a sink. On the paired original vertices the remaining arrows are
exactly the arcs of $D[S]$. Thus the quotient is acyclic and the
selected bumps are all attained simultaneously. Choose $S$ of maximum
cardinality to obtain the stated upper bound with equality.

Since every linear extension of a nonempty $N$-element poset has
$N-1$ adjacent pairs, this also gives the explicit identity

$$ \operatorname{jump}(P(D)) = n+2m-1+\operatorname{dfvs}(D). $$

## Width and time

Given a tree decomposition of the undirected graph underlying $D$,
replace each source-vertex label $v$ in every bag by $L_v,R_v$. Its
width is at most $2w+1$. For each arc $(u,v)$ choose an old bag
containing $u,v$, hence the duplicated bag contains $L_u,R_v$.
Attach the following new size-three bags as a path to that bag:

```
{L_u,R_v,B_a}, {L_u,B_a,D_a}, {L_u,D_a,A_a}, {L_u,A_a,C_a}.
```

They cover precisely the new necessary adjacencies and retain the
running-intersection property. The Hasse graph therefore has $t\leq
\max(2w+1,2)$. The construction is polynomial, so an unweighted
Jump Number algorithm taking $2^{o(t\log t)}N^{O(1)}$ time would
contradict the source lower bound. The same contradiction holds if
the hypothetical target algorithm requires a decomposition: the
[deterministic single-exponential 5-approximation for treewidth](https://arxiv.org/abs/1304.6321)
supplies an $O(w+1)$-width source decomposition in $2^{O(w)}n^{O(1)}$
time before the bag transformation.

## Related results and exact scope

In a height-two poset whose covers are a bipartite graph, the matching
block quotient is acyclic if and only if the selected matching has
no alternating cycle. A directed cycle of blocks can use only matched
blocks because unmatched bottom and top elements are sources and sinks;
the cycle then traces the alternating matched and unmatched edges.
An alternating cycle is also the exact obstruction to a matching being
uniquely restricted: toggling it gives a second perfect matching on
the same endpoints, and the symmetric difference of two different
perfect matchings has such a cycle. This identifies maximum bumps
with the maximum uniquely restricted matching size in the associated
bipartite graph. Compare Müller, [*Alternating cycle-free matchings*](https://doi.org/10.1007/BF00383169)
(Order, 1990), and Soto and Telha, [*Jump Number of Two-Directional Orthogonal Ray Graphs*](https://www.dim.uchile.cl/~ctelha/papers/IPCO11-Jump%20Number%20of%202DORGS.pdf),
§1 on this equivalence.

Burton, Lewiner, Paixão, and Spreer, [*Parameterized Complexity of Discrete Morse Theory*](https://arxiv.org/pdf/1303.7037),
Theorem 5 (main text), give a $2^{O(w^2)}N^{O(1)}$ algorithm for
maximum alternating-cycle-free matching on a bipartite graph.
Chaudhary, Sau, and Zehavi, [*A Parameterized Perspective on Uniquely Restricted Matchings*](https://arxiv.org/pdf/2508.12004),
Theorem 3 in the arXiv version, give $2^{O(w^2)}N$ for general
graphs. Philip and Vågset, [*ETH-Tight Complexity of Optimal Morse Matching
on Bounded-Treewidth Complexes*](https://arxiv.org/html/2603.05406v1)
(SoCG 2026), explicitly give the tight $2^{\Theta(w\log w)}$
dependence for bipartite alternating-cycle-free/uniquely restricted
matching in §5 and Table 1, with their lower bound already holding
at maximum degree four. Their lower reduction goes through
2-dimensional Erasability (§4); the top-two-layer spine has no
larger treewidth, and Burton et al. §4.2 give the matching equivalence.
The six-cycle reduction above is a different and shorter direct
argument, but does not improve the bounded-degree guarantee.
Philip and Vågset's ordered-bag technique for Morse matchings uses
one selected incident edge per vertex; general poset bump sets may
use both an incoming and an outgoing edge at the same vertex.
The lower bound above also applies to general uniquely
restricted matching by restriction to bipartite graphs, but the
poset-based upper bound of $2^{O(t\log t)}N^{O(1)}$ is an upper
bound for the bipartite matching problem, not necessarily the general
graph problem. Bonamy et al., Theorem 1, already use bag topological
orders for directed feedback deletion, an antecedent of the related
ordered-bag DP technique.

Dieter Kratsch's [2013 Dagstuhl abstract](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume03/issue08/DagRep.3.8/DagRep.3.8.pdf)
§5.11 summarizes exact exponential, poset-width, and interval-order
results; it does not pose a jump-number/Hasse-treewidth question.
The separate Hasse-treewidth question in that report concerns
counting linear extensions. The [IPEC chapter](https://doi.org/10.1007/978-3-319-03898-8_20)
is subscription-only at the publisher; its accessible two-page
preview does not establish any such stated open question either.
