# A partially deleted star is enough: all root degrees

The companion [even line-graph theorem](EVEN-LINE-GRAPHS.md) assumed
one of several extra conditions for root degree \(k=4\).
This follow-up supplies the missing cases. Consequently, for
**every finite connected simple vertex-transitive root \(F\) of
degree \(k\ge3\)**, and every simple regular fiber \(H\) on
\(m=k-1\) vertices, \(L(F)[H]\) has a fair Hamiltonian-cycle
distribution at its minimum fiber size. No Lean verification
or claim for all even-degree bases is made.

## Partial-star construction

Let \(\delta>0\) be the fiber degree and set
\(a=\lceil\delta/2\rceil\) and \(p=\delta/(2m^2+\delta)\).
Suppose \(2a\le m-1\); cubic roots with positive fiber degree
are not in this case. We choose a root independent set by the
greedy bound \(|S|\ge |V(F)|/(k+1)\). Unlike the earlier full-star
method, \(F-S\) need **not** be connected.

Let \(q=kp/(2a)\). Sample a uniformly random automorphic image of
\(S\), thinned with the empty set so that each root vertex is
selected with probability \(q\). This is possible because for
\(k\ge5\)
\[
 q\le\frac{k}{2(k-1)^2+\delta}\le\frac1{k+1}.
\]
For \(k=4\), the only positive fiber degree is \(\delta=2\),
and \(q=1/5\) exactly.

The \(K_k\) stars are cliques in \(L(F)\). In each selected star,
choose one vertex to omit uniformly, and on the other \(m\)
vertices delete a uniformly relabeled \(2a\)-regular graph.
One choice is the circulant on \(m\) vertices joining cyclic
distances \(1,\ldots,a\). A selected star stays connected:
all edges to the omitted vertex survive. Thus **every** root
star stays connected, and their union is connected because
adjacent root stars share their common root edge as a line-graph
vertex. The selected stars are vertex-disjoint because the
selected root vertices are independent. Each affected base
vertex loses exactly \(2a\) edges, and all base degrees stay
even and positive.

Conditional on the root star being selected, each base edge
in it is deleted with probability
\((ma)/\binom{k}{2}=2a/k\), because the deletion has \(ma\)
edges and is permutation invariant. The unconditional
probability of deletion is therefore \(q(2a/k)=p\).
A base vertex belongs to two root stars, which cannot both be
selected. It is affected with probability \(2q(m/k)=mp/a\).

Use the Euler tour and independently sampled fiber matchings of
the [companion proof](EVEN-LINE-GRAPHS.md#turning-the-euler-schedule-into-a-fair-hamiltonian-cycle).
Affected fibers have \(m-a\) visits, and \(a\)-edge matchings
with uniform edge marginals complete them. A particular
inter-fiber edge has probability
\((1-p)/m^2=2/(2m^2+\delta)\), and a particular fiber edge has
probability
\[
 \frac{mp}{a}\frac{a}{|E(H)|}=\frac{2p}{\delta}
 =\frac{2}{2m^2+\delta}.
\]
Thus this is a finite fair distribution.

For \(k=4\), the deletion is simply a uniformly chosen triangle
in the selected \(K_4\); the surviving spokes form a star.
The positive case is \(H=K_3\), and the common edge
marginal is \(1/10\). This verifies every missing degree-four
root. The companion theorem supplies \(2a=m\), the case in
which there is no room to leave an omitted vertex, and the
\(\delta=0\) case.

## Replay

Run `node partial_star_control.js`. The control uses exact integer checks of
the deletion and affected-vertex marginals over cyclic root
translations and all four omitted choices, plus literal
expanded Hamiltonian-cycle checks.
