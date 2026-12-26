# Overlapping star deletions for general roots

Let \(F\) be a finite connected simple graph with minimum
degree at least four, whose line graph \(G=L(F)\) is regular
of even degree \(2m\). For **every** simple regular graph \(H\)
on \(m\) vertices, \(G[H]\) has a fair Hamiltonian-cycle
distribution. Neither graph needs to be vertex-transitive.
This includes all connected regular roots of degree at least
four, and connected bipartite biregular roots of even degree
sum and minimum degree at least four. There is no Lean proof.

Indeed, a line vertex representing \(uv\) has degree
\(d_F(u)+d_F(v)-2\). If this sum is constant along root edges,
the root degrees alternate along paths: in a connected graph
the root is regular or bipartite biregular. We use the
degree-sum condition directly below.

For \(m=3\), every root edge joins two degree-four vertices,
so the [color-class construction](GENERAL-LINE-GRAPHS.md)
applies. Hereafter assume \(m\ge4\). If the fiber degree
\(\delta\) is zero, ordinary Euler visits with uniform
singleton assignments give edge marginal \(1/m^2\).

## A uniform size-two matching, without edge coloring

For \(\delta>0\) let \(M=|E(H)|=m\delta/2\).
For every edge \(xy\) of \(H\), exactly \(2\delta-1\) edges
meet at least one of \(x,y\), so exactly
\(M-(2\delta-1)\ge1\) edges are disjoint from it. Choose a first
edge uniformly, and a second uniformly among the edges
disjoint from the first. The second is also uniform: each
fixed edge can be reached from the same number of choices of
the first. Forget the order. This gives a size-two matching
with marginal \(2/M\) for each edge. A size-one matching
with uniform edge marginals is immediate.

## Independent root-star choices; overlapping effects are allowed

Put \(p=\delta/(2m^2+\delta)\). Select each root vertex \(v\)
with probability \(q_v=pd_F(v)/2\), independently. These are
admissible probabilities: for every root edge \(uv\) the other
endpoint has degree at least four, so \(d_F(v)\le2m-2\)
and \(q_v\le p(m-1)<1\).

A root vertex of degree \(k\) gives a \(K_k\) star clique in
the line graph. In each selected star choose an omitted port
uniformly and delete a uniform Hamiltonian cycle on its
\(k-1\) remaining vertices. It exists because \(k\ge4\).
Every star remains connected through its omitted port,
and unselected stars are unchanged. Their union is connected
and spanning because adjacent root stars share the corresponding
root edge as a line-graph vertex. Different stars have disjoint
edge sets, whether or not their vertex sets intersect.
A base edge belongs to exactly one star and is deleted with
probability \(q_v(k-1)/\binom{k}{2}=p\).

A line vertex for root edge \(uv\) is affected by \(b\) selected
stars on whose deletion cycle it appears, where \(b=0,1,2\).
Its degree drops by \(2b\), since the two stars have disjoint
edges; hence its remaining degree is positive even and its
Euler visit number is \(m-b\). Marginally,
\[
 \mathbb E[b]
 =q_u\frac{d_F(u)-1}{d_F(u)}
  +q_v\frac{d_F(v)-1}{d_F(v)}
 =mp.
\]
No disjointness of affected vertices is required.

For each fiber independently conditional on the base schedule,
take a uniform-edge-marginal matching of size \(b\). Partition
the fiber into its dimers and singleton paths, uniformly assign
those \(m-b\) paths to its visits, and uniformly orient every
dimer. The [endpoint calculation](EVEN-LINE-GRAPHS.md#turning-the-euler-schedule-into-a-fair-hamiltonian-cycle)
applies with \(a=b\): uniform matching marginals and fiber
regularity give endpoint probability \(1/m\) conditional on
the base schedule, not on the chosen matching. Distinct fiber
endpoints are independent conditional on the base schedule.
The resulting cycle visits every vertex once.

Each inter-fiber edge has probability
\((1-p)/m^2=2/(2m^2+\delta)\).
Each internal edge has probability
\(\mathbb E[b]/M=mp/M=2/(2m^2+\delta)\).
All randomness is finite and rational, giving a finite fair
multiset after clearing denominators.

## Replay

Run `node overlapping_star_control.js`. It checks the first and second marginals
of ordered disjoint-edge sampling for all labeled positive
regular graphs on four, five, and six vertices; the constructed
size-two distributions use no floating point. It checks exact
deletion, \(\mathbb E[b]\), and internal marginals on both
balanced and unbalanced root examples. Literal expansion
includes simultaneous overlapping changes, not just
independent-set selections. The proof, not sampled frequencies,
establishes the fairness of the full distribution.

The replay checked 191 labeled positive regular fibers and 5,034
ordered disjoint matching pairs. For the line construction it
checked ten roots, 54 fiber settings (44 positive), 33,966
base-edge and 4,650 affected/internal marginal checks, and
648 literal Hamilton cycles, with 7,097 twice-affected fiber
occurrences across the sampled cycles.
