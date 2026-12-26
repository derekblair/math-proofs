# The remaining degree-two roots: a capacitated star construction

Let \(Q\) be any finite connected loopless \(k\)-regular multigraph,
with even \(k\ge6\). Subdivide its edges once, using a different
subdivision vertex for each individual edge, and take the line graph
\(G\) of the resulting simple \((2,k)\)-biregular graph. Let \(m=k/2\).
For every simple regular fiber \(H\) on \(m\) vertices:

* If \(H\) is edgeless, \(G[H]\) has a fair Hamiltonian-cycle multiset.
* If \(H\) has positive degree, \(G[H]\) has one **if and only if
  \(Q\) is 4-edge-connected**.

There is no vertex or edge symmetry assumption. This is a finite
existence theorem; no Lean verification or asymptotic sampling
bound is claimed.

## Low links and the cut obstruction

Line vertices are ports \((v,e)\) at hubs \(v\) of \(Q\).
The ports at each hub form a high \(K_k\); the two ports of any
individual edge of \(Q\) are joined by one low link. The base
\(G\) is therefore \(k\)-regular. The edgeless case uses the
original connected Eulerian base, assigning singleton paths
to its visits.

Write \(\delta>0\) for the fiber degree, and put
\[
 p=\frac{\delta}{2m^2+\delta},\qquad
 \mu=1-p,\qquad
 \beta=\frac{mp}{1+p},\qquad
 \lambda=1-2\beta.
\]
Here \(0<\beta<1/2\) since
\(\beta=m\delta/[2(m^2+\delta)]\), with \(\delta\le m-1\).

A two-edge cut in \(Q\) gives a two-edge cut in \(G\), separating
all ports at hubs on the cut's two shores. In the product there
are only \(2m^2\) edges across that cut. A fair spanning cycle
would have common marginal \(2/(2m^2+\delta)\), hence expected
cut crossings \(4m^2/(2m^2+\delta)<2\), impossible. Every cut of
a connected even-regular graph has positive even size, so this
proves the necessity of 4-edge-connectivity.

For sufficiency, sample a spanning tree with edge marginals at
most \(1/2\). To see this is possible, consider any nonnegative
edge costs \(c\) and at threshold \(t\) let \(r(t)\) be the number
of components spanned by edges of cost at most \(t\). If
\(r(t)>1\), the partition into these components has at least
\(2r(t)\) crossing edges, by summing its cuts of size at least
four. All crossing edges have cost greater than \(t\). Thus
\(r(t)-1\le\frac12|\{e:c_e>t\}|\) also when \(r(t)=1\).
Integrating the threshold counts gives the cost of a minimum
spanning tree (by Kruskal's algorithm) on the left and
\(\frac12\sum_e c_e\) on the right. Nonnegative separating
costs characterize the dominant of a finite set of nonnegative
vectors, so \(1/2\) dominates a rational spanning-tree mixture.

Conditional on a sampled tree \(T\), choose a join \(J\) for
its odd-degree set, with edge marginals at most \(1/4\), by the
[Edmonds–Johnson join dominant theorem](https://web.eecs.umich.edu/~pettie/matching/Edmonds-Johnson-chinese-postman.pdf):
the constant vector \(1/4\) satisfies all odd-cut inequalities
by 4-edge-connectivity. The projected low multigraph
\(z^0=\mathbf 1_T+\mathbf1_J\) is connected and even; its edge
counts lie in \(\{0,1,2\}\) and have means \(u_e\le3/4\).
As in the [quartic construction](QUARTIC-SUBDIVISION-CLASSIFICATION.md),
on each initially absent edge add two copies with conditional
probability \((\mu-u_e)/(2\Pr[z^0_e=0])\).
This is valid: \(\mu\ge 3/4\) (indeed \(p<1/4\)), and
\(2\Pr[z^0_e=0]\ge2(1-u_e)\ge\mu-u_e\).
We obtain a connected even low schedule \(z\), still with counts
in \(\{0,1,2\}\), and all means exactly \(\mu\).

## Connected high stars with affine counts

At a hub, reserve a uniformly random Hamiltonian circuit in its
high \(K_k\). This accounts for degree two at every port and
contributes expected multiplicity \(2/(k-1)\) on each high edge.
Let \(z_i\) be the chosen low count at the \(i\)-th port, and write
\(Z=\sum_i z_i\), which is even. Give the port residual degree
demand \(d_i=k-2-z_i\). A loop representing a dimer has capacity
one and desired mean \(b_i=\beta(2-z_i)\); it accounts for two
units of the residual demand when chosen. For each high pair
use capacity two and desired residual multiplicity
\[
 y_{ij}=\frac{k-2-4\beta}{k-1}
         -\frac{\lambda(z_i+z_j)}{k-2}
         +\frac{\lambda Z}{(k-1)(k-2)}.
\]
Summing its row gives \(d_i-2b_i\), and all \(b_i\) lie in
\([0,1)\). For later bounds, the equivalent expression is
\[
 y_{ij}=\frac{k-2-4\beta-\lambda(z_i+z_j)}{k-1}
         +\frac{\lambda\sum_{h\ne i,j} z_h}{(k-1)(k-2)} .
\]
In particular,
\((k-6+4\beta)/(k-1)\le y_{ij}\le(k-8\beta)/(k-1)<2\).

To prove a rational integral residual mixture, replace each
loop at port \(i\) by dummy vertices \(a_i,b_i'\) of demand
two. Connect each dummy to its port by a capacity-one edge
of fractional value \(b_i\), and connect the two dummies by a
capacity-two edge of value \(2-b_i\). In every integral
realization the two capacity-one values coincide, since each
must equal two minus the common dummy-to-dummy value.
Thus the gadget collapses to precisely a capacity-one
loop, with contribution twice its value.

The unit/double-capacitated \(b\)-matching polytope with exact
degrees has the degree and box constraints and the blossom
inequalities
\[
 x(\partial S\setminus J)+(u-x)(J)\ge1
 \quad\text{if } d(S)+u(J)\text{ is odd},\qquad J\subseteq\partial S.
\]
Here \(u\) denotes capacities and \(d(S)\) is the sum of
demands, including the dummy demands. This is the usual
[capacitated blossom theorem](https://doi.org/10.1137/060664793)
intersected with the degree-equality face.

For a cut of the gadget graph, if a gadget has an odd number
of its capacity-one crossing edges in \(J\), the gadget alone
contributes at least one. If both dummies lie opposite their
port and exactly one capacity-one edge is in \(J\), the two
terms add to \(b_i+(1-b_i)=1\). If exactly one dummy lies
opposite the port, the selected capacity-one term contributes
\(1-b_i\), and the crossing capacity-two term contributes
at least \(\min(2-b_i,b_i)=b_i\).
Otherwise the capacities of \(J\) have even sum, so the
blossom parity forces an odd number of original ports with
\(z_i=1\) on the cut shore, since all dummy demands are even
and \(k-2-z_i\) is odd precisely at \(z_i=1\). The total
number of such ports is even, so the opposite shore has
at least one as well. All other contributions are
nonnegative, and a crossing original edge contributes
at least \(\min(y_{ij},2-y_{ij})\).

For \(k\ge8\), the original cut has at least \(k-1\) crossing
edges, and the bounds on \(y\) give total at least
\(k-6+4\beta\ge2\). For \(k=6\), choose one port with
\(z_i=1\) on each side. The union of the crossing original
edges incident to either chosen port has exactly \(k-1=5\)
edges. Each gains at least \(\lambda/(k-1)\) above the
lower bound for \(y\), by the equivalent expression above.
The reflection \(2-y\) is at least \(4/5\) and does not
weaken the bound \((4\beta+\lambda)/5\) on these five
contributions. Their sum is at least \(4\beta+\lambda
=1+2\beta\ge1\). All blossoms therefore hold.

The integral mixtures, together with their reserved circuits,
give connected high schedules. A chosen loop is only a
fiber flag, not an edge of the base Euler tour. Removing
the loop incidences leaves each port of the combined low
and high base schedule with degree \(k\) or \(k-2\), with
the latter precisely at flagged ports. The base is
connected because all high cliques retain spanning circuits
and the low schedule projects to a connected graph on the
hubs. Its mean high pair multiplicity (including the reserve)
is
\[
 \frac{k-4\beta-\lambda\mu}{k-1}=\mu ,
\]
using \(kp=2\beta(1+p)\). Thus every base edge, low or high,
has mean \(\mu\). The flag probability at every port is
\(\mathbb E b_i=\beta(2-\mu)=mp\).

## Expanding the Euler schedule

For each unflagged port, randomly assign its \(m\) singleton
fiber vertices to its \(m\) visits. A flagged port has \(m-1\)
visits; choose one uniform edge of \(H\) as a dimer and assign
the resulting paths uniformly to visits, with a uniform dimer
orientation. Regularity gives each vertex probability \(2/m\)
of belonging to the dimer, so every visit endpoint is uniform
on the fiber conditional on the entire base schedule and flags.
The fiber choices are independent under that conditioning.
Concatenating the paths gives a cyclic ordering of all distinct
product vertices. Repeated base transitions do not repeat
product vertices.

Each inter-fiber product edge has marginal
\(\mu/m^2=2/(2m^2+\delta)\); each fiber edge has marginal
\(mp/|E(H)|=2/(2m^2+\delta)\). The finite rational
distribution yields a fair Hamiltonian-cycle multiset.

## Replay

The companion verifier checks exact rational local atoms for
all sorted permissible local low count tuples at the illustrated
degrees and fiber settings, and replays the low-star augmentation
and literal Euler expansions on parallel-hub and tripled or
quadrupled triangular roots. The finite controls supplement
the arbitrary-size polyhedral proof, not replace it.

Run the Python verifier beside its JSON certificate. It checks all
87 sorted local rows for \(k=6,\delta=2\) and \(k=8,\delta=1,2,3\),
including 321 integral atoms and 505 exact group-average equations.
End-to-end tests cover eight root/fiber fixtures, 456 initial
low schedules counted across fixtures, 570 low/high expectation
checks, and 800 literal Hamiltonian expansions with 17,051
repeated edge sites and 3,855 dimer flags. The verifier is
solver-free: the frozen atoms were found by integer pricing and
rational reconstruction, but every incidence and expectation
is checked with exact integer or rational arithmetic.
