# Exact fair minimum-fiber criterion for quartic subdivisions

Let \(Q\) be a finite connected loopless quartic multigraph.
Form a simple graph \(F\) by subdividing every individual edge,
and set \(G=L(F)\). This line graph is quartic. At the minimum
fiber size \(m=2\), \(G[K_2]\) has a fair Hamiltonian-cycle
distribution **if and only if \(Q\) is 4-edge-connected**.
The edgeless two-vertex fiber always works. Neither automorphisms,
Hamiltonicity of \(Q\), nor a continuous family of markable even
sets is assumed. No Lean verification is claimed.

A vertex of \(G\) is a port \((v,e)\) with original edge \(e\)
incident to hub \(v\). The ports at a hub form a high clique
\(K_4\); each original edge \(e=uv\) gives a low link between
\((u,e)\) and \((v,e)\). These descriptions hold with parallel
original edges by keeping their ports distinct.

## Necessity

Every cut in a quartic graph has even size. If \(Q\) is not
4-edge-connected, some nontrivial cut has size two. Take the
ports of all its hubs on one side. The corresponding cut of
\(G\) consists of precisely the two low links. In \(G[K_2]\)
it becomes eight edges. The product is 9-regular, so any fair
Hamiltonian-cycle distribution would use each product edge
with probability \(2/9\). The expected crossing count would
be \(16/9<2\), whereas each spanning cycle crosses this
nontrivial cut at least twice. Thus fairness is impossible.

## A connected, bounded-multiplicity low schedule

Assume \(Q\) is 4-edge-connected. Put \(n=|V(Q)|\), so it has
\(2n\) edges. The constant vector \(t_e=(n-1)/(2n)\) is
in the spanning tree polytope. Its sum is \(n-1\); for every
nonempty proper vertex subset \(W\), the cut bound and regularity
give \(|E_Q(W)|\le 2(|W|-1)\), so \(t(E_Q(W))\le |W|-1\).
The [matroid polytope theorem](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Edmonds1971.pdf)
then provides a finite rational distribution of spanning trees
with these exact edge marginals.

For a sampled tree \(T\), let \(R_T\) be its odd-degree set.
The constant vector with edge value \(1/4\) satisfies every
\(R_T\)-odd cut inequality since all those nontrivial cuts
have at least four edges. By the
[Edmonds–Johnson join dominant theorem](https://web.eecs.umich.edu/~pettie/matching/Edmonds-Johnson-chinese-postman.pdf)
it dominates a convex combination of indicator vectors of
\(R_T\)-joins. Draw one such join \(J\) conditional on \(T\);
its edge marginals are at most \(1/4\). Equivalently the
join dominant is the convex hull of the joins plus the
nonnegative orthant. Both polytope facts apply to distinct
parallel edges and give rational combinations for rational
input vectors.

On every low link initially use multiplicity
\(z_e^0=\mathbf1_{e\in T}+\mathbf1_{e\in J}\). This is a
connected spanning even multigraph when projected to \(Q\);
each multiplicity is zero, one, or two and each mean
\(\mu_e\le t_e+1/4\le3/4\).

For every edge of initial multiplicity zero, independently
change its multiplicity to two with probability
\[
 \beta_e=\frac{8/9-\mu_e}{2\Pr(z_e^0=0)}.
\]
The denominator is positive, and
\(2\Pr(z_e^0=0)\ge2(1-\mu_e)\ge 8/9-\mu_e\), so this is a
valid probability. This operation preserves even degrees,
connectivity, and the multiplicity cap two. Each resulting
low-link multiplicity \(z_e\) has mean exactly \(8/9\).

## Exact local completion at every hub

Order a hub's ports so its local low counts are
\(z_0\le z_1\le z_2\le z_3\). Each lies in \(\{0,1,2\}\),
and their sum is even and at least two (the projected
even multigraph spans and is connected). There are exactly
eight possibilities. For every such vector define the
desired conditional high-edge means by
\[
 y_{ij}(z)=\frac{16}{15}
             -\frac{3}{10}(z_i+z_j)
             +\frac{1}{10}\sum_{a=0}^3 z_a.
\]

The accompanying table gives an explicit rational convex
combination realizing \(y(z)\) for all eight vectors.
An atom is a connected multigraph on the four ports whose
multiplicity is written in the order \(01,02,03,12,13,23\).
Every atom has positive local degree at every port, and
adding \(z_i\) to port \(i\)'s high degree gives precisely
two or four. The verifier checks those statements, each
probability sum, and each of the six rational mean equations.
The table is an exact finite certificate; its verification
does not call an LP solver. Any ties in port ordering can
be resolved deterministically, because the target means
are symmetric under permutations of equal counts.

Use one draw from each hub table conditional on the entire
low schedule. Since each low count has mean \(8/9\),
the unconditional high mean on each fixed pair is
\[
 \frac{16}{15}-\frac{3}{10}\frac{16}{9}
                    +\frac{1}{10}\frac{32}{9}=\frac89.
\]
Every high clique is connected in each draw, and the set
of positively used low links contains the original spanning
tree. The resulting base multigraph is therefore connected
and Eulerian, with degrees two or four at ports. All base edge
multiplicities have the same expectation \(8/9\).

## Hamiltonian expansion and fairness

A port has expected degree \(4(8/9)\), so the probability it
has degree two (one Euler visit) is \(2/9\). Use the dimer
in its fiber then and give a uniform direction to it. At a
degree-four port use its two distinct singleton visits in
uniform order. Independently randomize those assignments at
different ports conditional on the schedule. Every Euler
transition joins distinct ports whose fiber endpoints are
independent uniform vertices. The expanded cycle visits
every product vertex once because the local paths partition
their fibers. No issue is caused by repeated multigraph
transitions: the expanded cyclic list has distinct vertices,
so it is a simple cycle, and individual edge-use probabilities
are obtained by summing the corresponding transition
indicators. A fixed inter-fiber product edge has marginal
\((8/9)/4=2/9\); every dimer edge also has marginal \(2/9\).
All distributions can be rational and finite, so clearing
denominators gives a finite fair multiset.

For the edgeless fiber keep the original Eulerian base and
use two singleton visits at every port.

## Replay

Run the companion Python verifier beside the two JSON
files. It verifies 43 local atoms, then checks exact
spanning-tree and conditional join distributions on four
quartic 4-edge-connected multigraphs, including a
six-vertex example with parallel edges. On those fixtures
it independently checks the zero-edge augmentation and
affine high expectations and constructs 640 literal
Hamiltonian expansions. The bounded fixtures supplement the
general polyhedral argument rather than making an
exhaustive claim about quartic graphs.
