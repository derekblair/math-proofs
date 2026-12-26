# Mixed cubic and odd higher root degrees

Let \(F\) be a connected simple bipartite \((3,k)\)-biregular
graph with odd \(k\ge5\), and set \(G=L(F)\) and \(m=(k+1)/2\).
For every simple regular graph \(H\) on \(m\) vertices, the
following holds:

* If \(H\) is edgeless, \(G[H]\) has a fair Hamiltonian-cycle distribution.
* If \(H\) has positive degree, \(G[H]\) has a fair Hamiltonian-cycle
  distribution **if and only if \(F\) has no bridges**.

The theorem allows articulation vertices at the degree-\(k\)
side. It does not classify arbitrary line graphs of mixed roots,
and is not verified in Lean.

## Uniform even markings and the correction matrix

Let \(\delta=d(H)>0\) and \(p=\delta/(2m^2+\delta)\). Assume
\(F\) is bridgeless. The line degree is \(k+1=2m\).
Use a uniformly random even subgraph of \(F\) in the first
mode, which has probability \(4p\). As in the
[cubic proof](CUBIC-CYCLE-SPACE.md), every root edge is marked
with probability \(1/2\) conditional on this mode, and at a
cubic vertex each specified pair is marked with probability
\(1/4\). Delete its corner edge in the corresponding line star
when a pair is marked.

At a degree-\(k\) root vertex \(v\), partition its ports by the
components of \(F-v\). The local restriction of the binary
cycle space is exactly the space of port subsets having even
cardinality in each group. Necessity is parity across the
cut to that component. For sufficiency, pair the selected
neighbors within each component and join their pairs by paths
in that component; take the symmetric difference of the
resulting cycles through \(v\). The local restriction map is
linear and onto that space. Thus the local marked set has
independent uniform even subsets in the groups. Every group has
size at least two, since a singleton would give a bridge.

At a degree-\(k\) star, delete a uniformly random perfect
matching of its marked ports (empty if there are none). Let
\(r_{xy}\) be the probability a particular star edge is in that
matching, conditional on the first mode. Every marked port is
matched, so each row of \(r\) sums to \(1/2\).
Also \(r_{xy}\le1/4\). If the two ports are in different groups,
or together in a group of size at least three, their joint
marking probability is \(1/4\). If they form a size-two group,
their joint marking probability is \(1/2\), and the conditional
probability they are matched together is
\(\mathbb E[1/(1+N)]\) where \(N\) counts all other marked ports.
Because \(k\) is odd, there is another group of odd size at least
three. Its probability of having zero marks is at most \(1/4\);
otherwise \(N\ge2\). Therefore
\(\mathbb E[1/(1+N)]\le1/4+(3/4)/3=1/2\).

We want total deletion probability \(p\) on every degree-\(k\)
star edge, so its missing probability after the first mode is
\(p(1-4r_{xy})\). Define
\[
 x_{xy}=\frac{2(1-4r_{xy})}{k-3}.
\]
This vector is a convex combination of incidence vectors of
simple spanning 2-factors of \(K_k\). To show this for \(k\ge7\),
first observe that each row sums to 2 and \(0\le x_{xy}\le1/2\).
For a nontrivial cut with smaller side of size \(s\),
\(r(\partial S)\le s/2\) by the row sums. Consequently
\[
 x(\partial S)\ge\frac{2s(k-s-2)}{k-3}\ge2.
\]
The last inequality follows from
\(s(k-s-2)-(k-3)=(s-1)(k-s-3)\ge0\).
The unit-capacitated perfect \(b\)-matching polytope with
\(b\equiv2\) is given by degrees, edge bounds and blossom
inequalities \(x(\partial S)\ge1-|J|+2x(J)\) for odd-cardinality
\(J\subseteq\partial S\). Here every right side is at most 1,
so all those inequalities hold. See the
[capacitated polytope description in Letchford, Reinelt and Theis](https://doi.org/10.1137/060664793)
for the formulation used here, and [Pulleyblank’s original dissertation](https://www.uwspace.uwaterloo.ca/items/153cad57-cc00-4d17-b273-31a9e5dffce0).

For \(k=5\), the only partitions are \((5)\) and \((2,3)\).
A single group gives \(r_{xy}=1/8\) for every pair by symmetry,
so \(x_{xy}=1/2\) is obtained by a uniform Hamiltonian cycle.
For \((2,3)\), exact averaging of the binary even choices and
uniform matching gives \(r=1/4\) on the two-group's pair,
\(r=1/6\) on pairs within the three-group and \(r=1/12\)
on cross-pairs. The \(x\) values are respectively
\(0,1/3,2/3\), obtained using a uniform relabeling inside the groups
of a Hamiltonian cycle in which the two size-two ports are not
adjacent.

## Euler tours and exact mixture mass

Use a second mode, disjoint from the first, of probability
\(p(k-3)/2\). In that mode leave the cubic stars unchanged and
in each degree-\(k\) star delete a 2-factor drawn according to
its correction vector \(x\). The total mass used by the two
modes is
\[
 \frac{p(k+5)}2\le \frac{(k-1)(k+5)}{2k(k+3)}<1,
\]
using \(\delta\le m-1=(k-1)/2\). The last inequality holds
for every \(k\ge5\), and the displayed upper bound uses the
maximal allowed fiber degree. With the remaining probability,
delete nothing.

Every line edge is deleted with probability \(p\).
The surviving part of every star is connected in every mode.
A cubic star loses at most one edge. A degree-\(k\) star loses
a graph of maximum degree at most two, so what remains has
minimum degree at least \(k-3\); two components would require at
least \(2(k-2)>k\) vertices. The stars span and intersect along
root edges, so the remaining line graph is connected.

A line vertex loses either two incidences or none. In the first
mode a marked root edge loses one at each endpoint star; in the
second mode every root edge loses two at its high endpoint.
Thus all degrees remain positive even. An affected line vertex
has \(m-1\) Euler visits, and is affected with probability \(mp\):
its expected number of deleted incident edges is \(2mp\),
and any change deletes exactly two. Use the
[uniform fiber port assignment](EVEN-LINE-GRAPHS.md)
with one uniformly chosen fiber edge as the dimer in affected
fibers and all singletons otherwise. The internal edge marginal
is \(mp/|E(H)|=2/(2m^2+\delta)\), and the external marginal is
\((1-p)/m^2\), the same value. No deployment or asymptotic
sampling efficiency is claimed; the finite rational distribution
can be treated as a multiset.

If \(F\) has a bridge, its cubic endpoint side gives a 2-edge cut
in the line graph. The [cut obstruction](CUBIC-CYCLE-SPACE.md)
then rules out fairness for \(\delta>0\).
For \(\delta=0\) use the entire connected Eulerian line graph
with only singleton fiber paths, regardless of bridges.

## Replay

Run `node mixed_cubic_root_control.js`. The control computes binary restriction
ranks, exact rational local matching marginals and correction
degrees/cuts on literal star port partitions. It also checks
literal Euler expansions from both modes on bipartite roots
including degree-\(k\) articulation examples. The correctness
of the arbitrary 2-factor mixture follows from the polytope
proof above, not from sampled cycle frequencies.

Exact replay: five bridgeless roots (including two degree-high
articulations with group sizes 2+3 and 2+5), 1,688 local even
profiles, 480 high-star pair checks, 1,458 total edge marginals,
366 affected-vertex marginals, 240 literal Hamiltonian cycles,
and one explicit bridge-cut example.
