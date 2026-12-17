# A Hamiltonian symmetric quartic class with minimum fibers

Let \(Q\) be a finite connected simple Hamiltonian 4-regular graph.
Suppose its automorphism group is transitive on edges, and its
vertex stabilizer at each vertex is transitive on the unordered
pairs of distinct incident edges (2-arc-transitivity suffices).
Let \(F\) subdivide each edge of \(Q\), and put \(G=L(F)\).
Then for either regular graph \(H\) on \(m=2\) vertices, \(G[H]\)
has a fair Hamiltonian-cycle distribution. There is no claim
for arbitrary simple quartic graphs or a Lean verification.

The edgeless case is the base Euler tour. For \(H=K_2\), put
\(p=1/9\). At each original vertex the line graph has a high
clique \(K_4\) of ports. Each subdivision vertex gives a low link.

Reserve a Hamiltonian circuit of \(Q\). Its complement is a
spanning 2-factor \(S\), using exactly half the edges of \(Q\).
In a first mode of probability \(2p\), take a uniform automorphic
image of \(S\); delete the corresponding low links and the one
high edge joining the two marked ports at each hub. Every
remaining high clique is connected and the surviving low links
project to the reserved Hamiltonian circuit. Each selected port
loses exactly two incidences, and other ports lose none. The
unconditional deletion probability of a low link is \(p\) by
edge transitivity. Given the mode, the deleted pair at each
hub is uniform on its six port pairs by stabilizer transitivity.
Thus high deletion has unconditional marginal \(p/3\).

Fix one Euler circuit of \(Q\). At every hub, its transitions
pair the four ports into a perfect matching. In a second mode
of probability \(p\), choose a uniform automorphic image of
this transition system; keep all low links and precisely the
two transition edges at each high clique. The resulting
2-regular base is connected: its unique circuit alternates
low links with the transitions along the chosen Euler circuit.
At each hub the two retained pairs have uniform marginal
\(1/3\) by stabilizer transitivity, so the deletion marginal
conditional on this mode is \(2/3\). This completes the high
deletion probability to \(p\). All ports lose exactly two
incidences in this mode.

With the remaining probability use the unmodified base. The
connected Euler schedules now delete each base edge with
probability \(p\), and a port loses zero or two incidences.
As in the [fiber port expansion](EVEN-LINE-GRAPHS.md),
affected fibers use a dimer and the others give singleton visits.
The resulting internal edge marginal is \(2p\), and the
external edge marginal \((1-p)/4=2p\). All choices are rational.

The companion control independently enumerates the automorphism
images of the two constructions for \(K_5\) and \(K_{4,4}\), compares
their exact edge marginals to \(1/9\), and checks literal
Hamiltonian expansion for each distinct configuration.
