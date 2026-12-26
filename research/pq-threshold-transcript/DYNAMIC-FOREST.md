# Dynamic metadata-only privacy on a fixed refresh forest

The [static transcript audit](PROOF.md) and [joint contingency audit](JOINT-FOREST-BATCH.md)
assume their indexed baseline remains fixed. Here a **mutable** profile allows
an arbitrary sequence of added and removed observation records at existing
epochs and listed forest links, including duplicate records. No share
value or secret is needed. An unsafe profile can become safe under the
formal removal of rows; that models a change to the assumed observation
set, not erasing a real observer's memory.

Let \(T\) be the number of epochs, \(d=k-1\ge1\), \(h\) the number of
indexed public nonzero evaluation sites, \(R\) the number of initial
records, and \(D\) the current number of distinct occupied
(bank, site) metadata keys. There is an exact index with
\(O(R+hd+Td^3)\) preprocessing field/table operations and
\(O(hd+Td^2+D)\) retained words. It answers current feasibility in
constant time. A batch of \(Q\) valid record increments/decrements
affecting \(q\) banks costs
\[
 O\!\left(1+Q+q d^3\log(1+T/q)\right),
\]
where the last term is zero at \(q=0\). In particular one edit costs
\(O(1+d^3\log(T+1))\), even in unbalanced trees or stars. Field dimension
counts \(\mathbb F\)-elements; sparse metadata counts use words large
enough for the current multiplicities. The \(Q\) term uses expected
amortized dictionary and growable-list operations; deterministic
balanced dictionaries and active linked lists give the alternative
\(O(1+Q\log(h+1)+q d^3\log(1+T/q))\). Field operations, ranks and the
result are exact under either convention.

## The affine system and bounded local input

Let \(x_v\in F^d\) be the coefficient increment at epoch \(v\).
The normalized secret increment is 1. Each direct mark at \(a\) gives
\(b_a x_v=-1\), while a listed-edge difference mark gives
\(b_a(x_v-x_u)=0\), with \(b_a=(a,\ldots,a^d)\). By the original
translation argument, feasibility is exactly statistical privacy for
every possible transcript in the model. A nonzero compatible secret
difference always rescales to 1; the always-feasible *zero* secret
difference cannot certify privacy.

A bank at an epoch only needs at most \(d+1\) distinct sites: the
polynomial \(1+\sum_{j=1}^d x_{v,j}X^j\) cannot vanish at \(d+1\)
distinct sites. A bank on an edge only needs at most \(d\): the
difference polynomial already has root 0, and \(d\) additional distinct
nonzero roots force it to vanish identically. All occupied site
multiplicities are retained so later deletions can reveal formerly
redundant rows. An indexed active array and dictionary maintained by
swap-deletion let the auditor read any first \(O(d)\) sites without
scanning the full bank.

## Subcubic factors and a balanced contraction hierarchy

Replace an epoch incident on \(r\) forest links by a path of \(r+1\)
equality factors, with one slot for each link and a last slot for its
direct bank. Attach a one-port direct factor to that last slot.
Replace each listed edge by a two-port difference factor, with one
connection to each endpoint's slot. Every connection carries a
single \(d\)-vector shared by its endpoint factors. Equality factors
make all connected copies at an epoch agree. The expanded factor graph
is a forest of \(O(T)\) vertices and maximum degree three. The two
systems are equivalent, including at isolated epochs. Each original
bank is backed by one mutable singleton factor.

On every contraction round greedily form a maximal matching among edges
not joining two degree-three supervertices, and contract it. A merge
preserves degree at most three: the new degree is the sum of the two
degrees minus two. A nontrivial subcubic tree on \(n\) vertices has at
most \((n-2)/2\) degree-three vertices (count its leaves via the degree
sum). The degree-three-induced forest therefore contains at most
\(\max(0,n_3-1)\) inadmissible edges, leaving at least \(n/2\) admissible
ones. The greedy matching removes at least \(n/10\) vertices, since a
selected edge covers at most five admissible edges including itself.
Completed components leave the rounds. Hence the live graph shrinks
geometrically, the total construction work is \(O(T)\) graph operations,
and the binary merge hierarchy has \(O(\log(T+1))\) levels and \(O(T)\)
nodes. This is a fixed-topology bounded-degree contraction in the spirit
of [Miller and Reif](https://www.cs.cmu.edu/~glmiller/Publications/Papers/MR1-89.pdf);
it is not a new general tree contraction theorem.

## Affine port invariant and update bound

A cluster stores exactly the projection of its internal factor system
onto its at most three boundary port vectors. Store either an empty
flag or a canonical affine equation system of at most \(3d\) rows over
those variables. At a merge the children share exactly one port. Join
their equations on that port, put the shared vector's coordinates first,
and eliminate them. There are at most five distinct port vectors before
elimination. In row echelon form the rows with all forgotten coefficients
zero are precisely the remaining constraints after projection: the
other rows can be solved for their leading forgotten coordinates by
back substitution. Canonical row echelon form is enough; reduced row
echelon is optional. The resulting relation is exact because once the
shared vector agrees, the children's internal witnesses involve disjoint
variables. Each merge costs \(O(d^3)\) and stores \(O(d^2)\) words. A
root with zero ports is feasible precisely when its projection is
nonempty. Keep a global count of infeasible component roots.

An edit changes only its bank and ancestors. Coalesce a batch by
contraction round and recompute each dirty singleton or ancestor once.
There are at most \(q\) dirty nodes at any round, as a single dirty leaf
can have at most one ancestor there. On round \(j\) there are also
\(O(T(9/10)^j)\) live nodes, up to a constant shift of round numbering.
Summing the smaller of those two counts gives
\(O(q\log(1+T/q))\) dirty nodes: use the \(q\) bound until the geometric
count is at most \(q\), then sum the geometric tail. Bucket overhead of
\(O(\log(T+1))\) for a nonempty dirty set is within this bound. The
preprocessing bound follows by building the empty index, then applying
all \(R\) baseline increments as one batch. No full baseline rescan is
needed after an edit. This compares to rebuilding the static forest
audit after each accepted change, not to all possible dynamic linear
solvers.

## Replay and scope

Run `python3 replay.py` beside `dynamic_forest.py`. Controls use small
prime fields and synthetic indices only. The independent comparator
assembles the original epoch-coefficient and secret columns, then
compares ranks by column elimination, without contraction, local caps
or the affine projection routine. It checks 8,640 snapshots in 270
forests, 13,770 increments/decrements with duplicates and both directions
of feasibility change, and the full 4,096 Gray-code states for two
epochs and four slots per bank. Three 4,096-epoch path, high-degree
star and balanced fixtures also check 175 explicit outcomes each.
The reset bound, port width and memory claims are analytical, not
benchmarks. Topology changes, off-forest links, side channels,
real-world erasure, KEM changes, deployment, and Lean are out of scope.
