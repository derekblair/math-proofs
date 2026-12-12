# From an abstract robust marked tree to a physical snark

Let T be a finite tree with degrees one and three. Partition its leaves
into k ≥ 2 nonempty marks, and identify all leaves of each mark to
form a quotient H. Assume every edge cut separating any nonempty
proper set of marks from the others has at least four edges. This
note shows that H has a nowhere-zero 4-flow if and only if the
contraction associated to an explicit physical cubic expansion does.

In particular, an abstract robust no-4-flow example with five marks
would give a snark witnessing the positive direction of
[Hoffmann–Ostenhof–Zhang–Zhang Problem 5.1](https://doi.org/10.1016/j.ejc.2019.06.006).
Using the [2,324-vertex abstract kernel](../prescribed-cdc-five-shaft/README.md),
if there is any five-circuit witness, there is one on at most
**4,650 vertices**, even of girth at least six. This is a conditional
bound and an equivalence, not a counterexample or a solution.

## First reduce, then duplicate

Suppress each same-mark cherry: replace its two identically labeled leaves
and branching center by one leaf with that mark on the stem. This preserves
all minimum terminal cuts and exact 4-flow existence, as proved in the
[sibling kernel proof](../prescribed-cdc-five-kernel/README.md). Retain
the resulting tree T0, with no same-mark cherry. Each mark still has at
least four leaves, since the degree of the corresponding quotient
vertex is an upper bound on the minimum cut isolating that mark.

Replace EVERY leaf of T0 by two fresh leaves adjacent to its old location,
retaining the old leaf-to-parent edge as the pair's stem. Let T1 be the
resulting tree. Both twins receive their old mark. This is the inverse of
same-mark cherry suppression, hence again preserves terminal cuts and
4-flow existence.

For a mark whose old leaves, in any fixed order, are l1,...,ld, add a simple
circuit through their twins in the order

    l1(0), l2(0), ..., ld(0), l1(1), l2(1), ..., ld(1).

Let S be the union of these disjoint circuits and let G1 be T1 plus their
edges. G1 is connected simple cubic and G1−E(S)=T1, a spanning tree.
Contracting the circuits merely identifies each mark in T1, so the
resulting quotient has the required equivalence to H.

## Cyclic edge connectivity

Suppose a cut with both shores cyclic has size at most three.
Since the union S is even and T1 is connected, the cut uses either zero
or two S-edges. If zero, each mark circuit remains on one shore. Both
shores must contain a mark circuit because T1 is a tree. The cut then
contradicts terminal robustness in the duplicated marked tree.

If two S-edges cross, exactly one tree edge crosses, so the shores
are the two components of T1 after deleting that edge. If the edge
is a new twin leaf edge, one shore is a singleton and acyclic. For
any other tree edge, each twin pair stays together on one shore.
In the prescribed order for a split mark the binary shore sequence
repeats twice, and each circular copy has at least two changes.
Consequently any split mark has at least four S-edges crossing,
a contradiction. Thus G1 is cyclically 4-edge-connected. It is
bridgeless as well: in a cubic graph each side of a bridge would
contain a cycle, by the degree-sum formula.

## Girth and order

A simple cycle wholly within S has length at least eight. There is
no cycle wholly in the tree. A cycle with at least two nonempty tree
runs has length at least six, since each tree run connects two
different leaves and has at least two edges, interspersed with
nonempty runs in S. A cycle with a single tree run has its endpoints
on the same mark circuit. Twin siblings have tree distance two
but their circuit distance in either direction is d≥4. If the
endpoints have distinct old origins, those origins have distance at
least three in T0 (no same-mark cherry), so the new tree run has
length at least five. In every case the cycle length is at least six.

If the original quotient has no 4-flow, then G1 is not
3-edge-colorable: any coloring by the three nonzero F₂² values
would provide a 4-flow, and contracting S would retain a nonzero
flow on all remaining edges. Thus G1 is a snark with these stronger
girth and connectivity properties. Conversely any physical
Problem 5.1 witness has robust marks, since a cut separating any
two groups of prescribed whole circuits has cyclic shores.

A trivalent tree on n vertices has (n+2)/2 leaves. Duplication adds
two vertices per old leaf, so the resulting graph has 2n+2 vertices.
In the five-mark case the kernel n≤2324 yields 2n+2≤4650. Suppressing
same-mark cherries before duplication can only reduce n. This reasoning
also applies to the more general first-failing-k kernel.

A mathematical peer suggested testing physical realization as part
of the five-mark search. The paired traversal argument above is
written out and checked independently here; no assumption about arbitrary
cycle orderings is needed. The geometry is a written proof, not
end-to-end Lean. The literal control checks girth, all physical cuts
of at most three edges, and both directions of a fixture flow lift.

## Reproduce the fixture

The Python tester verifies a literal 78-vertex paired-traversal
expansion, exhausts all physical deletions of at most three edges,
and checks a literal 4-flow lift and projection. A separate C++ tester
also checks the deliberately bad adjacent-twin ordering on the same
tree: it has girth three and twenty cyclic three-edge deletions. Thus
the choice of circuit order matters.

    sha256sum -c SHA256SUMS
    python3 verify.py | diff -u EXPANSION.log -
    d=$(mktemp -d)
    c++ -std=c++20 -O3 expansion_check.cpp -o "$d/check"
    { python3 expansion.py twin | "$d/check";
      python3 expansion.py adjacent | "$d/check"; } | diff -u ALTERNATE.log -

No historical priority or exhaustive search at the order bound is claimed.
