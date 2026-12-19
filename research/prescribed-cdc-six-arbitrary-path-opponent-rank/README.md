# Using the opposing profile as a factor in the path contact test

This is a sufficient marked-tree flow criterion for an arbitrary
length path. The incoming profile must contain a full H or V line.
Fix the normalized stem A. H lines have a fixed low anchor with
every even high variation, and V lines a fixed high anchor with
every even low variation. Along the path, for each off-path
rooted arm Q_i, the full direction flips and its guaranteed
anchor set adds the low projection of Q_i by XOR. This is the
previous arbitrary-path line recurrence, also checked here.

At the last stem, comparing carried H against the opposing rooted
profile O requires contact with low(O); for carried V, use high(O).
Thus instead of insisting the carried anchors alone fill the
whole parity coset, put that one opposing projection in the XOR
sumset as an additional factor. The seed anchor is a member of
this sumset exactly when there is a contact with the guaranteed
carried slab. The parity of this sumset agrees with the initial
anchor because each off-path low factor has odd parity and the
line direction flips at every fork. If the combined factors
supply a full basis of the even difference space, their sumset
contains the seed anchor, hence gives a flow.

## Compound support and a linear path scan

Each off-path low projection difference space is E_S, the
even space of its support S, by the supported-group scalar
lemma: compress any proper nonempty submask of S into one group
and the rest into another; raw B,C provide both possible low
bits at that group. The same describes the opposing low projection.
For opposing high, if its two child supports are U,V, the exact
fork identity is high(O)=low(U arm)+low(V arm); the simultaneous
B/C flip preserves high. Thus the high difference space is
E_U+E_V. At an opposing leaf the high difference space is zero.

Represent the high opponent as **one** factor with blocks U and V.
In a mark partition the factor crosses precisely when either
block meets multiple parts, but is counted only once. All other
factors have a single block. The partition rank formula remains

    min over pi [ k - number_of_parts(pi) + factors_crossing(pi) ].

Here the rank is the maximum number of independent ACTUAL
differences from distinct profile factors, not a claim of equality
with whole sumset size. To see that the earlier Rado argument
extends, for a subset I of factors connect the labels within
each of their blocks. The union dimension is k minus the resulting
component count. Every chosen factor is internal to its component
partition. Conversely for any partition, take all factors whose
blocks each lie inside a part; their component partition refines
the given partition. The two minima agree by these two directions.
A split into two blocks does not give two independent choices
from the same projection. A literal exact control distinguishes
rank four for three full-support off-path factors plus one such
split high opponent from an incorrect rank-five split count.

Given a directed seed edge, scan all continuation edges in a
single DFS. Compute rooted supports once. For each of the B_k
mark partitions maintain the tally of off-path crossing factors
on the current path. Recurse into one child by adding the other
child's ordinary support tally and flipping the current direction,
then undo that addition on return. At each edge add the appropriate
opponent factor tally before taking the minimum. Precomputing the
crossing table for support masks makes the scan O(B_k times
the number of tree vertices) after support extraction, i.e. linear
at k=6. This is an exact scan for this sufficient rank criterion,
not an algorithm deciding existence of a flow in general.

## Bounds on genuinely long common cores

Assume the directed seed edge lies in the common intersection
of all k label Steiner subtrees. An edge of that common core has
all marks on both sides. At a core vertex of degree three within
the core, the off-path arm of a continuing path therefore has
full support. A full-support opponent's low difference span has
dimension k−1; its high span is k−1 if its two child supports
overlap, and k−2 if disjoint. In particular for six marks it
supplies a nonzero difference in either final orientation.

Four full-support off-path arms, together with the opponent,
therefore give a full-rank set: choose one nonzero opposite
difference, then extend by one independent difference from each
of the four full-support factors. Thus if a seeded six-mark
instance has no flow, its directed common-core continuation
has at most three branching sites on any path. Contracting
degree-two corridors gives at most seven branching vertices
and at most eight far leaves on that side. No bound on lengths
of the intervening corridors is asserted.

If the seed has TWO distinct anchors in the same direction,
choose their nonzero difference as a separate factor.
The full-support opposing projection has rank at least four,
so choose its difference independently of the seed one.
Three full-support off-path factors can now extend to rank
five. The corresponding seeded noflow side has at most two
branching sites per path, at most three branching vertices
and at most four far leaves. One H anchor and one V anchor
are not interchangeable with two anchors of a fixed type.
These conclusions are conditional on the seed; they do not
resolve all six-mark instances.

## Checks

Ordinary Lean checks both path-anchor updates, arbitrary path
induction, the exact high-projection identity, and the XOR
contact alignment. The independent-representative rank theorem
used above is the previous written proof of the vector form of
[Rado (1942)](https://doi.org/10.1093/qmath/os-13.1.83);
the underlying support partition rank is classical, see the
[Frank--Király--Kriesell report, §2](https://egres.elte.hu/tr/egres-01-02.pdf).
The new use here is actual colour factors and the core
branch bounds, not a claim about originality of the matroid rank.

Independent literal profile enumeration checks 252 compound
factor ranks, 44 exact full physical path contacts, and 128
exact physical branch-bound controls (both final directions
and one- or two-anchor seed types). The efficient DFS is
checked against complete direct path rescans at 4,568 candidate
stem edges over 80 root/direction choices. The negative
double-counting control is about the rank certificate, not
a graph without a flow.
