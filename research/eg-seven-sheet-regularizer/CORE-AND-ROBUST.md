# Exact reductions for genuinely symmetry-breaking regularization

Let the immutable graph be the seven-sheet cyclic lift of the weighted K4
with edge lengths (1,1,2,2,1,29) and zero star gains. There are thirty
quotient positions of degree two. Write d for the deck translation. A simple
cubic completion on these same vertices is an arbitrary perfect matching M
on the 210 degree-two vertices, with no edge already in the lift. The target
for this finite result is avoidance of all of C4, C8, C16 and C32.

## Full-orbit core

Call an edge orbit full if all its translates lie in M. An orbit contained
in one quotient position is not possible: a nonzero shift on seven sheets
gives every vertex in that orbit two incident edges. Every other full orbit
is a seven-edge perfect matching between two position fibers. In particular,
the full orbits of M are a partial matching of the thirty quotient positions,
not necessarily a perfect matching of them. Every unary, binary or higher
literal-cycle witness excluding a partial collection of full orbits is valid
inside M regardless of how the unused fibers are paired.

This gives a finite search with a discard branch: for a currently uncovered
position, either select one allowed incident orbit or discard that position
from the core. If fewer than twice the required remaining orbit count of
positions are left, the branch is impossible. Atomic pruning uses only
validated literal cycles. The first two edges in every larger clause need not
identify a singleton deletion; pruning a whole clause, or its last remaining
member, is sound.

For gains (1,1,5), a 14-orbit core would cover 28 of the 30 positions.
The independent exact replay excludes every such core in 40,983 nodes
(with the first literal-witness replay, counting impossible discard calls). Use the already validated 1,842 unary and
448,027 binary primitive witness cases of this starter, together with the
2,101 retained higher literal witness cycles. A larger core would contain a
14-orbit core. Therefore any target-free arbitrary cubic completion on
this starter has at most 13 full orbits: at most 91 of its 105 matching
edges lie in full orbits, and at least **14 individual matching edges**
lie outside those full orbits. This is stronger than merely excluding
all deck-invariant completions but does not rule out all completions.

There is also an intrinsic symmetry-defect consequence for (1,1,5).
After removing the full orbits, each remaining position fiber has all seven
of its vertices still to be matched. A single incomplete orbit to another
fiber covers at most six of them, and a single within-fiber orbit covers
an even number. Each remaining fiber therefore touches at least two distinct
incomplete orbits. Every orbit touches at most two fibers, so the at least
four remaining fibers imply at least four incomplete edge orbits. In each
such orbit every nonidentity deck shift changes the selected subset: a proper
nonempty subset of a seven-element regular orbit cannot be invariant under a
generator. Hence for every nonidentity deck translation d^j, a possible
target-free completion must satisfy `|M \ d^j(M)| >= 4` (at least eight
edges in the symmetric difference).

## Deletion-robust orbit clauses

Fix a candidate deck-invariant completion L and a literal target cycle C
present on a support of its matching orbits. Within each support orbit O,
index its seven edges e_x by deck shift, and let A_O be the set of indices
occurring in C.

For an edge e_x in that orbit, its removal intersects exactly the translates
d^t(C) with t in x - A_O. Thus r deletions from L can kill every translate
of C only if r sets of the form x - A_O cover Z/7. No deletion outside
the support orbits can affect these cycles, because all immutable edges
remain in the graph. If these translates cannot be hit by r deletions,
the witness is valid as a clause against a hypothetical completion M with
|L \ M| <= r. Additional edges from M cannot remove intact cycles.

For r=3, a literal independent checker tries all triples of seven-bit masks
x - A_O; even allowing duplicate masks, none may cover all seven shifts.
For discovery, the equivalent minimum-cover DP has 128 states.
A support of size S with all |A_O| <= floor(6/r) is an easy sufficient case;
the exact mask test also permits some larger multiplicities.

For both minimum starters these independently replayed clauses exclude every
simple invariant completion as a radius-three reference:

| Chord gains | Robust unary cuts | Robust binary cuts | Retained robust literal higher cuts |
| --- | ---: | ---: | ---: |
| (1,1,3) | 1,812 | 456,841 | 642 |
| (1,1,5) | 1,812 | 459,723 | 0 |

The compact robust clauses were generated on the weighted quotient but every
binary exclusion is checked independently by ordinary simple paths in the
literal 238-vertex lift. Every unary and higher witness is checked by
constructing its actual seven translated edge sets and enumerating whether
three actual matching-edge deletions can intersect them all. The matching
search then excludes all reference completions in 3,818 and 390 nodes,
respectively (not counting impossible discard calls).

A target-free completion therefore cannot be reached from **any** simple
deck-invariant completion by changing at most three of its matching edges.
In particular, a single alternating cycle exchange of length four or six
cannot produce a target-free completion.
This edit-neighborhood statement takes the invariant reference to be
arbitrary, not an optimal local solution or a known target-free candidate.

To regenerate and independently replay both the robust proof and the 14-core
proof, run:

~~~sh
bash replay_noninvariant.sh
~~~

The screens are independent and finite. They do not rule out all arbitrary
completions or establish an Erdős–Gyárfás counterexample. No Lean verification
is claimed.
