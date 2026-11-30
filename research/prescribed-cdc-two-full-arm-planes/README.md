# Two full side branches supply four independent directions

Given two actual six-support rooted marked trivalent branches, each with
stem A, one can independently choose proper Klein-four edge colorings
of the two branches so that their completed bichromatic B/C leaf paths
supply four independent marker-pair directions. Consequently, after a
genuine full/full seed, **two** further full off-path branches suffice
for the prior rank-four quotient contact theorem. In particular no
three common-core branch sites can lie on a path in a no-flow quotient.
The six-mark conjecture itself is not resolved by this restriction.

## Actual path switches and the finite obstruction cone

The B/C edges of an ordinary coloring are independent leaf-to-leaf
paths, except for one open path ending at the stem if its color is B
or C. Swapping B and C along a completed path preserves all local proper
colors and the high load pattern, and changes the low load by the even
word e_i+e_j for the two endpoint marks i,j. If i=j this change is zero.
Two distinct nonzero pair directions are linearly independent.

Track the family of attainable completed-pair summaries with stem A
(closed), and with stem B or C (open), keyed in the open case also by
the mark at the other endpoint of the open path. The two non-A stem
choices are equivalent under the B/C interchange. At an A-stem fork
the root joins the two child open paths, introducing that endpoint
pair, and all other completed paths survive. At a non-A-stem fork one
child is open, the other closed, its single open endpoint survives,
and the completed lists are united. A leaf has an empty completed list
and its own mark as the open endpoint.

For the ordinary rank-two test, compress completed lists into the
empty list, a unique nonzero pair, or a success symbol if two different
nonzero pairs occur. For the prescribed crossing version (relative to
a fixed mark bipartition), compress lists with no crossing pair into
empty or at least one nonzero noncrossing pair. Otherwise keep the
unique crossing pair, or a success symbol if there is another distinct
nonzero pair of either kind. These are exact congruences for list union
and for the required predicate. Within each fixed endpoint class or
closed class, success dominates all alternatives, and any nonempty
alternative can replace the empty one. This dominance preserves
existence of future success because completed lists are only extended.

An open failure (no successful coloring) forces **each child to fail
both open and closed**: otherwise choose that successful child gauge
in one of the two possible open-parent modes, and the other child has
at least one coloring in its required gauge. Thus recursively generate
only both-fail states N, and all open-fail O parents of such states.
An A-stem failure similarly forces both children to be O, whose
possible paired forks are then checked exhaustively. The tables
explore all label placements, or all placements preserving the
prescribed cut (cut sizes1,2,3 after complement and relabeling).

The ordinary checker obtains maximum closed failure support four.
Every one of its six relative failure rows of support four has two
disjoint support-two children, and this situation genuinely occurs:
the literal tree ((0,1),(2,3)) has no plane, whereas (0,(1,(2,3)))
does. The crossing checker finds no closed six-support failure for
any of the three cut sizes. A separate literal Python oracle colors
actual edges and traces actual B/C endpoint paths in 1,722 rooted
shape/partition controls, including the 42 planar six-distinct-leaf
shapes, and tests both support-four controls.

## Pairing the two physical planes

Let the two offarms be U and V, both six-support. If V's two root
children have overlapping supports, choose any rank-two A-rooted
coloring in U. Otherwise choose U's plane with a pair crossing V's
root bipartition (the exact crossing result above). In either case
coalesce the two marker pairs of U's plane. These edges create
exactly four groups, and the resulting even-word quotient has kernel
equal to U's two-space, an ordinary finite Lean certificate. In the
coalesced physical branch V, the root child supports overlap (an
already-common label remains common, or the chosen crossing pair
creates a common group). Thus V cannot be a support-four failure;
it has an actual coloring with two independent coalesced path
directions. Use the same edge coloring on uncoalesced V to lift them.
The two lifted directions are independent modulo U's plane, so the
four directions together have rank four. All four switch decisions
are independent: within each arm the chosen B/C components are
disjoint paths, and the arms are disjoint physical rooted subtrees.

At each of two later full offarms along a common path, take their
two switch directions in the same output axis X, using the prior
backwards persistent-axis palette walk. This gives precisely the
rank-four variation used in the existing conditioned-projection
contact theorem, even though it is realized by two arms rather than
four arms. That theorem uses the full/full seed quotient marginal
size at least54 versus the opposing branch at least11 in 64 states.
Contact follows independently of ambient robustness.

## Consequence for the conditional kernel

Any connected branch-vertex tree B having at least three vertices
contains a path with three branch vertices. Take the first as a
full/full seed and the two later ones as the two full offarms of the
preceding result; choose a terminal common edge with full opposing
branch. Then the tree has a flow. Hence B has at most two vertices
in a no-flow tree; no earlier path/tripod classification is needed
for this conclusion. The reduced I core has at most six vertices
and five edges. Using the fully cut-aware unary and proper-arm
pumping bounds as before gives the conditional order bound

    (6 + 5*1190 + 2) * 21295 * 26 - 2 = 3,298,765,858 < 2^32.

This remains a conditional upper bound on possible robust no-flow
witnesses, not a verified search over the entire kernel.

As a further local gate, suppose a path with two branch sites has one
full side arm and one other support-five offarm missing i. Choose
the full arm's plane crossing the singleton partition at i. Its
coalescing makes the five-support arm touch all four resulting
groups. If that proper arm's two root child supports overlap before
coalescing, they still overlap. If they are disjoint with sizes1+4,
the smaller projected branch still has only one mark. Both cases
exclude the only four-support failure shape and provide two lifted
independent directions. Thus those proper-five twigs cannot occur
along such a no-flow path; the disjoint 2+3 case is not covered here.

## Replay

Run LEAN=/path/to/lean ./replay.sh using C++20, Python 3, GNU tools and
Lean 4.27.0. Regenerate every failure cone and verify it independently
using exact atom sets. Lean checks the finite quotient-kernel identity
and the order arithmetic; the C++ audits are exact external
computations, not claimed to be kernel reductions.
