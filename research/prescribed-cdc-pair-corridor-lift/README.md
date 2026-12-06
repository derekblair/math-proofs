# Pair-supported corridors: geometric localization and a direct merge lifting

The target remains the robust six-mark tree quotient with two
common-core branch sites. These are additional exact sufficient
conditions for a flow, not a complete treatment of the corridor.

## A favorable outer arm forces at most one nonmono support type

A favorable full outward arm at a branch site means either its two
top children have overlapping support or their disjoint supports
split 1+5. Start at the other branch site's genuine full/full seed;
use that outward arm as a selected offarm on the way to the other
full opposing outward branch at the favorable endpoint. All proper
offarms on the connecting common path may be used independently.

Take the set of all attainable individual nonzero pair differences
from B/C leaf-to-leaf paths in a proper arm with A stem. This set
spans the entire even subspace on its support. In fact every
such difference is supported there, and each possible high word p
is a sum of the individual pair directions in its actual proper
coloring (a B/C leaf is counted at a path endpoint). The previous
exact scalar-span lemma produces the full even span from these
high words, proving the claim.

If two distinct connecting offarms supply independent such pair
directions, coalesce their two pairs on the six marks. The favorable
full arm now supports all four groups and cannot be a plane failure:
its overlapping root supports still overlap, or if they were 1+5
the smaller projected root support still has only one group.
Use the already-verified exact support-four failure characterization:
a rank-two failure has disjoint top 2+2 supports. Thus the favorable
arm supplies two more physical switch directions independent modulo
the first pair directions. Choose all four along the persistent
output axis by the prior conditioned contact theorem, and the
quotient flows.

The same argument works if ONE proper offarm already supplies the
two independent directions in a single actual B/C path plane.
Therefore in hypothetical no-flow, with a favorable outer arm,
either there is at most one nonmono proper offarm on the connecting
corridor or every nonmono offarm has precisely the SAME two-mark
support. Indeed any two distinct nonmono offarms of different
two-mark support, or one of support at least3, have independent
choices by the span argument. In either case a proper support-four
twig cannot supply a plane: it must be the genuine failure shape
with disjoint top 2+2 and then two separately monochromatic children
in each side. Arbitrarily interposed mono attachments anywhere in
the corridor may use any of the six labels; this is not a claim that
the whole corridor supports just two labels.

## A contiguous pair-only block with two actual pair twigs closes

The next lemma is independent of the favorable-arm assumption and
of the two-branch geometry. Let a contiguous block of at least
three internal vertices on a path have every offarm supported
within {i,j}. If at least two of those physical offarms use both
marks, the robust six-mark quotient has a flow. The remaining
offarms in the block may be mono i or mono j.

Merge marks i and j, which cannot decrease robustness, and use
the established robust through-five flow theorem. Keep the two
nonzero boundary trunk-edge colors fixed. Recolor the block trunk
by any walk on the three nonzero colors, with adjacent trunk colors
different: at each vertex the offarm stem color is exactly the
XOR of the preceding and the following trunk colors. For any
prescribed color of that stem, the physical arm can be colored
recursively. Since the block's markings are all one merged label,
its aggregate contribution telescopes to the fixed XOR of the
two boundary colors; all other marked loads are unchanged.

Given two tracked transitions amid such a block, use gaps of
unselected transitions before, between, and after them. A gap of
length0 permits equality, length1 inequality, and any length at
least2 permits every boundary-color pair (already true in two
steps in the loopless triangle, then induct). The finite table in
Corridor.lean verifies all 26 nonzero triples of these gap types
and all 9 external color pairs: the two tracked offarm stem colors
can be made different. The independent Python replay constructs
literal full walks for all 234 cases. A length2 block with equal
boundary colors cannot always do this, also checked in Lean.

Split the merged label back into i and j. The residual defects
there are equal and arbitrary in the Klein group. In each tracked
actual two-mark arm choose a normalized profile point with high
word e_i+e_j, which exists by the exact span lemma, and its tau mate.
This realizes a binary switch along that arm's actual stem color,
while the merged contribution is unchanged. The two distinct
nonzero stem colors span the Klein group, so these actual switches
correct any residual split defect.

A useful separate case is at least THREE tracked same-pair twigs
anywhere along the path, two adjacent. If their stem colors in the
merged flow are already not all equal, proceed to the two switches
above. Otherwise both adjacent twig stems have one color c and
the connecting trunk edge has a different color d. The two outer
trunk edges of this 2-site block necessarily have the common third
color. Exchange c and d on the two twig stems and connecting edge;
at each path vertex the colors remain proper, and the combined
merged twig load is still zero. Restore each actual arm color
with its new stem. The third tracked twig stays at c, so now two
different colors are available for lifting.

## Replay

Run LEAN=/path/to/lean ./replay.sh with Python 3 and Lean 4.27.0.
The exact finite palette lemmas are ordinary Lean reductions; the
physical cut, coalescence and through-five arguments are as stated
above and use the preceding certified results.
