# Six-mark sister-pair arms with an arbitrary caterpillar third arm

## Result

Let a literal cubic six-mark tree have an internal fork with two
rooted arms whose supports are each exactly two marks, and a third
arm whose internal shape is a chain (an endpoint cherry followed
by any sequence of mono side twigs). If every marked cut in the
whole tree has size at least four, there is a proper nonzero
Klein-four coloring giving zero load at every mark. The two
pair-only arms can themselves be arbitrary literal rooted trees,
with no bound on shape or multiplicity.

For an internal tree with exactly three mixed cherries, this
includes the case where two cherries lie immediately at the
topological junction of its three shafts, and also where two
of its shafts have arbitrary length but each corresponding
exterior arm uses only its cherry's same two marks. No closure
claim is made for the remaining three-cherry geometries or the
unrestricted six-mark conjecture.

## Exact bases and the width separator

As in the independently verified caterpillar proof, any literal
rooted twig with an exact two-axis pair translation period solves
the complete robust six-mark tree by merging that pair, solving the
robust five-mark tree, and restoring the two actual loads using
the period on that subtree with its real stem hue. Thus throughout
a hypothetical no-flow tree every subtree is period-free.

For an actual two-mark rooted tree, at fixed stem A=1 its load at
one of these labels determines the other by xor with 1. For any
binary cut between its two labels record the two incoming stem
pin costs, clipped at four. The off/on pin caps of a monochromatic
branch are exactly (1,0) or (0,1). At a fork the exact scalar
profile is the union over the two Klein-four palette orientations
of the children; caps are the two min-plus sums respectively
including a stem cost of zero or one. There are five exact
period-free joint states. Two are monochromatic leaves, and the
three strictly two-mark states are
  * literal mixed cherry: ({2,3}, (1,1));
  * same cherry plus one occurrence of the first label:
    ({0,2,3}, (2,1));
  * same cherry plus one occurrence of the second label:
    ({1,2,3}, (1,2)).

PairBasis.lean checks all 25 possible forks and proves by induction
that a rooted tree of arbitrary depth with no full-scalar rooted
descendant evaluates to one of these five states. A full scalar
set {0,1,2,3} is a genuine pure pair translation period. This
also proves the basis is not bounded by the size of the displayed
literal representatives. Trivial marker splits have the usual
zero/one pinned costs. If the two sister supports coincide,
assign their distinct actual child stem hues. Each contains the
two scalar alternatives differing by its own stem hue (the two
non-stem hues). The independent choices cover all four scalar
values on the common pair, giving a pure period on the fork.
Thus only intersect-once and disjoint pairs remain.

Use the 3×3 possible exact child states for each of those two
relative support patterns. Take their actual fork with both
palette orders and exact pinned cuts. Removing periodic results,
there are 16 labelled seed controls and 7 canonical joint states.
Treat this actual sister fork as the left starting twig and the
third arm's mixed cherry as the right starting twig. A mono
endpoint cherry may first be suppressed because its normalized
single load and all binary pinned cuts are those of the same
mono leaf, and color restoration is exact. A third arm made only
of one mark after suppression could not occur in a robust
six-mark input with all other arms of support two: if its mark
were already among the first two pairs, fewer than six labels
would occur; if new, its single twig stem would separate it,
contrary to robustness. Thus a mixed right seed is necessary.
In the restricted chain shape every intermediate appended twig
is monochromatic and may be represented by its one marked leaf.

Along the third shaft the left width starts at most 18 (indeed
at most two products of child widths≤3), and the right width
ends at two. At any edge of a no-flow tree the two exact profiles
are disjoint, so their widths sum to at most 1024. The previous
width-separator argument gives either a cut edge with both sides
of width≤512, or a one-step jump making the left side overwide
while the right side is small. The latter can be checked by
one mono graft to an otherwise small left half. Since both sides
have nonempty width at least two, only graft width 513..1022
is needed. Separator.lean independently proves the arbitrary
finite width-separator statement.

## Exact closures and joins

The left half enumerator closes both the 1024-point profile and
all 64 pinned cut coordinates (clipped at four) under every
mono append, retaining only widths≤512 and no detected periods.
These cuts are not replaced by support size or leaf counts.
Both finite deletion gates are safe because widths are
nondecreasing under monochromatic append, and actual period
subtrees already solve the whole tree. Thus the least joint
fixed point covers every relevant left shape, including
arbitrarily many repeated transitions. It contains 131,543
states. An independent checker enumerates all local hues and
all actual pins on each of the 16 starting controls, validates
each of the 789,258 transitions (194,291 legal, 439,752 oversized,
155,215 periodic), and independently constructs the same
303,156 overwide grafts.

On the right use the independently verified 206,628-state
rooted one-cherry profile+cut closure from all caterpillars
(main archive SHA256
dece52ae35d88d63b1bb17e0f9e74adba9cb05c751b1d83d8e26046f8f1d11fe).
The exact sorted binary state digest is pinned. Pair all joint
states over all permutations of the six labels. At any robust
join each of the two pinned cap sums is ≥4 for every singleton
marker cut (optimize a subdivision pin on the common stem).
This is only a necessary cut test: on the surviving options
the program checks the full exact color records. Both left/right
roles are kept since the seed families differ. The join skips
pairs with total profile widths >1024, which already intersect.
The primary join covers 54,661,213 balanced and 71,312,562 jump
group placements; **there are no disjoint exact profiles after
the singleton gates**. Thus no maximum original shaft length,
profile sampling, or additional cut assumptions are needed.

## Replay

Use a little-endian C++20 compiler and Lean 4.27:
  `LEAN=/path/to/lean bash replay.sh /path/to/extracted/caterpillar-packet`.
The supplied path is to the main all-caterpillars archive
containing its pure one-seed closure.cpp. All datasets are
regenerated or, if CATERPILLAR_DATA is provided, checked against
its SHA256. The optional independent antichain join uses literal
marker-permutation lookup and direct intersections instead of
the primary inverted right-coordinate index. Ordinary Lean
checks the full abstract two-marker recurrence induction and
the finite width separator, not the C++ join census.
