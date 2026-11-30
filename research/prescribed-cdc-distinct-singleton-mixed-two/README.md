# Different singleton ends, two-mark middle, mixed rich/thin

Take a robust six-mark trivalent tree with two common edges and
both endpoint partitions (1,5), whose singleton marks differ.
The middle arm has exactly two marks, and exactly one exterior
five-mark branch is rich (has a complete normalized H or V
line), the other thin. This packet proves it has an exact flow.
The companion two-modes packet establishes both-rich and
both-thin. No tree size bound is used.

Fix the thin five-arm. Choose its singleton as mark 1 and the
opposite singleton as mark 0. There are four relative support
roles for the middle pair: {0,1}, {0,2}, {1,2}, {2,3}.
Among the exact canonical fixed-side thin rows of full support
five, there are respectively 5, 20, 20, 30 ways to distinguish
the opposite singleton and when applicable the shared middle
labels (unordered if both are shared). All other relabelings
are simultaneous and have no extra effect on the proof. The
phase counts are 16,285 / 65,140 / 65,140 / 97,710 environments.

Reroot at the unknown rich five-branch. Graft the fixed exact
thin branch successively with its omitted singleton, the middle
twig, and the other omitted singleton. A real two-mark middle
always contains the exact rooted two-leaf cherry color profile
(B/C at one label, with the other complementary). The paired
cap envelope uses the per-mask two-coordinate Pareto union of
the three nonperiodic two-mark types; pure periods in any
original arm already solve the graph by merging a pair and
restoring the ordinary robust-five flow. Combining a color
subset with independently inflated cut caps can only introduce
spurious no-flow candidates. The inverse target is the
complement of the exact zero-load fiber at the rich arm's
absent mark, in this permissive environment. Check all 31
true global marker bipartitions, both pins, including both
placements of that absent mark. The scalar cut recovery table
gives a sound upper cap on the true rich arm from T; never
discard a real profile because of an artificial marginal.

The demand-first backward checker follows each feasible target
toward the first rich birth. Its invariant is containment of
the entire carried profile plus a necessary paired cut demand.
Two rich children would force full color support (and hence an
excluded pure pair period). A real rich lineage has at most one
rich child and a thin sibling; if a rich child exists the parent
has an H line. A sibling is safely represented by a contained
stencil and upper cuts. For every attainable stencil point,
subtract its recoded load and intersect inverse color requirements;
push the paired cut cap requirement backward by the inverse
min-plus rule. Recurse only when the updated gates are possible.
If a state gains new cut demand options propagate it again.
This worklist is a finite monotone iteration and includes every
actual valid ancestry; the optional scalar check only bounds
the true cut pair from above using the target's larger scalar
sets. Mark relabeling and antichain over-approximation can only
introduce false candidates. At the final scan index all actual
first rich birth records by one required line anchor and exact
profile width; a birth fitting a target cannot be larger, so
these indices exclude nothing. Exact profile containment and
all paired cut requirements are tested on every remaining row.

The combined root targets of the first, third and fourth roles
total 22,381, yielding 8,503 closed reverse states. A
width-indexed scan makes 1,044,555,365 candidate probes and
finds 7,514 exact color fits, no viable paired cuts. The
second role has 37,589 targets, 11,924 closed reverse states,
1,502,875,826 birth probes, 5,148 exact color fits and no viable
paired cuts. Both runs finish with zero ghosts. All exact data
are imported from the published ordinary five and four cap
predecessors and pinned by digest. Lean checks the local cut
inverse and pullback rules; the large exact census is C++.

Replay: LE=/path/to/lean ./replay.sh [exact four cap table]
[exact ordinary five profile file or pinned Vertical-Terminal archive].
With no inputs it regenerates from adjacent repository's pinned sources.
