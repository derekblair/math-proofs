# Six marks, one common edge: mono/five against four/five

Let a trivalent tree have its leaves identified into six nonempty marks.
Require every cut separating marks nontrivially to have size at least four.
At the two ends of one tree edge, assume the proper exterior supports
partition as (1,5) on one end and cover as (4,5) on the other, and each
end has all six marks. This is one scoped geometry in the larger
prescribed-cycle-double-cover work; none of the tests establishes
arbitrary six-mark flow or says every input cap row is realizable.

Normalize the singleton label to x=0. The right four-support arm contains
y, the marker omitted by its adjacent five-support arm. When y=x there
is one orbit. Otherwise y=1 and the four-support set does or does not
contain x. The three representatives (omitted label, support mask) are
(0,15), (1,15), (1,30), computed in an exhaustive ordinary Lean orbit
test. Both ends support all labels and none of the four exterior arms
supports all six. Hence the common intersection of the six Steiner
subtrees is exactly the displayed edge.

## Reduction to classified profiles

The source uses the existing exact old-four and five-root lower-profile
catalogues and the proved rich-ladder cover. A genuine pure-pair
stabilizer first allows merging two marks, solving the five-mark quotient,
and restoring the two loads. H denotes a full old horizontal line and
V a full old vertical line. If both five-support arms have H, at the
mono endpoint its H promotes to a full six-support V, and at the
non-mono endpoint an H promotes to a full six-support H. They intersect.
Otherwise at least one of the two five arms is finite and has no H.
It can be thin or one of the classified V-only finite rows.

Fix central color A; swap B/C globally if needed to give the singleton
color B. Encode each old-five load in 256 slots. For each four-arm load,
form the other endpoint's physical vector. At label 0 the vector must
read B or C to match the mono endpoint. B decodes directly and C after
conjugation. To test the other unknown endpoint, take the literal
preimage, even when the map of residue loads is not bijective.
The complements of both tau-related matched words are the exact
possible disjointness mask. The independent 768-row Python control
checks both directions and all three support patterns in full physical
vectors and paired caps.

Every cut keeps its two coordinates together. For a projected old-five
cut, both placements of the omitted mark must permit the same available
upper pair. The cut table computes simultaneous lower demands on that
pair; empty requirements or unattainable singleton scalar projections
cannot occur in a robust tree. Raising caps and enlarging allowable
masks may create computational candidates, never discard a true one.

With the same omission, x occurs in only the mono branch and the
four-support branch; the latter must give cost at least 3 at x when
its virtual parent is on the other side. Of 9,011 labelled four-support
rows, 1,612 can attain that bound. Their subset-minimal color stencils
number 54, and there are 201 stencils without the singleton restriction.
Assign original rows to a largest contained stencil, ties by code,
and raise the paired caps over each exact owner cohort.

For both thin five arms, first use the 17,595 labelled thin minima and
associated cap envelopes. A trie checks only necessary stencil inclusion;
each survivor is then compared against the exact 298,615 labelled
thin rows with transported cap frontiers. Full restoration uses precisely
the original exact profile rows of the selected known-five and four
cohorts. For geometry tags 15,79,94 the restored test covers 8,955,648,
1,524,291,258 and 143,562,450 color probes respectively; all of the
1,944, 29,543,585 and 295,699 disjoint outcomes fail a necessary
paired-cut condition.

## Rich cover and replay

Choose one known finite no-H five-arm and include both choices of direction.
All 120 old-mark relabellings are rendered, compressed only by the exact
role-preserving subgroup with all cap ties raised. The rich envelope
follows the finite one-rich-child reverse cover up to first birth.
The paired-cut inverse and atom bitsets use exactly the same signed
bound logic as the all-thin case. For efficiency, batches of 64 literal
birth proposals are indexed by every forbidden load. A direct control
recomputes entire selected batches. Subset and demand monotonicity
are verified in ordinary Lean. A cap-stabilizer check verifies that
deduplicated literal births have the same caps in all equivalent
labellings.

The coarse stage generated 1,022,291 provenance rows for 34,216 literal
root masks. It had 28,874 reverse states and 11,473,866,744 logical
literal birth proposals; 223,228 containments allowed 115,342
root-cap checks in 80 roots, no advected ones. Reverse marking starts
at the exact cap-compatible births and retains all predecessors on
the conservative color graph, without a cut restriction on the walk.
Any true obstruction must consequently start at one of these marked
initial masks. All 445 such raw provenance rows restore 36,813 original
four-arm owners; the refined mask is checked a submask of the original
coarse mask, and 4,802 gated rows give 1,080 distinct masks. The refined
reverse cover has 1,410 states and 1,033,032,897 logical birth proposals;
all 420,659 exact color containments fail the paired cuts, including
all advected demands. Direct terminal bitmap checks cover 9,486 coarse
and 974 refined blocks of up to 64 births each.

The complete source replay regenerates every intermediate from two
SHA-256-pinned products of the four-mark and five-root source recipes.
Use `./replay.sh FIVE.txt FOUR.txt` (C++20, gzip, Python 3 and Lean 4.27).
The graph theorem uses finite C++ replay and dependencies; Lean here
checks the local orbit and dominance implications, not the complete
graph theorem.
