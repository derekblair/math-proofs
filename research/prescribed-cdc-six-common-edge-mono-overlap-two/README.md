# Common edge: (1,5) versus overlap-two (4,4), any five-arm profile

In a robust six-mark no-flow tree, consider a common edge whose
two exterior arms at one endpoint partition the marks into
(1,5), and at the other form a (4,4) pair with overlap two.
All four supports are proper and their unions both cover
all marks, so the common Steiner intersection is exactly this
edge. We exclude this case for **any** profile of the five-arm.
The prior exact four/five-mark catalogues and the robust
unconstrained-relative five-mark theorem are used. The latter
rules out a pure pair period in any actual rooted arm by merging
and restoring its pair.

Contract the monochromatic exterior arm to one leaf, label 0.
At the overlapping endpoint there are precisely two relative support placements: label 0 is either shared or exclusive. Exchanging the two 4-arms does not create a third shape. With labels indexed 0..5 their opposite support pairs are (15,51) and (15,54).

For a thin five-arm compile its exact physical left endpoint
by putting the mono leaf at color 2, the five-arm at stem 3,
and taking the global swap 2↔3. The opposite endpoint uses
the exact overlapping (4,4) profile compiler: choose its two
outer stems 2 and 3, rotate each local profile, XOR all
loads (including at the shared mark), and again take both
global choices. The exact same palette and cut constructor
was independently checked in the single-overlap and mono
common-edge kits. First test pairs against conservative five-arm or four-arm lower cohorts and six cut caps; 2,034 and 1,148 such relaxations remain color-disjoint. Use all paired cuts on these lower cases, and for each survivor restore the four-arm cohorts exactly, omitting the independently verified full pure-K cases. This examines 10,539,076 and 4,799,525 exact pairs. Of 178,336 and 95,262 exact color-disjoint pairs after singleton gates, none passes all cuts.

For a rich unknown five-arm, use the previously verified
exact mask inverse for a known opposite endpoint and the
single mono leaf. Specifically, a permissible normalized
five-arm point does not match the opposite profile under
the normalized graft. Global palette symmetry suffices to
check only the leaf-color-2 branch, and intersecting with
the local tau image preserves every actual no-pass
profile. For every paired five-arm cut, require both
placements of label 0 after the mono graft; encode the
constraints by antichains of complements of minimal
demanded clipped pairs. The exact two-terminal scalar
shape theorem adds a further cut gate when the color
mask excludes a scalar value over a terminal split.
This is the same inverse checked directly in Python
for the previous mono-mixed proof, on the independently
verified overlapping endpoint compiler.

To avoid a giant exact rich-target scan, first replace each
known 4-arm opponent profile by a same-support lower
stencil with upper cut envelopes. This gives 5,053 permissive
rich root masks. The reverse process follows the unique
possible rich-child path to a first rich birth; two rich
children would give a full profile and already solve the
object. Use known same-support lower color stencils for
thin side branches with paired upper cut caps. Invert
each fork universally, and progress from larger to
smaller color masks with equal-cardinality saturation.
Direct root testing includes V-only births. If a real
five-arm can fit, its actual first rich birth must
appear in one of the canonical reverse states with a
passing colour and conservative paired cut gate.

The coarse test is not conclusive: it has 213 surviving
terminal states under relaxed opponent data. We **mark
every** surviving state and every ancestor in the reverse
search graph, allowing any edge for the reachability test
even when its cut envelope might be too weak. This can
keep extra roots, but cannot omit an actual root. The
implementation marks every terminal success (not just
the subset of literal witnesses printed to the optional
diagnostic file). Its full reverse-graph predecessor
search retains 124 canonical initial roots, 7,470
literal orientations. To refine an exact opponent,
recompute the lower counterpart from the deterministic
201-cohort assignment; only lower mask roots retained
by that ancestry may still matter. Restore all exact FOUR-BY-FOUR cohort products that belong to the viable lower cases, except established full pure-K cases, and regenerate the exact opposite endpoint targets. The numbers of viable lower masks are 1,103 and 391 at the two shapes.

The final pass checks 11,455 exact literal root targets.
It visits 4,040 reverse states and performs 2,726,227,325
terminal birth probes. Of 3,551 exact color containments,
none passes the paired cut tests, neither direct nor
inherited. Thus no lower approximation is presented
as a counterexample or as the final negative proof.

Run the exact source-only replay with adjacent prior
four/five-mark source packets or supply their exact
joined hashes (five then four). The finite terminal
computation is C++ with previously checked literal
profile controls and ordinary Lean local reverse-cut
arithmetic. Endpoints with two non-mono arms and an exterior five-arm at either end are outside this scope except where independently proved. No result on longer common cores is claimed.
