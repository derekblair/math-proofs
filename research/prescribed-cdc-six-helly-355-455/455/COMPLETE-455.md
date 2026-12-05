# Robust six-mark common centers with arm support sizes (4,5,5)

This packet proves the stated support pattern only. Assume every
mark appears in at least two rooted arms, and every cut separating
one or more marks from another mark costs at least four. Write x
and y for the two private labels of the pair of five-supported
arms and t,u for the two all-three labels. The small arm is
supported on exactly x,y,t,u, and the two remaining labels are
common to the large arms but absent from the small one.

A full own-support profile in the small arm solves by merging
its support and restoring individual loads in a smaller-mark
ordinary flow. A pure pair period in any real branch likewise
solves by merging that pair in the real robust tree. We rely on
the previously verified smaller-mark ordinary and FIVE-mark
unconstrained-stem relative load theorems. We never assume a
five-mark fixed-stem relative response.

The case of two large H arms is the separate ordinary-Lean-
assisted near-full two-H theorem, allowing arbitrary third arm.

## Exact color/cut format for the small arm

The prior 2871 exact four-mark orbit states give 9011 literal
full-support, nonfull, no-pure-pair profiles after relabeling,
with 37352 exact colored/cut entries. The output for all
small profiles is expressed in actual stem-C colors, on
x,y,t; the fourth u load is forced by conservation.
For each exact profile, take its componentwise upper cut
costs over realizations. There are 201 inclusion-minimal point
sets among these real profiles. Assign every exact small set
one contained minimum of maximum cardinality, breaking ties
by literal order, and keep all its separate exact color set.

For each chosen class, the union T of all colored members
and its minimum G satisfy G subset actual small profile subset T.
The class cut vector caps every member. These three distinct
objects serve different roles: G is safe for initial *no-match*
permissions; T is safe as a superset for necessary relative
projection screens; exact member sets are restored at the
final root test. It would NOT be sound to apply the relative
theorem to G as if it were the actual small branch.

To match actual load options (x=a,y=b,t=c,u=d), use 64-bit
slices of the large arms at x=a and y=b. They store the two
common labels absent from the small branch, and t. XOR-shift
the t component of one slice by c. Intersection ensures
agreement on the two absent labels and correct sum on t;
the u equation follows from the total A+B+C=0.
The four permutations of the two common pairs suffice for
relative large-arm orientation, since all small exact labels
and their placements are included.

## No large H arm

Each large no-H arm is either thin or a V-only first rich
birth from the prior exact five-profile catalogue. If both
are V-only, see the completed exact reduction in VV455.md:
9 small profile exceptions, 3851 heavy orientations, and
20411721 relative-color variants, no color failure.

If at least one is thin, place that one first. For each of
the 201 small minima, the second arm can fail to match only
if each of its four color-slice words is contained in the
complement of the union of the relevant shifted first-arm
words. This is an exact 256-bit subset query. Index all
literal opposing no-H profiles by first mandatory V column
or a separate thin class, and use a binary membership trie
whose nodes store intersection requirements and maximum
private singleton cut. This search rejects only when an
entire subtree cannot be contained or its cut is too low.
At matched leaves, restore full actual small profiles and
test all root cut orientations with conservative upper
envelopes. All real relatives are covered.

The run handles 78733 thin first orientations and 11842660
exact queries, yielding 2328220 lower-minimum fits then
4290 full member/cut tests; ZERO possible. This completes
the no-large-H case.

## Exactly one large H arm: backward condition then exact refinement

The non-H opposite is a thin or V-only first-birth ordinary
five state. Slot x is now the private label of H. For one
opposite profile and one small minimum G, forbid every H
point that matches an option of G via the exact slice rule;
call the remaining mask M, intersected with its tau image.
A real disjoint H profile lies in M. Require M to permit H.
Use the upper color union T, exact other arm, and maximal M
to test necessary relative coverage after all pair merges.
When forming the full balanced load from these three sets,
both t and u loads are included (u follows by local stem
conservation, not ignored). The six global palettes and
all pure pair cosets are treated exactly as in the earlier
(3,5,5) backwards proof. If this larger load set fails the
relative coverage test, every true subset also fails.

The two complementary cut demands for H use both possible
sides of y. For each local cut in H, the positions of t and
u are already known; add the exact/upper small costs at
the resulting label subset. The lower bound formula,
inverse XOR fork, same-support lower twig assignment,
upper cut cap, and equal-cardinality saturation are the
same as the earlier backward proof (ReverseCut.lean checks
the abstract inverse and cut premises in ordinary Lean).
Two rich five-supported children would make a full profile
that already solves, so the unique rich lineage ends at a
first rich birth. The literal terminal index enumerates
every candidate birth and compatibility with the relaxed
cut demands.

Of 275154 H-compatible seed contexts, 92859 fail the
relative projection; the remaining 182295 become 11813
canonical targets. The exact reverse closure has 41775
masks, 263354850 inverse stencil probes, and 14917548070
literal rich-birth trials, including 6438 exact color
containments. There is exactly ONE cut-feasible relaxed
inherited birth/mask pair, none direct. The saved literal
ghost is not a graph counterexample.

Refine this single birth forward along the incoming edges
of the reverse mask graph. A token represents exactly a
cohort of actual thin profiles assigned to its lower stencil,
transporting all label stabilizers and retaining upper cuts.
For a reverse edge with canonical relabel phi of the child,
inverse-relabel the current full colored child by phi,
then fork with every exact thin profile in that literal token
cohort. Discard if the exact resulting profile is not inside
the parent mask, or its upper cuts fail the parent's necessary
demands. This process is complete for any actual lineage:
the actual thin profile is in its assigned cohort, and its
true exact parent obeys these subset and upper-cut checks.
Saturate upper cut bounds for each fixed state and exact
color set. The result is 3 queue states, 4 allowed exact
fork products, and one possible coarse root H profile of
size 108 in a mask of size 178.

Now reinstate *full exact small profiles* at that root.
Expand all of its 120 theoretical relative label placements,
retaining every realization of the raw root mask/profile
pair. Rescan all 324384 oriented non-H opposite states
and 53989102 necessary singleton-eligible rectangle modes.
Only three raw root-mask contexts occur; in each every
actual small colored member matches the exact 108-point H
half. No color-disjoint root survives, so no cut or relative
check can be needed at the true root. Independent direct
physical-palette Python verifies such a match in every
recorded root case, separately from the packed x/y/t rule.

Combining two H, no H, and one H proves every robust
(4,5,5) six-mark common-center pattern. This is not an
arbitrary six-mark theorem. Full large-state computations
are exact C++; the local finite/structural equations only
are in ordinary Lean here.
