# Six-mark pair/three sisters with an arbitrary caterpillar third arm

## Statement

Let a physical cubic marked tree have a trivalent vertex at which
one rooted arm has support exactly two marks, another exactly three,
and the third is a caterpillar arm. Here a caterpillar arm begins
with an endpoint cherry and appends a path of arbitrary length with
one monochromatic side twig per fork, each of which may itself be
replaced by a mono leaf. The first two rooted arms may have arbitrary
shape and multiplicity. Assume there are six distinct marks overall
and every cut separating marks has size at least four. Then there is
a proper Klein-four edge coloring with zero load at all six marks.
This is a further three-cherry geometry where the two smaller arms'
supports have sizes two and three, not a general three-cherry result.

## Local exact rooted bases from ordinary forks

At a rooted twig fix stem hue A=1 (the other two nonzero hues are
2 and 3). The exact profile records all attainable marker loads.
Their xor is the stem hue. At a fork the two children have the two
other hues in either order: permute each normalized child load by
a global palette sending its stem to its actual hue, xor the two
vectors, and unite both orientations. A monochromatic twig always
has the singleton profile consisting of its stem color at that mark.
For binary cuts the exact pinned cost uses the point outside the
stem; in each case minimize over the side of the fork itself and
add the cost of crossing its outside stem. Clip at four.

A rooted period under both independent translated hue additions at
a pair of marks solves the original whole robust six-mark tree:
merge that pair, solve the prior robust five-mark case, then use
the actual period on its normalized twig to restore both original
loads. The merged cuts remain valid original marked cuts, and
palette covariance gives this freedom at any actual stem hue.
Thus a hypothetical exception has no literal rooted period
anywhere. This includes any period detected at an intermediate
step of constructing an arm. No syntactic repeated-label test
is substituted for actual profile invariance.

For a fixed two-label set, exact closure from its two leaf types
gives the five profile/cap states from the two-pair sister
predecessor, of which three have full two-mark support.
PairBasis.lean independently proves the arbitrary-depth typed
closure. A full 4-point two-label normalized profile has the
actual pure pair period.

For a fixed three-label set, store the first two loads (16 points)
and the third inferred by sum 1; track all eight clipped pin-0
cut costs (pin 1 is the complementary mask). Build the local
fixed point by trying every rooted binary fork and rejecting exact
pair periods. The left producer and independent validator agree
on 118 labelled states, with 3 monochromatic, 9 two-support and
106 full-three states. The independent Python table generator
uses a separate small packed relation. TriBasis.lean verifies
closure of the literal table with native_decide and proves the
typed arbitrary-depth induction: any finite rooted term with no
period among its descendants belongs to this table. The printed
axiom audit includes Lean.ofReduceBool and Lean.trustCompiler
for that one finite calculation; the C++ and Python regenerations
are not replaced by that calculation.

The two support sets intersect in zero, one or two marks; for
each relative support layout take all 3×106 exact child state
pairs at their actual fork. Among the 954 labelled choices, 587
survive the actual period gate, giving 185 canonical joint
seed states. Seed and closure pin formulas refer to the real two
rooted arms, not a fit-marginal or cut-only relaxation.

## Width separator and actual joins

Orient along the third arm starting from the two-sister fork
toward the exterior cherry. The left initial width is at most
2*3*15=90: three is the maximum normalized two-mark width
without period; fifteen the maximum three-mark width without
period. The right initial width at the far edge is two. If the
end cherry is monochromatic, suppress until it becomes mixed;
this is an exact rooted colour/cut substitution. If it never
becomes mixed, the whole third arm is one new mark. Its single
stem would separate that mark, violating robustness, or the
entire tree would have at most five marks. Thus there is a
mixed right seed.

On any literal separating edge of a no-flow tree, normalized
left and right profiles are disjoint and widths sum to at most
1024. Separator.lean gives the exact finite reduction to one
of (i) an edge with both profiles of width≤512; (ii) an
adjacent jump where the ungrafted left and right profiles are
small but the grafted left has width 513..1022. A mono append
injectively transports each old profile for either orientation,
so width cannot decrease along its construction. No branch
containing a period can be part of a robust exception. Therefore
the width-filtered joint exact closure of the left seeds under
all six mono append labels includes every left needed branch,
without bounding actual shaft length. There are 260,981 such
joint states. The independent literal validator checks all
1,565,886 transitions and generates 588,048 unique overwide
grafts from the small left states. Both state digests are pinned.

Use as right states the 206,628 exact small rooted caterpillar
states from the independently validated all-caterpillars result,
archive SHA256
dece52ae35d88d63b1bb17e0f9e74adba9cb05c751b1d83d8e26046f8f1d11fe.
Check all relative label bijections. The necessary singleton cut
condition is that each of the two independently pinned cap sums
is at least four, for each of the six singleton mark cuts. It is
exact to use a common outside pin chosen on a degree-two
subdivision of the joining edge, because optimizing the pin
does not alter the true cut value. The profile comparison
requires one identical full load record in the same actual
stem gauge; both normalized stems can be assigned color 1
by global palette symmetry. The checker uses all load records,
not just scalar singleton projections.

Both joins finished: 113,933,178 balanced group placements
and 149,484,326 jump placements. Not one disjoint pair remains
after the singleton gates. The complete realizable finite
closure and separator argument prove the statement at every
actual length. Lean does not certify the full C++ pairing scan
or the entire physical graph argument.

## Replay

Use little-endian C++20 and Lean 4.27:
`LEAN=/path/to/lean bash replay.sh /path/to/extracted/caterpillar-packet`.
The right binary may instead be supplied as CATERPILLAR_DATA
and is always checked against its pinned digest; its default
source regeneration uses the predecessor's closure.cpp.
All source and log data are manifest checked. Use a TMPDIR
with at least 220 MiB free. Setting INDEPENDENT_JOIN=1 runs
the slower, differently indexed exact antichain checker after
the primary replay; primary validation does not depend on it.
