# Two endpoint-majority gates for the remaining two-branch core

A rooted marked-tree profile is the exact attainable Klein-four loads
with stem color A. Its width is its cardinality. A pure pair is the
two-dimensional translation subgroup supported on a pair of marks.
The ambient problem is a robust six-mark quotient, where previous
work excludes three branch sites in the common core. The two branch
sites in the remaining case have four disjoint outward arms of full
six support. An endpoint half may also contain an arbitrary connecting
corridor; widths cannot shrink along that corridor.

This packet gives two partial exclusions, not a solution of that case:
- If both outward arms at an endpoint have a disjoint top split
  of 1+5 marks, its half must have width at least 584 in a hypothetical
  robust no-flow (586 if their isolated markers agree).
- If both outward arms there have actual width at most 128, then their
  parent fork has width at least 572 whenever the two actual arm
  profiles are K-free. This second local bound does not assume physical
  robustness or any special arm topology.

Either gate at **both** endpoints closes the entire two-branch
configuration because two widths larger than 512 cannot be disjoint
in the same 1,024 normalized stem loads. Either gate at just one
endpoint forces the complementary width and individual arm caps below.

## Rechecked proper-five lower cover and the 1+5 gate

Use the unrestricted actual proper-five lower basis. Its generator
records a literal rooted witness of every retained row. The independent
audit reconstructs each of 355 witnessed profiles by literal input
point-pair XOR in both palette orientations. It verifies 39,585
labelled placements and 7,385,080 exact closure joins. The 454 distinct
pure-period outputs are explicit escapes; all 83,065 distinct nonpure
outputs contain an exact same-support basis row. This is a lower cover,
not an assertion that the 355 rows are all exact profiles.

For using these escapes in the four-arm geometry, replace a proper
or full subbranch by the physical witness with the same marks and
subset of attainable loads. All four selected outward arms stay
full. Every separating cut crosses an internal path in each arm
between opposite labels; these paths are edge-disjoint, so robustness
stays at least four. Any flow of the modified physical tree transfers
to the original through the exact subset relation. A pure pair escape
also forces a flow of the modified robust tree by the established
through-five merge argument. Thus in hypothetical no-flow every
needed replacement has an actual nonpure representative. No assertion
is made that pure periodic subsets imply periods of the unreplaced
original profile.

At a top-separated mono marker, the one-marker child has its unique
A-stem load regardless of its internal shape. The other child
is a proper-five witness; normalize the whole arm by a fork with
that singleton. If both arm forks separate the SAME marker i, the
endpoint has four disjoint scalar fibres at i. Finite palette
arithmetic (ordinary Lean ScalarSlice.lean) gives the following
remainder-gauge pairs, with 0,A,B,C in order:

    (C,B),(B,C);   (A,A);   (A,B),(B,A);   (A,C),(C,A).

Thus the width is exactly 3 times the full-five fork width plus
the same-stem sumset |P+Q|. Exact retained-basis census over
6,760,170 relative products finds minima 158 and 82 of those
constituents, and exact joint width minimum 586. Separate literal
tuple tests regenerate all four fibres on 32 cases. If their isolated
marks differ, exhaustive full bitmap products over all 33,800,850
relative placements give minimum 584; no lower-bound pruning is
used except ending a monotone partial union after exceeding the
current exact minimum. A literal shape attains 584 in the supplied
test. Transfer of either lower bound to the original tree uses
the physical subset/robustness argument above.

## Complete general width-128 arm gate

This is a different, exact raw catalogue. In a full-support actual
profile of width at most 128, if a proper descendant has k marks,
hold its incoming stem and all external choices fixed. Each attained
exterior load tuple contains an affine copy of every load of that
descendant. Coalesce its k marks into one, retaining the 6-k other
marks. Conservation makes exterior tuples biject with the projected
profile, which still uses all 7-k marks. Unrestricted, potentially
periodic, projected profiles have minimum widths 2,4,8 on support
2,3,4 respectively: the two-marker finite scalar table suffices for
2; the fully exhaustive projected three and four generators in
replay check 4 and 8. Thus proper child widths are capped at
(1,3,16,32,64). The support-two cap3 uses actual K-free only,
since the full four-scalar set has a pure pair.

In addition if a support-five proper child has a nonmono sibling
that carries its missing marker, the parent's width is at least
three times that child's width. The present nonmono sibling's
scalar at the missing marker includes B and C, whose two oriented
palettes have three distinct combined values A,B,C. In each such
fibre hold one sibling load fixed and vary the entire proper-five
child. This gives the safe width-based filter n<=42 for such a
proper-five immediate child. A disjoint isolated 1+5 basal still
uses all width<=64 possible proper-five profiles. This filter does not
assume dirtiness of any full profile.

The raw producer inputs are exhaustive physical K-free proper
profiles from actual proper-four and width64 proper-five certificates,
cut at the caps above; 1,2,16,128,503 orbits. Any pure actual descendant
would propagate its full pair translations to the root, so K-free
is an inherited property here. Any narrow actual K-free full-support
profile has no full/full fork by the prior all-shape theorem through
256; consequently it is a comb from a first-full basal with
arbitrary proper attachments. At each candidate fork the scalar
bucket lower bound rejects only if some single coordinate's sum
of maximum attainable fibre sizes exceeds 128. All other joins
are exact two-orientation bitmap sums; no width-128 boundary,
clean-marker, or pointed gauge restrictions are introduced.

The worklist completes after 22,987,154 exact joins and
115,541,791 safe scalar rejects, yielding 1,792 exact full
orbits. A physical S6 subset cover has 345 minimal representatives
and 169,560 relative placements; every original row's relative
inclusion is independently checked in verify-cover.cpp. Width of
the full fork is monotone in both exact profiles, without any
robustness qualification. The 34,978,140 exact relative products
of the lower representatives have minimum 572 and no candidate
at most 512. Therefore this gate applies to ANY two actual narrow
K-free full arms, not just those from a selected raw shape.

## Consequent endpoint arm thresholds

A separate exact unconditional minimum width32 certificate tests
all proper width<=31 children at a first-full fork (2,826,620
joins). No orientation scope beyond K-free is imposed. Both actual
full arms also have affine rank at least 9 from the prior graphical
span theorem. If their fork width is at most 512, its oriented
sumset stabilizer has size h in {1,2,4,8,16,32,64}: bigger h are
precluded by quotient rank (h=512 uses joint oriented rank10).
Kneser bounds the width by h times the sum of the two quotient
sizes minus h; each quotient size is at least 10-log2 h and the
other arm width at least32. Ordinary Lean arithmetic bounds each
arm by 484. This applies to at least the smaller endpoint half of
a no-flow. If one endpoint satisfies a majority gate, the no-flow
complement has width at most 452 (mate of 572) /440 (584) /438 (586)
and the individual arm caps tighten to 424/412/408 respectively.
These numerical cuts are additional restrictions, not a proof
against an arbitrary configuration at the new CAPS.

If both arms at that small endpoint have width at least129, the
same arithmetic sharpens the upper cap of each to384. Thus a
remaining small half has one arm<=128 and the other in [129,484],
or both in [129,384]. If both arms were<=128, the general narrow
gate would already contradict the small-half premise.

## Reproduction

Run LEAN=/path/to/lean ./replay.sh, using C++20, Python3, GNU tools
and Lean 4.27.0. Default source-only generates both exact gates and
input proofs, pins the finite outputs, and replays literal profiles.
Large finite censuses are exact C++, not Lean kernel computations;
Lean checks the scalar decomposition and cardinal arithmetic.
