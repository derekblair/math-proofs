# Width 192 majority gate in the robust four-anchor setting

In the remaining two-branch common-core case of a robust six-mark
tree quotient, the four outward arms all have full support. If both
arms at some endpoint have width at most 192, either a flow already
exists or that endpoint's half has width at least 572. The latter
lower bound suffices for a strict majority at that half's common
edge, regardless of the length/structure of the intervening trunk.
This is stronger, under its hypothesis, than the prior unconditional
width128 local result. It is **not** a universal width192 raw profile
classification, and does not settle the two-branch case.

## Why an actual lower cover is safe here

Every genuine same-support substitution inside one of the four
outward arms preserves full support on all four arms. Each of
these disjoint arms supplies a path crossing any separating cut
of marked labels, so the modified tree stays robust. A substitution
uses only an actual rooted representative with attainable loads a
subset of the original; any flow of the modified tree transfers
at that boundary back to the original by using the same load.
If a substituted actual profile has a pure pair period, then the
verified through-five merge argument gives a flow of this robust
modified tree, again transferring to the original. Such an escape
must not be interpreted as a period of an unreplaced superset.

This repeated induction proves that the proper-five lower certificate
can be used without loss in hypothetical no-flow. Its 355 actual
rows are regenerated with literal tree witnesses, exact literal
recolored checks, and independent all-pair lower coverage
(7,385,080 support-preserving forks; 454 unique pure escapes
and 83,065 nonpure visited outputs covered). This was also audited
in the earlier two-endpoint-majority packet.

## Width limit and exact full lower-state closure

A true full-support K-free branch of width at most 192 is a comb,
by the established all-shape result that no K-free full/full fork
can have width<=256. For a proper k-support descendant, coalesce
its marks to one and hold all exterior choices tilted to a fixed
stem. The width of the actual full branch is at least its proper
descendant width times the width of the now full 7-k support
projection. The unrestricted physical projected minima 2,4,8 on
support 2,3,4 (including pure projections) are checked in the
earlier width128 packet. Thus its proper descendants have caps
1,3,16,48,96. The first two caps use the one-mark unique value
and the pure-pair period of a full two-mark four-value profile.

For proper support<=4 use the exact physical raw catalogue with
those caps. For each proper-five arm use the same-support lower
certificate, preserving width and geometry as above. Its row
must have width<=96. If it is attached at a full fork with a
nonmono sibling carrying the omitted label, it has width<=64:
the two gauges of the sibling's present nonmono scalar produce
at least three attainable values, each with a full affine copy
of the smaller proper-five arm. The disjoint basal 1+5 still
uses all lower-basis rows through width96.

Inputs now have 1,2,16,327,226 orbits by support. The complete
contextual worklist produces physical candidate representatives
(and safely rejects pure escape outputs); it does not use any
conditional dirty masks/gauge restrictions. Scalar fibre maxima
skip only provably over-width candidates. All other joins are
exact. After 152,203,867 exact joins and 779,071,266 scalar
rejects, there are 7,061 exact representative orbits. Every
true candidate full branch is either already a robust pure escape
or contains a relabeling of such a representative by monotone
induction. The raw stage can contain extra actual profiles, which
makes subsequent exclusion harder without threatening soundness.

## Terminal majority and residual range

The exact same-support S6 inclusion minimization of this generated
catalogue has 897 rows with 450,360 distinct placements. An
independent set-based checker replays all 7,061 coverage witnesses.
All 213,929,820 relative profile products have width at least 572,
with zero outputs at most512. No Kneser pruning or pure exception
is used for these terminal products. The fork-width bound transfers
by ordinary set monotonicity.

At a hypothetical small endpoint <=512, the earlier affine-rank
Kneser bounds still limit the larger arm to484. This new gate
excludes both arms<=192; if they are both>=193, each is at most
320 by the exact rounded quotient count (Lean Cap320.lean).
Thus a small-half remaining obstruction has at least one arm
exceeding192, and either one is <=192 and the other<=484, or
both lie in [193,320]. There is no claim about all profiles in
those residual ranges.

Run LEAN=/path/to/lean ./replay.sh. C++20, Python 3, GNU tools
and Lean 4.27 are used. Source mode regenerates the catalogue
and all declared finite checks; --cache DIR verifies the exact
hash of NARROW.out and reruns inclusion and terminal checks only.
Ordinary Lean proves the cardinal cap arithmetic, not the C++
enumeration. No generated data or external binaries ship.
