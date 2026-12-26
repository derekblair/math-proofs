# Eighteen corrections are excluded in rank-five class 2

This is an exclusion within the 25-point, rank-eight, weight-136,
distance-158 branch of the balanced nine-variable nonlinearity
problem. The [earlier fibre replay](RANK-EIGHT-D158-M25-RADICAL-ORBITS-AND-RANK-FIVE-COUNTS.md)
closed 14 corrections for rank-five class 2. The paired screen
already closed 12. The eighteen-correction branch is now excluded,
leaving only sixteen in this class.

At count 18 the whole correction budget is local, so q=0.
There are 19 prior radical representatives, of which the joint
moment sumset excludes 12. The exact fibre join and the
zero-frequency completion check on the other seven leave 34
projected seeds. Both the interior and transverse radical types
occur in this bank.

For the normalized transverse radical, the active half is fixed
by coordinate 5. A shear of coordinate 6 by an affine function
of coordinates 0 through 5 preserves that half, the centered
array and the correction signs. In each two-site fibre a net
of ±1 forces exactly one occupied site. Choose any independent
affine evaluation basis from such fibres and use the shear
to make the chosen site's coordinate 6 zero at each of them.
This is a gauge for exhaustive lift reconstruction, not a
restriction on the existence of a witness. Interior radicals
use the previously established two-coordinate gauge.

After normalization the 34 seeds give exactly 1,733,120 physical
lifts, checked against the exact product of fibre-count
coefficients. Of these, 21,408 meet the scalar palette,
12,960 have quadratic rank six, and 4,512 meet the signed pins.
The budget-18 opposite mean replay tests every one of these
4,512 pins at p=0 and finds zero survivors. Direct Walsh
controls checked a sample of emitted pins separately. These
are external exact searches, not Lean certification.

The same transverse gauge was tested against the completed
count-14 bank: it reduces the physical work from 1,327,104 to
407,808 lifts and preserves the zero rank-six outcome. At
count 16 it gives 2,872 projected seeds and 65,044,992 lifted
assignments with 59,904 signed pins; their opposite-side outcome
is not part of this report.

Concatenate [part 0](m25-r5-class2-eighteen-part-00) and
[part 1](m25-r5-class2-eighteen-part-01), then base64-decode.
The gzip SHA-256 is
`b90bfbbc16dab5760d53bde5b7cc13d3368c208bbf3d09e2260b26f67b22322b`.
Build M25TransverseAffineGauge.cpp and M25RankFiveOpposite.cpp
with C++20 and `-O3 -mpopcnt`. Feed the centered chart to both.
The lift takes `r5-j2-k18.seeds` as its filename argument and
writes signed pins; run the opposite checker on that pin bank
with `W14_TOTAL=18` and arguments
`18 52 5 0 1 case-5-2.base 8`. The source and terminal
records accompany the inputs.
