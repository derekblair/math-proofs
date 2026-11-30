# Two further exact affine-and-matched pencil packet exclusions

This follows the maximum-stabilizer packet exclusion and uses the
same audited group action, literal/affine sign count comparison,
inside-state support, geometric Algorithm X, and independent pair
cover check. Here the scopes are the next two smallest complete
chart-orbit counts among the seven additional zero-stabilizer-at-least-six
partitions that were entirely positive at the pre-affine projected
support gate. Both entire packet orbits are now excluded.

| Packet masks | Zero stabilizer | Chart orbits | Literal placements | Empty charts | Normalized exteriors | Missing exterior | Missing inside state | Exact cover fails |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 22058274,42353297,69806156 | 54 | 74 | 13,824 | 64 | 343 | 258 | 44 | 41 |
| 22058148,42281225,69878354 | 36 | 330 | 46,656 | 270 | 135 | 135 | 0 | 0 |

The exterior counts are normalized within each of the chart representatives,
not raw incidence counts. In the first family two exteriors of ordinal 604
pass the exact (0,1) test. They are both excluded at (0,2), one by the
inside-support domains (1,0) and the other by 12 missing exterior tangents.
Thus the first orientation alone would not have excluded that family.
The next family fails every exterior at the first test.

The proof uses an exact chart orbit representative, exhaustive eight-sign
emission and, independently, literal Latin table covers for each chart.
For each exterior before declaring an obstruction, the support union
may range over all interior choices in the remaining two planes. The
interior gate requires all nine necessary line identities of a state
to occur in that union. Every pair surviving both support layers is
tested for the full 81-tangent cover; nonempty pairs are also accepted
by an independent 38-column geometric generator and 81-bit pair-cover
search. A single failed oriented line suffices to exclude the exterior.
This is an exact finite result only for these packet orbits within the
four-plane pencil profile. No statement about full compatible resolutions
for surviving structures or plane existence follows.

For the clean source replay and its exact transcript checks, run the
[shared replay script](replay.sh).
