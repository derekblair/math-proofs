# Twenty-four defects: no completion with ten flat sectors

The [local twenty-four-defect screen](RANK-FOUR-TWENTY-FOUR-DEFECT-SCREEN.md)
leaves two branches. This closes the ten-flat-sector branch,
while the one-exceptional-sector branch stays open.
The verification is exact finite computation, not Lean.

Let n12 count the weight-twelve fibers. The six unsigned supports
at n12=0 and five unsigned covers at n12=6 are the only cases
from the local screen. A weight-ten fiber has magnitude two in
each of four singular columns, and the choice of those columns
is determined by its active quartet (verified in the local
enumeration). A weight-six fiber has magnitude four in all
six singular columns. A weight-twelve fiber has magnitude
four in exactly three of them. For a singular column the final
Walsh values must all lie in {0,+8,-8}, and at zero they must
be zero for the zero-active column.

## No weight-twelve fiber

There are ten weight-ten and two weight-six fibers. Each
column's position XOR on the fibers where its magnitude is
2 modulo 4 is zero: take a first frequency difference in the
Walsh transform modulo eight and divide by two. For an active
column the same computation applies because its spectrum is
constant modulo eight. Only weight-ten fibers can appear in
these linear equations.

Take the binary vector space with ten generators, one for
each weight-ten fiber, and quotient by the active and singular
position XOR equations. This quotient has dimension five or
six in the six cases. Any assignment of its ten fiber positions
to distinct nonzero vectors of the four-dimensional radical
space has rank four (a three-space has only seven nonzero
points). Up to a linear coordinate change it is determined by
its kernel, which has dimension one or two. The checker
enumerates these kernels, then all pairs of remaining nonzero
positions for the two weight-six fibers. For each placement and
each singular column, enumerate all signs for its known
magnitudes and check the integer Walsh bounds and required
zero at the origin. All 90 placements and 900 spare pairs fail
already on at least one singular column. An independent direct
character-sum version reproduces those counts.

## Six weight-twelve fibers

The four weight-ten fibers have the same active quartet.
The four positions must form an affine two-plane: the
active position XOR is zero. The plane avoids zero as the
zero fiber is empty, so a linear coordinate change lets
it be {4,5,6,7}. Each other column with nonzero active value
comes from a unique weight-twelve fiber. The local spectrum
constrains its three singular positions. For each support
selection meeting the six singular energy caps, enumerate
possible individual singular columns. A column has magnitude
two at all four plane points or none, and magnitude four at
some distinct remaining nonzero points. Check all choices of
these other positions and all signs. All fifteen singular
support selections fail at least one individual column,
before imposing shared positions or signs.

Replay: run `python3 rank-four-twenty-four-flat-zero.py` and
`python3 rank-four-twenty-four-flat-six.py` in this folder.
