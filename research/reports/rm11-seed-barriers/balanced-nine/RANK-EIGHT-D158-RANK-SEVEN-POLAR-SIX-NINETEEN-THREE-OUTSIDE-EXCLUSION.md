# Three outside doubletons are impossible in the polar-six nineteen-singleton branch

In the same balanced nine-variable nonlinearity reduction as the
[six-circuit result](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-SIX-CIRCUIT-DIGIT.md),
assume nineteen singleton locations and restricted polar rank six.
The outside six-cell circuit cannot have three doubletons on its
sheet. The cases of five or seven outside doubletons remain.
This is an exact unsigned obstruction, not Lean-verified.

The six outside nonorigin singletons form an affine circuit of
dimension four; the restricted quadratic has weight 56, and the
occupied origin is a singleton. The two moment equations give
exactly nine occurrences of $W=1$ in digit-zero directions.
None of these nine occurs in the pair containing the zero
frequency when there are three outside doubletons.

## Normalize the outside circuit

An affine circuit of this type is equivalent to
$A_0=\{0,1,2,4,8,15\}$ in binary tangent coordinates.
If the exterior six-plane contains the origin, a linear shear
permits the outside affine normalization directly. Otherwise
the outside sheet also contains the origin singleton. Its
position relative to the affine span of the circuit distinguishes
two placements. If it lies in the affine span but not on the
circuit, it is the sum of a triple; the circuit's affine
permutations are transitive on triples. Use the translated
circuit $A_0+3$ in this case. If the origin lies outside the
affine span, use $A_0+16$. In both of the latter placements
adjoin the origin as a seventh outside singleton.

For each placement enumerate the three distinct outside
doubletons. The weighted outside spectrum is half the paired
difference if $A_0$ is the outside circuit, and half the paired
sum in the two placements with the origin outside. For each
doubleton triple this gives the allowable quadratic digits on
the tangent cube. Solving the forced binary quadratic
equations and testing weight and polar rank enumerates the
compatible tangent quadratics. The number of singleton
value-one pairs is checked against the allowance of nine.
Every surviving profile already forces all nine ones, so an
additional pair with both Walsh entries equal to one is forbidden.

There are 1,602,432 compatible outside configurations with
quadratic data before quotienting. Checked affine or linear
maps preserving the appropriate outside configuration send
the doubleton triples into 71 representatives. The same maps,
acting dually on the quadratic words, reduce the compatible
rows to 516; the verified stabilizers give 46 representatives.
The computation checks each map as a permutation and checks
that it preserves the actual point sets, not merely their
weight histograms.

## Invert the exact paired menus

The weighted transform on the other sheet is the paired sum
when the outside transform is the paired difference, and
conversely. Knowing one of those quantities and the common
quadratic palette gives a finite menu for the other at every
frequency. These menus exclude the pair $(1,1)$ as just
explained. The weighted mass of the other sheet is 21 if it
contains the origin or 20 otherwise. Its occupancy count
without multiplicity is respectively 17 or 16, with four
doubletons in either case.

Split the tangent Walsh array into four blocks of sixteen
coordinates. Enumerate the complete menus for each block
and invert its four-dimensional transform. At a given
quotient cell the four rows must be the two-dimensional
transform of four weights in $\{0,1,2\}$. For the zeroth
row alone, a cell of weighted mass $m$ can contribute at
least $\lceil m/2\rceil$ and at most $\min(4,m)$ occupied
sites. There are 1,345 zeroth rows passing these capacity bounds,
but for every one of them at least one of the other three
blocks has no row compatible with the local weight menus.
Thus the other sheet cannot exist, without needing to test
the remaining exterior signs.

The [source archive](w136-rank7-r6-nineteen-circuit-d3-1139.tar.gz.b64)
runs the entire calculation with Python 3 and C++20; see
the [fresh terminal](w136-rank7-r6-nineteen-circuit-d3-1139-terminal.log).
