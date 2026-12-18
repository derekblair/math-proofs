# At seventeen singletons, polar rank six requires eight exterior cells

Use the seven-dimensional minimum-span, polar-rank-six branch
of the 33-site balanced nine-variable nonlinearity reduction.
The [previous low-weight obstruction](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-SEVENTEEN-OUTSIDE-LOW-WEIGHT.md)
leaves six or eight outside unit cells at seventeen singletons.
This note excludes six. It does not exclude eight, is not
Lean-verified, and does not resolve the original problem.

Six unit cells with outside Walsh values $-4,0,4$ have XOR
zero and form an affine four-dimensional circuit, by the
[same affine evaluation argument as at nineteen](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-OUTSIDE-SHAPES.md).
Let $C$ denote the exterior affine six-plane.

## The ordinary placements

If $C$ contains the origin, the whole six-point circuit consists
of outside singletons. If $C$ omits the origin but the origin is
a singleton, the outside singleton set is the circuit together
with the origin, whose sign is $-1$. In these placements the
outside palettes and the radical Walsh values as functions of
the outside doubleton count $d$ are exactly the same as at
nineteen singletons. Thus the
[opposite-digit exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-SIX-CIRCUIT-DIGIT.md)
forces zero radical digit and $d=3,5,7$. The moment equation
$4v=172+16n_0-3g_0$ then excludes weight 72 and gives
$v=1+4n_0$ at restricted weight 56.

For $d=3,7$, the [forced-one formula](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-EXCLUSION.md)
requires at least five ones among the nonzero tangent pairs
(the sum of the two relevant Walsh coefficients is at most
48, so at least six pairs contribute before removing zero).
For $d=5$ the same formula requires at least six such pairs,
plus the value one at the radical partner of zero.
Consequently $v=1$ is impossible. The exact outside checks
for $d=3,7$ also have no profiles with precisely five forced
ones when $v=5$ (the case of fewer forced ones is already
excluded by the lower bound). For $d=5$ there are no
outside profiles even with allowance nine, by the nineteen-
singleton census, so its smaller allowances cannot occur.

It remains to check $v=9$ for $d=3,7$. Now the origin is
a doubleton in the sheet $C$, not a singleton. Reuse the
verified outside profiles from the two nineteen-singleton
searches, retaining just the placement with $C$ through
zero: two profiles when $d=3$ and one when $d=7$.
The interior Walsh menus are unchanged, but the eleven
interior singletons and $8-d$ doubletons must now place
a doubleton at zero. The same four-block integer inversion
has no compatible interior weight array.

## The exceptional placement

If $C$ omits the origin and the origin is not a singleton,
the six-cell signed circuit includes $\delta_0$ at the origin.
The actual outside singletons are its other five sites.
In tangent coordinates take the six-cell circuit through
zero; write its unsigned transform as $W_6$. The outside
weighted mean is then $W_6-1+2W_D$.
The radical value is $-23+4d$: the possible outside
counts are 4, 6, 8 for agreeing digits and 5, 7 otherwise.

For opposite digits the mean lies in $[-5,7]$. Weight 64
of the balanced restricted digit forces $n_0=2$ and $v=3$,
so zero is an outside doubleton. If $d=7$, the maximum
$W_D=7$ cannot occur away from zero (the singleton transform
is at least $-3$). The other six doubletons then form a
linear basis. Their all-negative evaluation frequency $y_*$ has
$W_D=-5$, requiring $W_6(y_*)=6$; it annihilates the
circuit. At each dual basis frequency $y_i$, $W_D=5$
forces $W_6(y_i)=-2$. Adding $y_*$ preserves $W_6$ but
changes $W_D$ to $-3$, yielding mean $-9$, impossible.
For $d=5$, checking all 424,270 choices of the four
nonzero doubletons with the fixed origin gives no valid
paired mean even before testing the quadratic.

For agreeing digits the moment equation gives weight 56,
with $v=1$ when the origin is empty and $v=9$ when it is
a doubleton.

For the empty-origin case the required allowance is one.
Write $m$ for the XOR of the $d$ doubletons and $p$ for
half the circuit cut size modulo two. Then on every digit-zero
nonzero tangent frequency a single one is forced exactly
when $G=p+m\cdot y+(d+2)/2$ is one.
Here $G$ has polar rank four. The same character-sum calculation
as before gives at least six forced-one pairs when zero is
included, and removing the zero pair loses at most one.
Thus an allowance of one is impossible.

The origin is therefore a doubleton. Remove it from the
outside doubleton set and add two to the singleton contribution
to the mean. Now for $d=4,6,8$,
subtracting one from the mean recovers the identical
outside numbers that served as half-differences in the
nineteen-singleton case with $C$ through zero and outside
counts 3, 5, 7. On a digit-zero pair the allowed differences
are $0,\pm4,\pm8$, and the allowed means are exactly those
values plus one; on a digit-one pair the same relation
holds. The unique-one choices match for these two menus.
The zero tangent pair contributes one exactly at $d=6$,
matching the count-five reduction. The prior outside
count-five check thus leaves no profiles at $d=6$.

For $d=4,8$ this correspondence leaves the two and one
outside orbit representatives, respectively, from the
nineteen-singleton case with $C$ through zero. Their
affine normalization may move the designated origin, so
restore every one of the six possible circuit anchors
and translate that anchor back to zero. This gives
eighteen exact Fourier-menu checks. With twelve interior
singletons and $8-d$ interior doubletons, no 4-site weight
fiber reconstruction survives.

The [source archive](w136-rank7-r6-seventeen-six-cells-1148.tar.gz.b64)
and [fresh terminal](w136-rank7-r6-seventeen-six-cells-1148-terminal.log)
give the outside checks and the exact menu inversions.
