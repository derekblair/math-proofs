# Most four-cell exterior shapes are impossible at nineteen singletons

In the same seven-dimensional restricted-polar-rank-six,
33-site reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the [outside-sheet classification](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-OUTSIDE-SHAPES.md)
gave four or six unit cells for $S=(X+\delta_0)|_{\overline C}$.
Here the four-cell case is eliminated except when $C$ omits the
origin and the origin is not a singleton. In that exceptional
placement the outside singleton set is a two-plane minus its
origin, and the number of outside doubletons is five or seven.
This leaves open both that exception and the six-cell case.

## Reusing the exact paired obstruction

If $C$ contains the origin, the outside singleton set is the
whole four-point plane. The spectrum at the annihilator
direction is $25-4d$, where $d$ counts outside doubletons:
the singleton contribution is $15-4=11$ and there are seven
doubletons. If $C$ omits the origin and the origin is a
singleton, its sign must be negative by the exterior-energy
bound. There are then the origin and the four-point plane
outside, giving total $-23+4d$ at the annihilator direction.
These are exactly the two annihilator formulae at twenty-one
singletons. The proofs in the
[doubleton split](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-SHEET-SPLIT.md)
therefore still apply: they use only the outside point
configuration and the paired palettes. In either placement
$d=4$, $q_U(b)=0$, and the restricted quadratic has weight 56.

Write $n_0$ for occupancy over the projected origin, and let
$v$ count the projected Walsh value 1 on digit-zero
frequencies. The moment equations from the
[twenty-one-singleton exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-EXCLUSION.md)
now have right-hand sides $128n_0$ and $128(19+4\cdot7)$.
In terms of the same variables,
\[
 u+2a+v=79+16n_0,\qquad u+2a-3v=59 .
\]
Thus $v=5+4n_0\le13$. The prior exact computation over the
same outside sets shows that every locally feasible profile
forces at least fifteen ones among the nonzero tangent
pairs alone. The zero tangent pair cannot reduce that
count. These placements are impossible.

## The exceptional placement

If $C$ omits the origin and the origin is not a singleton,
the outside vector $S$ has a positive origin cell from
$\delta_0$. Its four-cell affine plane is therefore linear.
The outside singletons are its other three points, and
their tangent transform is $4\,1_E-1$ for the four-dimensional
annihilator $E$ of that plane. The other sixteen singletons
are in $C$. The annihilator spectrum is $-27+4d$,
so $d=5,6,7$ are possible initially.

If $d=6$, the digit at the annihilator is one and the
paired mean lies in $[-5,7]$. A nonzero tangent frequency
with outside doubleton transform $+6$ is impossible:
adding the singleton transform gives at least eleven.
Thus the six doubletons form a linear basis. A tangent
frequency evaluates to one on all six, giving transform
$-6$ and a paired mean at most $-9$, also impossible.
Only $d=5$ and $d=7$ remain. Both have zero radical digit, so the restricted quadratic
has weight 56 or 72. The origin is not a singleton, but may be
empty or a doubleton: $n_0=0$ or $2$. The general moment equations
give $4v=188+16n_0-3g_0$. Thus the possible $(n_0,g_0,v)$
are $(0,56,5)$, $(2,56,13)$ and $(2,72,1)$. In particular
weight 72 is excluded only when the origin is empty.
