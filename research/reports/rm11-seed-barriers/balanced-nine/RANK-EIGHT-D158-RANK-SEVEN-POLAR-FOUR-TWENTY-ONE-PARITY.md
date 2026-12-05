# Pair parity at twenty-one singletons in the balanced rank-four branch

This concerns the seven-dimensional minimum-span,
restricted-polar-rank-four branch of the 33-site,
minimum-cut-twelve, weight-136, rank-eight, half-distance-158
reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
After the [twenty-three-singleton exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-TWENTY-THREE-EXCLUSION.md)
the highest remaining count is twenty-one. In the balanced
restricted quadratic case, pair parity sharply restricts
the way that value-one coefficients can be allocated across
the nonzero tangent frequencies. This is a written reduction,
not an exclusion of twenty-one or a Lean result.

## Occupancy and the origin

Use $H=2(X+\delta_0)+L$, where $L$ is supported on the
affine four-plane $C$. The moment identity
$4v=36+8s+16n_0-3g_0$ shows that at $s=21$ the restricted
quadratic weight $g_0$ cannot be 80. Here consider weight
64, so the quadratic has a nonzero linear digit on the
radical. The sharper [quotient bound](RANK-EIGHT-D158-RANK-SEVEN-HIGHER-POLAR-SINGLETON-CEILINGS.md)
then permits actual occupancy at most ten on $C$ through
zero, and at most nine on $C$ away from zero.

The outside part of $H$ has square energy at most 48,
and its energy is a multiple of eight from the odd
coefficients on $C$. If $C$ contains zero, at least eleven
singletons are outside, so there are exactly twelve outside
unit singleton sites and nine inside. If $C$ omits zero
and zero is not a singleton, twelve nonorigin singletons
would already be outside, and the origin would cost
another four units, impossible. If zero is a positive
outside singleton, at least eleven others are outside,
and the origin costs sixteen rather than four. Hence an
outside origin is a cancelled singleton, leaving twelve
others outside and eight inside. In either placement,
the plane $C$ has no doubletons and every coefficient
of $H$ on it has magnitude one.

Write $O$ for the twelve-site exterior support of $H$.
Use a linear section of the four-dimensional tangent
frequency space and label the eight spatial quotient
sheets by $x\in\mathbb F_2^3$, with $x=0$ denoting $C$
after translating coordinates. Let $B$ be the sign
difference set of $H$ and $L$ on $C$. If zero is a
singleton, $B$ has eight sites; the effective centered
spatial vector before restoring the origin is
$1_{O\cup B}+2,1_D$, where $D$ is the six doubletons.
If zero is not a singleton, it is empty and lies on $C$,
at a marked site $t\in B$, and $B$ has ten sites. In
this case the effective vector is
$1_{O\cup B}+2,1_D-2\delta_t$. In both cases the
spectrum is the original unsigned spectrum minus one,
up to multiplication by the origin translation character.
It has total spatial mass 32 and mass eight on $C$.
The number $v$ of off-zero Fourier zeros in the centered
vector is seven in the first case and three in the second.

## Only seven quotient patterns for each radical digit

Write the quadratic digit at a lift $(y,z)$ as
$q(y)+b\cdot z$ with $b\ne0$, where $z$ is a radical
frequency. At zero tangent frequency the centered spectrum
is 32 at $z=0$, is $0$ or $\pm8$ at the other three
digit-zero frequencies, and is $\pm4$ at the four
digit-one frequencies. The maximal sum of these eight
coefficients is 72, whereas eight times the centered mass
on $C$ is 64. Exactly one nonzero radical frequency
$a$ supplies the deficit of eight. Either a digit-zero
coefficient becomes zero, or a digit-one coefficient is
negative. Inverting these seven possibilities gives
even masses on all eight sheets. In particular all
tangent sheet transforms are even.

## The paired signs determine the parity of the zero budget

For a fixed tangent frequency $y$, write $F_x(y)$ for
the centered transform on sheet $x$. Group the sheets
in four pairs $x,x+b$, using any linear complement to
$\langle b\rangle$. The four digit-one lifts have paired
sheet input
[
G_x(y)=F_x(y)-(-1)^{q(y)}F_{x+b}(y),
]
and the four digit-zero lifts have input
[
J_x(y)=F_x(y)+(-1)^{q(y)}F_{x+b}(y).
]
Their quotient transforms are Walsh transforms on four
sites, up to signs on the inputs due to the chosen lift.
Inverting the exact digit-one magnitudes shows that
$G$ has either one magnitude four and three zeros, or
four magnitudes two.

For $y\ne0$, let $v_y$ count the centered zeros among the
four digit-zero lifts. The entries of $J(y)$ are all
congruent to $2v_y$ modulo four: each inverse transform is
twice a signed sum of exactly $4-v_y$ unit entries.
Also $G_x\equiv J_x\pmod4$ because $F_{x+b}$ is even.
Consequently $G$ has four magnitudes two exactly when
$v_y$ is odd.

For each sheet, $F_x(y)$ modulo four is its mass minus
twice the linear cut parity of its odd-weight sites.
The doubletons and the coefficient $-2\delta_t$ do not
affect this parity. It follows that the indicator of four
magnitudes two is an affine linear function
$j(y)=j(0)+e\cdot y$. The vector $e$ must be the same
for all four pairs, namely the tangent XOR of the
odd-weight sites in the two paired sheets.

If $a$ is digit zero, $j(0)=0$ and the radical frequencies
already contribute one zero. A nonconstant $j$ would
force eight more zeros, which is impossible. Thus $e=0$,
and all $v_y$ are even. With $v=3$ there is exactly one
nonzero tangent frequency with $v_y=2$. With $v=7$ the
nonzero allocations are either $2+2+2$ or $4+2$.

If $a$ is digit one, $j(0)=1$ and the radical frequencies
contribute no zeros. This is incompatible with $v=3$.
For $v=7$, $e$ is nonzero (otherwise fifteen zeros would
be required), and each of the seven nonzero frequencies
with $e\cdot y=0$ contributes exactly one. All other
frequencies contribute none.

For exact reconstruction the allowed absolute $J$ tuples,
up to order, are $(8,0,0,0)$ or $(4,4,4,4)$ at $v_y=0$,
$(6,2,2,2)$ at $v_y=1$, $(4,4,0,0)$ at $v_y=2$, and
$(0,0,0,0)$ at $v_y=4$. These follow by inverting four,
three, two, or zero signed magnitude-eight values on
the four radical lifts. Sign compatibility must still
be checked when using absolute tuples.

The unbalanced quadratic of restricted weight 48 has
equal digits on every set of radical lifts and is not
covered by this parity argument.
