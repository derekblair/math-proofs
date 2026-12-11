# The nineteen-singleton polar-six branch has two outside shapes

Consider the same seven-dimensional, restricted-polar-rank-six
branch of the 33-site, minimum-cut-twelve, weight-136,
rank-eight, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
With [twenty-one excluded](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-EXCLUSION.md),
the largest remaining singleton count is nineteen. The outside
sheet then has either an affine two-plane signed by a character,
or a six-point affine circuit with an odd number of negative
signs, in the sense specified below. This is not a Lean result
or an exclusion of nineteen.

Use $H=16\widehat h=4X+4\delta_0+L$ and the affine six-plane
$C=\operatorname{supp}L$ from the
[paired inverse Walsh lemma](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-COSPECTRAL-FLATS.md).
On the opposite sheet put $S=(X+\delta_0)|_{\overline C}$.
Its tangent transform takes only $-4,0,4$.

## The only possible support sizes of $S$ are zero, four and six

An origin singleton with $X(0)=+1$ outside $C$ would cost
64 units of energy on its own, above the baseline $64$ and
the minimum $18\cdot8$ required by the other singletons.
Thus $S$ has only unit nonzero coefficients. If the origin
is a singleton, then at most six nonorigin singletons can
lie outside $C$: the budget after baseline and the 18
nonorigin singleton minima is $48$, with each outside
location costing eight additional units.

If the origin is not a singleton and lies in $C$, the same
budget with 19 nonorigin singletons allows at most five outside.
If the origin is not a singleton and lies outside $C$, its
additional cost 16 leaves room for at most three outside
singletons; adding the origin cell gives at most four
nonzero entries of $S$. In all cases the support size is even
because the transform at zero is a multiple of four.
Two unit entries cannot give any nonzero value of magnitude
four, so size two is impossible.

Size four forces an affine two-plane signed by a character:
there are sixteen nonzero transform values by Parseval,
and each such value has the maximum magnitude four. The set
of characters aligning all four terms up to global sign
is an affine coset of the annihilator of the difference
span; it has size 16, so the difference span has dimension two.

At size six, the energy bound is saturated. The origin must
be a singleton with $X(0)=-1$, there are six nonorigin
singletons outside $C$ and twelve in $C$, and the twelve
interior signs are opposite to $L$. Divisibility of all
Walsh values by four implies the XOR of the six sites
is zero: subtract the transform at zero and reduce modulo
four. The coefficient sum at zero is divisible by four,
so the number of negative signs is odd. The six distinct
points have affine rank at most four by the XOR relation.
They cannot fit in an affine three-cube: their complement
in the cube would be two distinct points, with nonzero
XOR. Their affine rank is therefore four, and the unique
nonzero affine relation uses all six sites. The signed
evaluation words are exactly the odd-weight six-bit words,
up to the two choices of global phase. The 24 tangent
frequencies with nonzero $W_S$ lie in six cosets of the
two-dimensional affine annihilator, corresponding to the
unit words modulo their complements. On all 24 the inner
transform vanishes by the paired inverse Walsh formula.

## Size zero is impossible

If $C$ contains zero, $S=0$ means all 19 singletons lie in
$C$. The projected spectrum at its annihilator direction
forces either six doubletons outside with digit zero, or
seven outside with digit one. In the equal digit case
half the difference of paired lifted Walsh spectra bounds
the outside doubleton Walsh magnitude by four. Six points
cannot affinely span the six-dimensional sheet. In the
opposite digit case the bound is three. The seven points
would have to be an affine basis, but then a character
flipping one point has magnitude five.

If $C$ does not contain zero, $S=0$ means the origin is
a singleton signed $-1$, and the other eighteen singletons
lie in $C$. The only possibilities are again six or seven
outside doubletons, with equal or opposite digits. The
paired arithmetic mean equals $1+2W_D$ on the origin
sheet. Its interval is $[-7,9]$ in the equal digit case
and $[-5,7]$ in the opposite digit case, giving the same
magnitude bounds four or three and the same contradictions.
