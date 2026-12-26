# The seven-zero check excludes fifteen singletons with a singleton origin

This concerns the seven-dimensional minimum-span,
restricted-polar-rank-four case of the 33-site,
minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
With fifteen singletons and a singleton origin, the moment
equation forces restricted weight 48 and seven centered
zeros. The centered unsigned data are nonnegative:
fourteen distinct unit sites and nine distinct doubletons,
with the two sets disjoint.

## The possible zero profile

Use the notation $j_x(y)=F_x(y)/2\pmod2$ from the
[three-zero argument](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-THREE-ZERO-RIGIDITY.md).
Let $v_0$ be the number of radical zeros. It is odd,
since every sheet mass is even and the radix value at
zero is 32.

If all $j_x$ coincide, their common affine function
vanishes at all six digit-one frequencies by Parseval,
hence identically. Every sheet transform is then
a multiple of four. The radical missing directions
have XOR zero. If $v_0=1$ this is impossible; if
$v_0=5$ the remaining two distinct nonzero directions
cannot have XOR zero either. If $v_0=7$ every sheet
has mass four and contributes either zero or four unit
sites, incompatible with fourteen. Thus $v_0=3$ and
the mass multiset is one zero, one eight, six fours,
by the three-zero argument for radical inversion.
The heavy sheet must contribute exactly six unit sites
by reduction modulo four. Two ordinary mass-four
sheets then supply four unit sites each; the other
four ordinary sheets are doubleton pairs. Each pair
needs at least two of the six digit-one frequencies,
and each such frequency can support only one nonzero
sheet. This is impossible.

Thus at least one difference $j_x+j_0$ is a nonzero
affine function. It takes value one at at least four
of the ten digit-zero tangent sites. Apart from the
radical fibre, each of those sites forces at least
two zeros, because a zero-free fibre would have
constant residue across all sheets. The seven-zero
budget is possible only with $v_0=1$, exactly three
nonzero digit-zero tangent sites forcing two zeros
each, and all others zero-free. Every nonzero
difference $j_x+j_0$ must have the same set of four
hits in the digit-zero set including zero. Two affine
functions equal on that ten-point set are equal
everywhere. So all the nonzero differences have
the form $1+\ell(y)$ with the same nonzero linear
function $\ell$.

Let $a$ be the single missing radical direction.
The affine sheet residue at tangent zero has linear
part $x\mapsto a\cdot x$, by inversion of the radical
palette modulo four. Consequently the tangent XOR of
the unit sites on each sheet satisfies
[
\operatorname{xor}(S_x)=
\operatorname{xor}(S_0)+(a\cdot x)e,
\qquad \ell(y)=e\cdot y,\qquad e\ne0.
]
For every feasible quadratic, exactly four digit-zero
sites lie in the hyperplane $e\cdot y=0$; at the three
nonzero ones the prescribed zero count is two.
This determines the zero counts before choosing the
doubletons.

## Finite check

The finite source normalizes the bent plane in the
[quartic intake](RANK-EIGHT-D158-RANK-SEVEN-QUARTIC-EXTERIOR-NORMAL-FORMS.md),
takes every quadratic sign, and retains effective
size-14 supports. In this endpoint the exterior
has at least four magnitude-two units and an even
number of them; a unique exterior magnitude-four
entry, when present, is the positive singleton origin.
The squared-energy bound covers the odd coefficients
on the plane. The parity, polar and quotient
conditions leave 119,517 normalized unsigned supports
for this effective size. The marked origin can be
forgotten in the necessary unsigned check.

Each radical mass pattern and each tangent digit must
pass the identity above. The program then chooses all
admissible sheet doubleton sets and enforces the six
digit-one energy equations and the tangent XOR.
For every digit-zero fibre it precomputes the exact
Walsh palette at the prescribed zero count.
Projection of that finite palette onto the already
chosen sheets makes pruning exact. A final explicit
Walsh transform and zero count audit every full match.

The [full terminal result](w136-rank7-r4-positive-fifteen-sevenzeros-1259-terminal.log)
covers all 119,517 support pairs in 2,740 outer groups,
with no phase passing all necessary sheet masks after the
seven-zero restrictions.
The [source archive](w136-rank7-r4-positive-fifteen-sevenzeros-1259.tar.gz.b64)
includes the prepared cubic input and a full replay
script. This excludes the singleton origin at fifteen,
by an exact finite check not yet formalized in Lean.

With the [empty-origin exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-FIFTEEN-EMPTY-ORIGIN.md)
only a doubleton origin can still occur at fifteen.
The [origin trade](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-ORIGIN-TRADE.md)
also excludes the doubleton origin at thirteen, so
no count at most thirteen remains in this polar-rank-four
branch. The open singleton counts here are fifteen,
seventeen and nineteen.

A [fresh source replay](w136-rank7-r4-positive-fifteen-sevenzeros-1259-fresh.log)
regenerated the cubic-plus-flat intake and the 2,740
outer groups. Its 69 full terminal lines match the first
pass exactly.

The same parity observation gives a general pruning rule
at weight 48: if the sheet half-transform residues
disagree at a nonzero digit-zero frequency, at least
two centered zeros must be spent on that fibre.
For partially assigned sheet transforms, projecting
the ternary Walsh palette while recording the least
possible zero count gives a stronger lower bound.
Summing those bounds across digit-zero fibres, plus
the known radical count, is safe because the fibres
are disjoint. This allows early rejection against
the smaller zero budgets at seventeen.
