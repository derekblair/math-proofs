# Three-zero rigidity excludes the nonnegative twelve-singleton reconstruction

In the seven-dimensional minimum-span, restricted-polar-rank-four
case of the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
there is a further analytic exclusion. With restricted
quadratic weight 48, thirteen singletons and a singleton origin
are impossible. Eleven singletons are also impossible.
This proof is not yet checked in Lean. It does not exclude
thirteen singletons with a doubleton origin.

## A three-zero lemma for the centered spectrum

Use eight spatial sheets of dimension four, indexed by
$x\in\mathbb F_2^3$. At tangent frequency $y$ let $F_x(y)$
be the unnormalized transform on sheet $x$, and let
$W(y,z)$ be its eight-entry Walsh transform across sheets.
Assume the centered spatial data are integer-valued, of
total mass 32, with even masses on all eight sheets.
Assume the following centered palette, where $q$ is a
nondegenerate quadratic on four variables with six ones:
at $q(y)=1$ every $W(y,z)$ is $\pm4$, and at $q(y)=0$
the values are $0,\pm8$, except $W(0,0)=32$.
There are just three zeros altogether.

Let $j_x(y)=F_x(y)/2\bmod2$; it is an affine function of
$y$, since it equals the half sheet mass minus the parity
of the cut of the odd-weight sites. At a nonzero tangent
frequency $y$ with $q(y)=0$ and no centered zeros, every
$F_x(y)$ is the Walsh transform of an eight-entry sign
vector. For distinct $x,x'$, its two values differ by
twice a sum of four signs, hence by a multiple of four.
Therefore $j_x(y)=j_{x'}(y)$.

Every nonzero affine function on four variables is one at
at least four of the ten zero sites of $q$. For a
nonconstant one, this follows from the nonzero quadratic
Walsh values $\pm4$: its affine hyperplane of ones
meets the zero set in four or six points. If
$j_x+j_{x'}$ were nonzero, it would force zeros at at least
three nonzero tangent fibres. Each such fibre has an even
number of zeros: its values divided by eight give signed
unit entries and zeros, and their Walsh transform is even
at $x=0$. It would therefore cost at least six zeros.
Consequently all $j_x$ coincide.

On a digit-one tangent fibre, Parseval across the eight
sheets gives $\sum_x F_x(y)^2=16$. The common residue
$j_x(y)$ must vanish there, because eight odd half-transforms
would cost at least 32. Every nonzero affine function
also meets the six one sites of $q$ (a nonconstant one
meets them in two or four points). Thus the common
function vanishes identically. **Every $F_x(y)$ is a
multiple of four.** In particular all sheet masses are
multiples of four and the odd-weight sites have XOR zero
on each sheet separately.

At tangent frequency zero, write $W(0,z)=8U_z$.
Then $U_0=4$ and all other $U_z$ are $0,\pm1$.
The condition that every sheet mass is divisible by four
forces the number of nonzero $U_z$ away from zero to be
even. Reducing the differences between sheet masses
modulo four also shows that the XOR of their support
away from zero vanishes. The three-zero budget therefore
leaves exactly three radical zeros: one missing direction
would have nonzero XOR. The three missing directions are
the three nonzero points of a linear two-plane.

The remaining four directions form the opposite affine
two-plane. Their signs have even negative parity,
again by divisibility of the mass at sheet zero by four.
On a two-plane this means the signs are an affine
character. Their Walsh transform has precisely two
nonzero values of magnitude four; they have opposite
signs, because the plane omits frequency zero. Adding
the baseline mass four from $U_0$ gives the radical
mass multiset
[
\{0,8,4,4,4,4,4,4\}.
]
There are no zeros at nonzero tangent fibres.

## Applying the lemma to twelve odd sites

Suppose the centered data are nonnegative, with twelve
distinct unit sites and ten distinct doubletons, disjoint
from the unit sites. The mass-four sheets have either
four unit sites (an affine two-plane, since their XOR
vanishes) or two doubletons. The mass-eight sheet has
a multiple of four unit sites: the other sheets already
contribute multiples of four and there are twelve in
total. Its possibilities are zero, four, or eight.

For any mass-four sheet of two doubletons, its
transform is nonzero of magnitude four at a tangent
frequency exactly on a linear hyperplane: the two sites
have the same character value there. Each such hyperplane
meets the six digit-one tangent sites at at least two
points, by the same nondegenerate quadratic character sum.
At every digit-one frequency only one sheet can contribute
a nonzero value, since all sheet transforms are multiples
of four and their squared sum is 16.

If the mass-eight sheet has eight unit sites there are
five mass-four sheets of two doubletons. If it has four
unit sites there are four such sheets. Either case
already requires more than six digit-one frequencies.
Therefore the mass-eight sheet consists of four doubletons;
three mass-four sheets have four unit sites, and the
other three each have two doubletons.
Those three doubleton-pair hyperplanes consume all six
digit-one frequencies, so the heavy sheet vanishes on all
six. Every digit-one frequency thus cuts its four doubleton
sites into an even split. The six frequencies span the
tangent space (no nonzero linear function vanishes on
all six), so the XOR of the four sites is zero.
They form an affine two-plane.

The heavy sheet now has transform of magnitude eight at
each of the three nonzero frequencies in its two-dimensional
annihilator. Those are digit-zero tangent frequencies.
There are no centered zeros there, so Parseval forces
all other sheets to vanish at those frequencies: the
heavy sheet alone uses the full squared budget 64.
But a doubleton-pair hyperplane necessarily meets that
two-dimensional annihilator in a nonzero point. This
contradiction excludes the centered reconstruction.

## Consequences for the reduction

At $(s,n_0)=(13,1)$, centering removes the origin
singleton and leaves twelve unit sites and ten doubletons.
At $(11,2)$, centering cancels the doubled origin term
and leaves the same counts, by the
[origin trade](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-ORIGIN-TRADE.md).
In both cases $4v=36+8s+16n_0-3g_0$ gives $v=3$ at
$g_0=48$. The centered mass on the bent plane is even.
Indeed the exterior has an even number of magnitude-two
sites by the squared-energy congruence. If the origin
has magnitude four in $H$, its removal subtracts four
from that energy count, preserving the parity. Thus
the exterior part of the effective unit support $S$
has even size, and $|S|=12$ makes its plane part even
as well. Every other sheet has the same mass parity,
since all seven nonzero radical frequencies are
$0,\pm8$ and inversion across sheets changes the mass
by even integers.

At eleven singletons the moments exclude the other
origin multiplicities and quadratic weights. They also
exclude counts below eleven altogether. At thirteen,
only $n_0=2$ at weight 48 can remain, and its centered
reconstruction is included in the fifteen-singleton
search with $n_0=1$.
