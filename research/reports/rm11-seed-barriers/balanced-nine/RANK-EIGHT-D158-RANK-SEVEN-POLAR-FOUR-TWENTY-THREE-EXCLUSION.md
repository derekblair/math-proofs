# Restricted polar rank four has at most twenty-one singletons

This excludes the 23-singleton endpoint in the seven-dimensional
minimum-span, restricted-polar-rank-four branch of the 33-site,
minimum-cut-twelve, weight-136, rank-eight, half-distance-158
reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
It is a paper reduction with exact finite replays, not a Lean
verification or a solution of the original problem.

## Endpoint geometry

Use the [earlier ceiling](RANK-EIGHT-D158-RANK-SEVEN-HIGHER-POLAR-SINGLETON-CEILINGS.md)
and its notation. At 23 singletons the quadratic digit vanishes
on the three-dimensional radical. Put $H=8\widehat h$ and
$L=4\widehat\sigma$, so $H=2(X+\delta_0)+L$ with $L$ supported
on the affine four-plane $C$. Every odd square is one modulo
eight, so the sum of squares of the outside coefficients of $H$
is a multiple of eight. It is at most 48.

If $C$ contains the origin, it contains at most twelve
weighted sites (counting doubletons twice). Thus at least
eleven singleton locations are outside. Their count must
be even by the square congruence. There are exactly twelve,
and $C$ contains eleven singleton locations and no doubletons.
If $C$ omits the origin and zero is not a singleton, at least
twelve singletons and the origin coefficient 2 outside would
exceed the energy allowance. If zero is a singleton of
positive sign, at least eleven other outside singletons and
the origin coefficient 4 also exceed it. Hence zero cancels,
leaving exactly twelve other outside singletons, again by
the square congruence. The plane $C$ then contains ten
singletons and no doubletons. All sixteen coefficients
of $H$ on $C$ are of magnitude one in both placements.

Let $B$ be the sites on $C$ at which $H$ and $L$ differ.
In coordinates where the affine plane is the zero sheet,
let $O$ be the exterior support of $H$, and let $t$ be
the marked actual origin. There are two unsigned cases:
- If zero is a singleton, its sign cancels the delta term.
  Then $|B|=10$, and the singleton locations before restoring
  the actual origin are $O\cup B\cup\{t\}$, where $t$ is unused.
- If zero is not a singleton, it is in $C$ and is not
  a doubleton (the mass bound there is twelve). Its shift
  by the delta term reverses $L$ there. Accordingly $|B|=12$,
  $t\in B$, and the singleton locations are
  $(O\cup B)\setminus\{t\}$.

In both cases $S=O\cup B$ has even size and XOR zero.
Indeed the singleton set has odd size and XOR zero in the
actual coordinates, and translating by $t$ and toggling $t$
does not change that condition on $S$. Its binary Gram
matrix is exactly the polar matrix of the restricted digit
in those translated linear coordinates: the extra origin
and the common translation have zero net effect.

## Reduction to integer energies

Let $D$ be the five doubletons, all outside $C$. The
centered unsigned spatial data, before translating the
actual origin to zero, are
[
T=1_S+2\,1_D\quad\text{or}\quad
T=1_S+2\,1_D-2\delta_t,
]
respectively. Their total is 32, the Fourier transform
gives the unsigned spectrum minus one up to the origin
translation character, and the allowed nonzero-frequency
spectra are $\{0,\pm8\}$ on digit zero and $\{\pm4\}$ on
digit one. The tangent quadratic is
$p_S+m\cdot y$, where $p_S$ is the half-cut parity and
$m$ is the tangent component of $\bigoplus D$ or
$t+\bigoplus D$, respectively. The radical component
of this linear term is fixed by requiring the digit to
vanish on the radical.

The moment identity $4v=36+8s+16n_0-3g_0$ rules out
restricted weight 80: here $s=23$ and $n_0$ is zero or one.
Thus the weight is 48, and the tangent digit is one at
six of the sixteen frequencies.

The centered mass on sheet $C$ is ten. At frequency zero
the centered spectrum is 32; each of the other seven
radical frequencies is 0 or $\pm8$. Fourier inversion
therefore forces six values signed toward $C$ and one
zero, say at the nonzero radical frequency $a$. On each
other sheet at relative position $x$ the centered mass
is $3-(-1)^{a\cdot x}$, hence either 2 or 4. This fixes
the doubleton cardinality in each sheet once $O$ and $a$
are known. For a tangent frequency with digit one, let
$F_x$ be the centered unnormalized spatial transform
inside sheet $x$. All eight lifts have centered spectrum
of magnitude four, so Walsh Parseval in the radical
directions gives the necessary equation
[
\sum_{x=0}^{7}F_x^2=16 .
]

## Exact replays

Start with the [cubic-plus-flat intake](RANK-EIGHT-D158-RANK-SEVEN-QUARTIC-EXTERIOR-NORMAL-FORMS.md).
Among the 247,251 rows, 90,469 have the saturated
amplitudes (sixteen of magnitude one and twelve of magnitude
two). Put each affine four-plane into the zero sheet and
take every nondegenerate quadratic phase there, all 896
of them. The signs of $H$ away from $C$ do not enter
these unsigned necessary conditions. A translation or
linear character applied to the Fourier row either moves
the tracked origin or multiplies both $H$ and $L$ by the
same character; it does not restrict the possible phases.
Filtering by outside occupancy, the XOR and polar tests,
and the one-sheet numerical palette leaves 140,736
unsigned geometries.

For every geometry the primary replay chooses the radical
zero, digit phase, and applicable origin anchor, then
enumerates outer doubletons in the seven sheets. Its
integer interval pruning uses the six digit-one square
equations and the final XOR. A separate checker derives
the tangent digit without using the first phase allowance,
then matches the two halves of the seven-sheet search by
their packed exact square sums and XOR. Neither finds
even a candidate for the six square equations and XOR;
no signing test or interior reconstruction is needed.

See the [source archive](w136-rank7-r4-twenty-three-1204.tar.gz.b64)
and [fresh replay log](w136-rank7-r4-twenty-three-1204-terminal.log).
The archive includes the prepared cubic input derived
from the public table cited in the intake note. Decode
and unpack it, then run `bash rank7-r4-s23-replay.sh`
with a C++20 compiler. This lowers the odd singleton
ceiling from 23 to 21 at restricted polar rank four.
