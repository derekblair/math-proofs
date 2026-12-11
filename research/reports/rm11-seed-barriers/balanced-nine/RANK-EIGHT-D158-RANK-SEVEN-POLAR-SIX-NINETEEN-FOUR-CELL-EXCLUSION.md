# At nineteen singletons, polar rank six requires the six-cell exterior circuit

This concerns the same branch of the balanced nine-variable
nonlinearity problem as the
[nineteen-singleton sheet reduction](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-SHEET-REMAINDER.md).
The last four-cell exterior case is impossible. The six-cell case
is not decided here. The proof uses written reductions and exact
external computations, not an end-to-end Lean proof.

## Select the possible outside configurations

In the remaining four-cell case the origin is not a singleton and
the exterior affine six-plane does not contain the origin. On the
origin sheet the three singletons are $P\setminus\{0\}$ for a
linear two-plane $P$. Write $E=P^\perp$ in the tangent frequency
space. The four-cell exterior support consists of the three
singleton entries together with $\delta_0$. It is an affine
character of $P$ with value $+1$ at zero. There are either five or
seven doubletons on this sheet. Their contribution to the mean of
the two lifted Walsh values is
\[
 T(y)=4\,1_E(y)-1+2W_D(y).
\]
All nonzero tangent frequencies have the same digit on their
two lifts, so the mean lies in the corresponding paired palette.

If there are five doubletons, their linear annihilator $Z$ has
trivial intersection with $E$. Otherwise a nonzero element in
the intersection would give $T=13$, outside both palettes.
Their rank is therefore at least four. An all-one evaluation
on the five sites would give $W_D=-5$, requiring every such
frequency to be in $E$. The set of these frequencies, if
nonempty, is a coset of $Z$, which cannot lie in $E$. Hence
there is no all-one evaluation: the rank is four, with one
linear relation of odd size. If there are seven doubletons,
nonzero tangent frequencies with $W_D=7$ are impossible in
either sheet position, forcing rank six. Now $W_D=-7$ is
impossible everywhere, so again the unique linear relation
has odd size. In both cases the origin occurs among the
doubletons exactly when this relation has size one.

For each odd relation size, normalize the doubletons to a basis
of their span plus the sum of the requisite number of basis
vectors. Enumerate all two-planes that avoid the doubletons
away from zero. The mean palette forces the quadratic digit
to zero wherever it attains an endpoint unique to the
zero-digit palette. One exact implementation solves those
binary linear constraints on the quadratic coefficients;
another enumerates every nondegenerate tangent quadratic and
checks the paired palette directly. The scalar count of ones
includes the radical partner of zero in the seven-doubleton
case, where that partner has value 1. Both tests leave exactly
79,872 outside-plane and quadratic pairs. All have five
outside doubletons including the origin, and positive
quadratic Walsh type.

## Recover the inner weighted set

The outside doubletons are now zero and four linearly independent
points, with span complementary to $P$. A shear over their span
normalizes $P$ to a fixed coordinate complement. This leaves
312 tangent quadratics. Permuting the four nonzero doubletons
and applying all invertible maps of $P$ gives four checked
orbits of sizes 144, 72, 24, and 72.

In every surviving pair, the outside means force one occurrence
of $W=1$ in each of thirteen tangent pairs, using the entire
scalar allowance. No additional pair may take both values 1.
Consequently the magnitude of the inner weighted transform is
fixed at every tangent frequency: for each known mean, use the
two allowed palette entries and exclude the pair $(1,1)$.
At zero the inner weighted transform is 20 (sixteen singletons
and two doubletons).

For each quadratic representative split the 64 frequencies
by their character on $P$ into four blocks of length 16.
Enumerate every sign choice of the fixed magnitudes in each
block, invert the four-bit transform, and retain only integral
local rows. Join the four lists: at a quotient cell their four
entries must be the two-bit transform of four site weights
in $\{0,1,2\}$. Exactly two sites have weight two in the whole
sheet. This produces exactly 512 weighted sets, all from the
quadratic orbit of size 24.

## The sign-valued exterior rejects all 512

The exterior energy is saturated. With $B$ the sixteen
singletons on the inner sheet, its exterior Fourier array
there is $L(1-4\,1_B)$, where $L$ is the sign of the
nondegenerate dual phase. We may use the normalized dual
sign of the known tangent quadratic; other choices of the
affine part of the exterior phase multiply $L$ by an affine
character and merely shift or globally negate the tested
transform. The opposite array is $4S$, whose tangent
transform is zero or 16 because $S$ is a character of $P$.
Since the two lifted values of the original sign are both
$\pm1$, the tangent transform of $L(1-4\,1_B)$ must take
values only in $\{-16,0,16\}$. All 512 candidates violate
that amplitude requirement.

The [source archive](w136-rank7-r6-nineteen-four-cell-1135.tar.gz.b64)
replays both tangent quadratic checks, the four-orbit phase
reconstruction, and the final exact exterior exclusion.
See the [fresh terminal](w136-rank7-r6-nineteen-four-cell-1135-terminal.log).
