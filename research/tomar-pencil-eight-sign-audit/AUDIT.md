# Exact eight-sign gate for the Tomar one-zero layer

Scope: extending a prescribed **literal** depth-two chart by one-zero
lines. This is a change of coordinates for the existing one-zero
gate in [PR #165 at the pinned source](https://github.com/derekblair/math-proofs/blob/6683afc695783fc453c984f4f9628a175f284739/research/tomar-pencil-one-zero-affine-gate/ONE-ZERO.md).
It is not a whole-pencil census or an actual-plane existence claim.
In particular negative controls selecting one chart for a packet
partition do not rule out other charts for that partition.

## Chart and equations

There are nine labeled zeros, four singleton colors each indexed by
F3, and six types indexed by a singleton-color pair p<q. A literal
chart fixes the leftover zero slots in order k=0,1,2 around each of
the three depth-two points t of every type. The valid one-zero lines
use every singleton index once at each depth-two point, every
singleton pair once across a type, and every incidence of a zero and
labeled singleton once across the chart.

For a type, call the p and q singleton indices x and y. At each
depth-two point t, the condition is exactly that the x sequence is
a permutation and that the assignments y=M(t,x) form a Latin square
on F3. Indeed each row is a permutation by the depth-two incidence
condition, while in each fixed x column the y indices must all occur
by the singleton-pair condition. Every permutation of F3 uniquely
has the form s k+u, s nonzero. Every Latin square here uniquely has
the form a x+b t+c with a,b nonzero: write its three rows as affine
permutations, observe that unequal slopes collide in a column, and
use the permutation of intercepts at x=0. These local algebra facts
have finite Lean controls in Algebra.lean.

Consequently, after branching on a, substitute
x=s_(type,t) k+u_(type,t), y=a x+b t+c. The remaining constraints
are linear equalities and inequations over F3, because t and k
are literal chart indices. For each zero-color pair, there are
three slots using that color; the three assigned field values must
sum to zero and the first two must differ, equivalent to being all
distinct. Thus there are 36 sum equations, 36 difference
inequations, 18 nonzero local slopes and six nonzero b coefficients.
There is no need to branch on these latter six signs.

## Orbit section and freeness

If singleton index i for color p is relabeled to lambda_p i+d_p,
the transformed relation has
  a'=(lambda_q/lambda_p)a,
  b'=lambda_q b,
  c'=lambda_q c+d_q−a'd_p.
The three star relations (types (0,q)) can be normalized to a'=1
and c'=0: choose lambda_0,d_0; then these equations uniquely
determine lambda_q,d_q for q=1,2,3. A relabeling preserving those
three normalized relations must have a common lambda and a common
d. Conversely every common affine relabeling preserves them.

Choose lambda uniquely with lambda b_(0,1)=1, then choose d
uniquely with lambda u_((0,1),0)+d=0. The space of fully normalized
solutions therefore meets precisely once each orbit of the four
independent singleton-affine actions. A stabilizer of a normalized
solution must be common affine by the star constraints, then
identity by the final two fixes. Every solution is conjugate to
a normalized one, so the group acts freely everywhere on the
literal chart. In particular the raw labelled count is precisely
6^4 times the normalized count. No automorphism which permutes zero
labels, depth-two labels, or the four singleton colors is quotiented.

There are 18 slopes, 18 intercepts, six b coefficients and three
nonstar constants before the last two fixes, i.e. 45 coordinates.
After fixes there are 43 coordinates and 36 sum equations. There
are just eight cases for the remaining three a signs. The replay
keeps all 45 coordinates and instead appends two gauge equations;
its reported rank includes these equations.

## Controls and dependencies

The input packet masks encode partitions of the 27 edges of K333
into three groups of nine. A chart requires two transversal
partitions of each group (the matchings in the two grid directions).
The script labels the resulting two grids' sets of uncovered points
and orders all indices deterministically. Coverage and
nonconcentration are tested. These fixtures are literal charts,
not incidence structures of an ambient plane.

The affine replay reduces the 38 by 45 coefficient matrix with
its RHS, substitutes pivots into inequations and evaluates an
inequation exactly when its last free variable is assigned.
The literal comparator independently generates Latin tables as
row/column permutations, orders x in each depth-two row by a
permutation, and exact-covers all 108 zero-singleton incidences.
The comparator uses no linear elimination. Distinct literal
options sharing the same incidence mask remain separate options;
they correspond to genuinely distinct lines even though their
incidence contributions to the cover coincide.

The independently enhanced signed_control.js compares the two
searches **separately in each of the eight sign branches**, and
cross-checks the affine coefficient rank with a second incremental
row-span routine. The symmetric partition has eight charts; every
chart has 2048 solutions per sign and 16384 in total. The gauge-fixed
45-column coefficient matrix has rank 22 for all 64 symmetric
systems, verified by both rank methods. The free gauge multiplies
each chart count to 21233664. For 28 sampled packet partitions
one deterministic chart each is tested: 3 are positive (16384, 256,
2), 25 are zero. These samples are not prevalence estimates or
an exhaustive packet census.

Replay with Node.js and Lean 4.27 (no Mathlib or other dependency):
  set -e -o pipefail
  sha256sum -c SHA256SUMS
  node signed_control.js | diff -u SIGNED.log -
  lean Algebra.lean | diff -u LEAN.log -
The Lean controls are local algebra, not formalizations of the
incidence chart counts or the geometry. The reparameterization
reduces sign branching from 512 to eight, without implying a
64-fold runtime improvement.
