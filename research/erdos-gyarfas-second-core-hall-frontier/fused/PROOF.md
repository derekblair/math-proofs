# Fusing global face counts and local bare stars

Let G be a finite connected simple cubic graph polyhedrally
cellularly embedded in a closed connected surface. Let b
be its number of bare vertices after two facial-triangle
contractions, as defined in [the contraction proof](CONTRACTION.md).
Then G contains a simple cycle of length 4, 8, 16, or 32
if it is on the projective plane with b≤4, or if the
Euler characteristic is zero and b≤3 (torus or Klein bottle).
The theorem applies at arbitrary original order and imposes
no edge-width assumption. It does not claim the full conjecture.

Suppose all four targets are absent. We use the
[exact bare-star and order bound](STARS.md), writing N for the
second-core order and χ for the surface Euler characteristic:
\[
 33N\le282b-390\chi .
\]
It also handles the projective cases b≤3 and the χ=0 cases b≤2.
Thus it suffices to check b=4 or b=3, respectively. Cubicity
and simplicity of the dual give N even and F=N/2+χ.
The simple dual's 3N/2 edges require F≥6 for χ=1 and F≥7
for χ=0. In consequence, N is one of 10,12,14,16,18,20,22
for (χ,b)=(1,4), or one of 14,16,18,20,22,24 for (0,3).

## Exact integer relaxation, without a map census

For each fixed triplet (N,χ,b), give a nonnegative integer
variable \(x_{d,u,m,s,k}\) to every facial palette state.
Here 3≤d≤F−1 because the dual is simple; u,m,s count bare U,
first marks M, and second marks S with d=u+m+s, and 0≤k≤s
counts long S corners. Require u≤b. Only keep states whose
length interval \([d+m+2s+k,d+2m+6s]\) avoids the four
targets. Also omit facial triangles with s=0; all such faces
would already have contracted. Then the exact equations for
the sums over faces are
\[
 \sum x=F,\qquad
 \sum d x=3N,\qquad
 \sum u x=3b,\qquad
 \sum(s-3k)x=0 .
\]
The last equation holds because each S is incident to
exactly three face corners, exactly one of them long.

The clean 5- through 8-faces are collectively vertex-disjoint
by the [clean face pair theorem](PREVIOUS.md). For any other
face, edges adjacent to such a face must have distinct
nonbare endpoints; hence at most \(\lfloor(d-u)/2\rfloor\)
edges of that face can be clean-short contacts. In particular
the total degree of all clean short faces is at most the
sum of those capacities on all other faces. The same
bound holds using only clean pentagons on the left:
no other clean short face can supply them edges. These
are the only two inequality rows in the global model
(the second is redundant but convenient in certificate search).

For each bare star retain only the multiset of three
incident facial states, omitting endpoint labels after
performing the previously established pair and triple
tests. Each incident d≥9 face remains wildcard. Count
nonnegative integer occurrences \(y_\sigma\) of each
retained star type and impose \(\sum y_\sigma=b\).
Discard star types whose nonwildcard sectors are absent
from the fixed facial palette. For each dirty state with
d≤8, require that its total multiplicity among the
star variables equals \(u x_{d,u,m,s,k}\): that face
contributes once at each bare vertex on it. For d≥9 use
the corresponding aggregate equation matching all wildcard
occurrences to \(\sum_{d\ge9}u x\). We need no actual
edge-gluing realization of an accepted solution; every
actual embedding does yield one solution, so excluding
this relaxation suffices.

The star script regenerates the full finite palette from
wedge labels, port flags, and pair/triple cycles. The
integer systems are generated directly from the equations
above. The supplied certificate files exclude all of them
using exact arithmetic.

## Certificate verification

At each leaf, write the model as \(A z=a,\ C z\le c,\ z\ge0\).
It supplies integers y (arbitrary sign) and w≥0 such that
\(y^T A+w^T C\ge0\) coordinatewise and \(y^T a+w^T c<0\).
A feasible nonnegative z would make the left-hand weighted
row nonnegative, but also at most that strictly negative
right-hand side, a contradiction. At each branch one
integer variable is split into \(z_i\le t\) or \(-z_i\le-t-1\);
these cases exhaust all integer possibilities. Thus the
verifier uses only integer operations and equality/inequality
tests, not numerical optimization. A floating-point search
was used to discover certificates, but the replay does not
require or trust a floating-point solution.

Twelve of the thirteen systems have a single leaf. The
χ=0, b=3, N=20 system takes 71 nodes (36 leaves). The
verifier checks every branch and all 48 leaves. It therefore
gives a complete exact exclusion with no census of the
larger surface maps, proving both stated b cutoffs.

Replay: python3 verify.py. The topology is written, not
Lean-formalized.
