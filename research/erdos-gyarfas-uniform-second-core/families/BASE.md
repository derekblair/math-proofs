# A uniform triangle-density bound for short power cycles

Let \(G\) be a finite connected simple cubic graph polyhedrally
cellularly embedded in a closed connected surface of Euler
characteristic \(\chi\). Contract all original facial triangles.
Write \(T\) for the number of facial triangles in this first
quotient, and \(b\) for its unmarked vertices outside those
triangles. With no 4-, 8-, 16- or 32-cycle in \(G\), we prove
\[
 T\le \frac{914}{425}b-\frac{144}{17}\chi,\qquad
 |V(G_2)|\le \frac{6212}{1275}b-\frac{154}{17}\chi,
\]
where \(G_2\) is the second quotient, contracting the first
quotient's facial triangles. These are uniform: neither original
order, face lengths, the number of bare vertices, nor edge-width
is bounded. In particular, exceeding the triangle/ordinary
threshold forces a target cycle. If \(u\) counts original vertices
outside facial triangles, then \(u=b+T\): the first inequality
can be written \(1339T\le914u-3600\chi\). This is a partial
structural result, not the unrestricted conjecture.

## Geometry inputs

Use the [two contractions](CONTRACTION.md) (second quotient still
simple, cubic and polyhedral). Its vertex types U, M, S have
original module orders 1, 3, 7 respectively; they count bare
vertices \(b\), untouched first marks, and the \(T\) second marks.
A simple quotient d-cycle with m marked M, s marked S, and k
long S-port traversals lifts all original lengths in
\([d+m+2s+k,d+2m+6s]\). Each S has exactly one long facial
corner. A second-core triangular face with no S would have
already contracted and is absent.

Use the existing [bare-star](STARS.md) and [face-contact cut](HALL.md)
geometry. At a bare U, enumerate the three incident facial sectors
of sizes 3 through 8, along with their U/M/S counts, long counts,
and flags at their common spoke endpoints. Discard sectors and
two-/three-face unions forcing a target interval. Unions have
simple boundaries by the cubic/polyhedral argument in STARS.md.
Also allow an unconstrained degree≥9 wildcard per sector; omit
tests involving it, making this a safe overapproximation.
After taking the surviving multisets of sector *types*, suppressing
spoke labels and flags, the script regenerates 1,323 star types.
Every actual bare star is among them.

## Homogeneous relaxation, with unbounded face degrees

Enumerate the feasible finite palette through degree 12:
\(x_{d,u,m,s,k}\ge0\) is the count of faces of the stated
type, with \(u+m+s=d\), the exact cycle test and the
no-S triangle rule above. Add five tail variables:
\(x_\infty\), the number of faces of degree at least 13,
and \(u_\infty,m_\infty,s_\infty,k_\infty\), their respective
U, M, S, and long **corner incidence totals**. Their total
degree is \(u_\infty+m_\infty+s_\infty\), so this is at least
\(13 x_\infty\), and \(k_\infty\le s_\infty\). We impose no
other regularity assumption on these faces.

The exact global rows are:

- total U incidence \(3b\);
- \(\sum_{\rm all\ faces}(6-d)=6\chi\), including the tail as
  \(6 x_\infty-u_\infty-m_\infty-s_\infty\);
- total S incidence minus three times total long incidence is zero;
- the sum of counts of the 1,323 bare-star types is \(b\);
- each finite dirty facial state of degree at most eight appears
  among the star counts precisely \(u\) times its face count;
- wildcard multiplicity is exactly the U incidence on degree≥9
  faces, including the total \(u_\infty\).

There are nine possible clean short states of degrees 5 through 8
(no clean triangle or square). Their faces are collectively
vertex-disjoint, by [clean pair lifts](PREVIOUS.md).
For every nonempty subset of these states, collect its contact
demand (degree times count). It can be supplied only by finite
outside states compatible along some edge, using the exact
shared-edge pair test in HALL.md; each such outside face offers
at most \(\lfloor(d-u)/2\rfloor\) slots, since endpoints are
nonbare and contacts vertex-disjoint. Additionally the tail
offers at most \((m_\infty+s_\infty)/2\) such slots; we
allow it to supply any clean short state, ignoring compatibility
and the floor. This keeps the cuts valid for every face degree.
All variables are nonnegative and may be relaxed to real numbers.

## Exact certificates, two bounds

Take as objectives the negatives of total S incidence and total
degree, respectively (negatives of \(3T\) and \(3|V(G_2)|\)).
For each, the supplied rational combination uses equality row
multipliers of either sign and nonpositive inequality row
multipliers for inequalities written left \(\le\) right.
The combined coefficient of every nonnegative variable is
at most its objective coefficient. Hence the objective is at
least the weighted sum of right-hand sides. The only nonzero
right sides are \(3b\), \(b\), and the Euler \(6\chi\).
Keeping those symbols in the right-hand side gives exactly the
two displayed bounds. In the generated matrix the Euler
\(6\chi\) is on the left as \(-6\chi\) for search convenience;
the verifier checks this column and the certificate bounds
for all the actual face/star/tail variables. The inequality
therefore applies for any Euler characteristic, not only the
nonnegative \(\chi\) used in the certificate search.

The original module counts give
\[
 |V(G)|=3|V(G_2)|-2b+4T
 \le \frac{9018}{425}b-\frac{1038}{17}\chi .
\]
For instance, on the projective plane a map with
\(425T>914b-3600\) necessarily has a cycle of length
4, 8, 16 or 32. This improves the earlier coarse
triangle threshold \(33T>249b-390\) derived only
from the maximum bare-star charge.

Replay uses \`python3 verify.py\` and exact fractions only.
A numerical solver was used to discover the multipliers, not
to verify or justify them. The topology is written rather
than formally checked in Lean. The result is not a statement
about publication priority.
