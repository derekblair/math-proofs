# Restricted polar rank four has at most nineteen singletons

In the seven-dimensional minimum-span, restricted-polar-rank-four
case of the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
twenty-one singletons are impossible. This is a paper
reduction and an exact finite check, not a Lean verification
or a resolution of the original problem.

The [preceding exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-BALANCED-TWENTY-ONE-EXCLUSION.md)
leaves only restricted quadratic weight 48 at $s=21$.
Thus its digit is constant across the radical lifts,
and the tangent rank-four quadratic has six ones on
its sixteen frequencies. The total number of value-one
unsigned Walsh coefficients is $v=15+4n_0$.

## Exterior energy and the origin

Write $H=2(X+\delta_0)+L$ and let $C$ be the affine
four-plane supporting the quadratic sign $L$.
A through-origin plane contains at most twelve units of
unsigned mass, and any other plane at most eleven.
If the plane contains the origin, at least nine singleton
sites are outside. The exterior squared energy is a
multiple of eight and at most 48, so the exterior has
ten or twelve magnitude-two entries.
If $C$ omits the origin and zero is a singleton, at
least nine other singletons are outside; its sign must
cancel, since its positive alternative would cost
sixteen additional energy. If it is not a singleton,
the origin contributes an exterior magnitude-two entry,
and there must be twelve of those entries including the
origin. At ten outer entries, $C$ has one magnitude-three
entry and fifteen unit entries. At twelve, all sixteen
entries on $C$ have magnitude one.

In coordinates where $C$ is the zero sheet, take every
signed nondegenerate quadratic $L$ and set $J=(H-L)/2$.
Except at the true origin, its nonzero sites are precisely
singletons, of magnitude one. If an entry has magnitude
two, it is the origin and is itself a singleton; remove
that entry from the effective set $S$ below. Otherwise
write $S=\operatorname{supp}J$.

The centered unsigned vector $T$, whose spectrum is
the original unsigned spectrum minus one up to translation
sign, falls into the following cases.
- For origin multiplicity one, $T=1_S+2,1_D$,
  with $|S|=20$ and six doubletons in $D$. This also
  covers the unique possible magnitude-two entry of $J$.
  Forgetting its marked location only enlarges the search.
- For origin multiplicity zero, $T=1_S+2,1_D-2\delta_t$,
  where $|S|=22$, $t\in S$ is the marked origin, and
  $D$ consists of six doubletons disjoint from $S$.
- For origin multiplicity two, its doubleton term
  cancels $-2\delta_t$, so $T=1_S+2,1_{D'}$ with
  $|S|=22$ and five remaining doubletons. The spectrum
  no longer depends on the choice of origin in $S$.

Every effective set $S$ has XOR zero, and its binary
Gram matrix is the polar matrix of the restricted digit.
These statements are independent of translating the
origin: adding or removing the marked location and
then translating an odd-size set has exactly the
claimed effect on the XOR and Gram data.

## Quotient masses and digit-one masks

In all cases the centered mass on $C$ is eight or ten,
with at most one doubleton term there. For example,
when $C$ contains zero there are eleven or nine actual
singletons in it, and its unsigned mass bound is twelve;
subtract one to center. When $C$ omits zero the
corresponding actual counts are ten or eight, with the
mass bound eleven. When it omits a non-singleton origin,
there are ten singletons on $C$ and no doubleton there.

The eight radical values have $T(0)=32$ in frequency
coordinates, and seven other values $0,\pm8$.
The maximal centered mass on $C$ would thus be eleven.
Mass ten forces one zero among the seven. Mass eight
forces either three zeros, or one zero and one negative
relative to the maximal pattern. This gives 84 mass
vectors after inversion. All masses are even. For a
fixed vector the occupancy fixes the doubleton count
in every sheet.

At a tangent frequency with digit one, let $F_x$ be
the centered transform in sheet $x$. The eight lifted
values all have magnitude four, so
$\sum_x F_x^2=16$. Each $F_x$ is even and
$F_x/2\pmod2$ is determined by the sheet mass and the
cut parity of its odd-weight sites. The doubled terms
and a negative anchor do not change the cut parity.
The only solution patterns to the square equation are
four entries of magnitude two or one of magnitude four.
Thus, if four sheets have odd half-transform, the four
magnitudes are fixed and the others must be zero.
If none do, exactly one sheet must supply magnitude four.
Any other parity count is impossible. This turns the
six square equations into disjoint mask cover constraints,
in addition to the XOR equation for the tangent digit.

## Exact check

The [cubic-plus-flat intake](RANK-EIGHT-D158-RANK-SEVEN-QUARTIC-EXTERIOR-NORMAL-FORMS.md)
provides all 123,544 rows at the two permitted energy
profiles. Normalize $C$ and choose every bent sign $L$.
The output has 800,876 normalized support pairs of
size 20 and 446,156 of size 22 after the unsigned
occupancy, XOR and polar tests. Removing origin
restrictions in the two anchor-free cases is an
over-approximation; in the remaining case the program
checks every possible negative-anchor position consistent
with the quotient data.

The exact search enumerates every admissible doubleton
set in each sheet, each tangent linear phase, and each
quotient mass pattern. It matches the six masks and
the XOR. For a match it computes all eight lifts at
every nonzero tangent frequency, verifying the actual
signed digit palettes and the zero budget
$v\in\{15,19,23\}$. Of 5,489,324,544 digit-one magnitude and XOR matches,
none reaches the full palette
and budget. The [terminal log](w136-rank7-r4-positive-twenty-one-1234-terminal.log)
covers all 1,247,032 support pairs in 2,407 outer groups.
The [source archive](w136-rank7-r4-positive-twenty-one-1234.tar.gz.b64)
includes the prepared public cubic input and a full
replay script.

Together with the prior exclusions, this gives the odd
singleton ceiling nineteen at restricted polar rank four.
Lower counts and the full eight-dimensional minimum span
are not excluded here.

A [fresh source replay](w136-rank7-r4-positive-twenty-one-1234-fresh.log)
regenerated the cubic-plus-flat intake and all 41 shard
results. Each shard's terminal counts matched the first
pass exactly.
