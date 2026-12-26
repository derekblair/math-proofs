# Two origin types at seventeen are excluded by the modulo-eight check

In the seven-dimensional, restricted-polar-rank-four case
of the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
seventeen singletons cannot have an empty or singleton
origin. This is a written reduction and an exact finite test,
not a Lean verification or a solution of the original problem.

The moment identity $4v=36+8s+16n_0-3g_0$ forces
restricted quadratic weight 48 when $s=17$ and
$n_0\le1$. The zero budgets are seven and eleven.
The positive digit is constant on each set of eight
radical lifts, with six digit-one tangent frequencies.

For $n_0=1$, centering gives a nonnegative vector
$1_S+2,1_D$ with sixteen unit sites and eight doubletons.
For $n_0=0$, centering gives $1_S+2,1_D-2\delta_t$
with eighteen odd sites, eight doubletons disjoint
from them, and the negative anchor $t\in S$.
The digit and sheet transforms are tested by the
[modulo-eight reconstruction](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-MOD8-RECONSTRUCTION.md).

## Intake and coverage

The through-origin plane contains at most twelve
units of mass, the away-origin plane at most eleven.
Thus the number of ordinary exterior unit cells is
at least five or six, depending on whether the origin
itself counts there. The squared-energy congruence
makes the number of magnitude-two coefficients of
$H$ even. Their permitted counts in the intake are
6, 8, 10, 12. A single magnitude-four exterior
coefficient is permitted at a positive singleton
origin, with six or eight ordinary exterior units.
On the bent plane the odd squares cost 16 at baseline;
the excess energy determines the allowable counts
of magnitude-three coefficients and a possible single
magnitude-five coefficient. The latter can occur
only at the positive singleton origin.

In normalized coordinates set $J=(H-L)/2$ for each
allowed bent phase. Reject a coefficient of magnitude
above two and reject multiple magnitude-two sites:
only the origin can have that coefficient. Remove
the unique such site from the effective support in
the singleton case. The remaining effective support
size is sixteen for a singleton origin or eighteen
for an empty origin (which has no magnitude-two
coefficient in $J$). A marked negative anchor must
be one of those eighteen sites. The centered plane
mass is even and lies in $\{4,6,8,10\}$, with at
most three doubletons on the plane.

The exact intake retains 960,764 normalized supports
in 3,012 outer groups: 327,230 size-sixteen and
633,534 size-eighteen supports. Enumerate the radical
mass vectors, effective doubleton XORs, allowable
negative-anchor sheets and phases. The residues must
satisfy the digit-one magnitude masks and the
digit-zero projected palettes with the exact zero
budget, as well as the total XOR equation. This
relaxation reached no terminal match among all supports.
The [complete terminal log](w136-rank7-r4-positive-seventeen-mod8-1317-terminal.log)
covers all groups, and the
[source archive](w136-rank7-r4-positive-seventeen-mod8-1317.tar.gz.b64)
includes the prepared cubic input and a replay.

The [origin trade](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-ORIGIN-TRADE.md)
also excludes the remaining doubleton origin at
fifteen, by reusing the singleton-origin search at
seventeen. A doubleton origin at seventeen is
covered by the still-separate reconstruction at
nineteen. Thus the remaining effective cases can
all be sought at nineteen.
