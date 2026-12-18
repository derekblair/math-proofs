# A modulo-eight reconstruction for the last rank-four cases

This is a finite reduction for the 33-site, minimum-cut-twelve,
weight-136, rank-eight, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
with seven-dimensional minimum span and restricted polar rank
four. The previous results leave 15, 17, or 19 singletons.
The [origin trade](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-ORIGIN-TRADE.md)
means the remaining searches can be organized at 17 and 19.
This note describes an exact integer relaxation; it is not
a Lean verification or an answer to the full problem.

## Doubletons enter this test only through their XOR

Use the affine bent plane as the zero sheet and write
$S_x$ for the odd-weight sites in sheet $x$. Let $M_x$
be its centered mass and $F_x(y)$ its centered Walsh
transform at tangent frequency $y$. If $d_x$ is the XOR
of the doubletons on that sheet, then
[
 F_x(y)\equiv M_x-2\operatorname{cut}_{S_x}(y)
               +4(d_x\cdot y)\pmod8 .
]
For a negative anchor $t$ on the sheet, absorb its
contribution by replacing $d_x$ with $d_x+t$ in this
formula. When the anchor itself is a doubleton, its
cancellation leaves an unmarked ordinary sheet.
The possible XOR values for any required doubleton
count are obtained exactly by a subset dynamic program
on the unused sites. In the negative-anchor case it
suffices to allow the union of all the corresponding XOR
values for the permitted anchor positions. This may
forget constraints, which is safe for an exclusion.

The masses come from the exact radical palette and fix
the required size in each sheet. The half-cut parity
of $S=\bigcup S_x$, plus the linear term specified by
the total effective XOR, gives the restricted digit.
This imposes the radical and tangent XOR conditions
independently from the numerical palette tests.

## The positive quadratic case

For weight 48 the digit is the same on every radical
lift of a tangent frequency. At one of the six
digit-one tangent frequencies, the eight lifted values
have absolute value four. Their inverse Walsh data
$F_x$ are even and have squared sum 16. Consequently
either exactly one $F_x$ has magnitude four, or
exactly four have magnitude two. The residues modulo
eight distinguish these possibilities, and in the
latter case determine all four signs (the negative
sign parity is odd).

At a nonzero digit-zero tangent frequency the lifted
values are $0,\pm8$. The vector of sheet transforms
therefore has the form $W_8 u$, where
$u\in\{0,\pm1\}^8$ and $W_8$ is the unnormalized
eight-site Walsh matrix. Enumerating the $3^8$ choices
gives, for each projected residue vector, the exact
set of possible numbers of zero entries. Summing
these possibilities across fibres and adding the
known radical zeros tests the global moment budget
without committing to a choice of doubleton sites.

The positive case at 19 uses centered plane masses
6, 8, 10; at 17 the additional type is mass 4.
In each case the centered mass on the plane is
the actual unsigned mass there, minus one if the
origin lies on the plane. Its permissible interval
comes from the plane occupancy bound (twelve through
zero, eleven away) and the exterior energy bound.
The 19-singleton intake retains the ordinary exterior
counts 8, 10, 12; the 17-singleton intake also allows 6.
A possible positive origin is the unique position
where $|(H-L)/2|=2$; it is omitted from the centered
odd-weight set. The energy bound and the normal form
include the resulting single magnitude-four exterior
coefficient or magnitude-five plane coefficient
when permitted. Every 17-singleton doubleton-origin
case is already in the 19-singleton unmarked search.

## The balanced quadratic case

For weight 64 the radical digit is a nonzero linear
functional $z\mapsto b\cdot z$. Group the sheets into
four pairs $x,x+b$. At tangent frequency $y$ the paired
vectors for digit one and zero are respectively
[
 G_x=F_x-(-1)^{q(y)}F_{x+b},\qquad
 J_x=F_x+(-1)^{q(y)}F_{x+b}.
]
Their residues are determined by the XOR of the
doubletons in the two paired sheets: the sign on a
multiple of four is immaterial modulo eight.

The four digit-one outputs have magnitude four.
Thus the four $G_x$ either have one magnitude four
and three zeros or all have magnitude two with
odd negative parity. This is again an exact residue
test. The possible zero counts in the digit-zero
fibre come from reducing $2W_4 u$ modulo eight for
$u\in\{0,\pm1\}^4$. This smaller table has 81 inputs.
A necessary matched quartet of pair XORs can then
be passed to a full signed reconstruction. The latter
still checks the actual supports, not merely residues.

At nineteen, weight 64 requires origin multiplicity
one or two, with zero budget three or seven.
Both centered cases are anchor-free. The bent-plane
mass is six or eight, and the saturated exterior
has ten or twelve unit cells (in the exterior
normalization). There are 420 admissible mass
vectors, counting the seven possible nonzero radical
digits. The pair parity restrictions continue to
apply to all these vectors. At seventeen, weight 64
requires a doubleton origin, already covered by the
nineteen-singleton search; lower counts have no
balanced case by the moments.
