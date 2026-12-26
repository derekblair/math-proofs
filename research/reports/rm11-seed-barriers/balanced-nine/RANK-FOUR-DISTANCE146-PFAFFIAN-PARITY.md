# Pfaffian parity forces eight zero-defect sectors in the one-flip case

The two even-support profiles left at anisotropic rank four, distance
146, in Lou–Xu–Wang Open Problem 1 satisfy a common parity law. In the
one-flip profile (t,m,w)=(2,16,1), every V sector has an **even** number
of defects. Thus at least eight of the ten sectors of mean -2 have
no defect. This does not close either remaining profile. The
argument is written mathematics, not Lean verification.

## Polar rank can be read from a squared-energy residue

For any even integer vector J, the Hamming weight of its parity
word J/2 mod 2 is congruent to sum_z (J(z)/2)^2 modulo four:
an odd square is one and an even square is zero modulo four.

For a Boolean quadratic in four variables the Pfaffian of its
polar matrix is one exactly when its weight is two modulo four.
Indeed a nonsingular alternating polar matrix has rank four and
the weights are 6 and 10; a rank-zero or rank-two polar matrix
has weights among 0, 4, 8, 12 and 16. These weight and rank facts
can also be replayed directly on all 2,048 quadratics in the
[twenty-defect pencil checker](rank-four-m20-even-pencil.py).

As in the [pencil argument](RANK-FOUR-M20-EVEN-PENCIL.md), let
B_u=J_u/2 mod 2 and B_v=J_v/2 mod 2. The adjusted word C_v=B_v+
1_{z != 0} for mean -4, or C_v=B_v+1_{z = 0} for means -2/-6,
is quadratic in radical position z. The two adjustments differ
only by the constant one, so they have the same effect on
polar matrices. The U word B_u is quadratic with no adjustment.
The polar matrices of B_u and C_v are M(a) and M(a)+D for an
affine matrix-valued map M and fixed D.

In an active U sector with k magnitude-four coefficients,
Parseval gives sum_z (J_u/2)^2=36-2k. Therefore its Pfaffian is
k mod 2. In a singular U sector with h zeros the same sum is
16-h. Its Pfaffian is one exactly when h is two modulo four.
In both profiles k is even by the
[previous integer check](RANK-FOUR-DISTANCE146-EVEN-COUNTS.md).
Thus P=Pf(M(a)) vanishes on {q=1}; as before the only Boolean
quadratics with this property are 0 and 1+q. The second
possibility forces all six singular sectors to have at least
two zeros with count two modulo four. A singular sector cannot
have **exactly two** zeros, since the zero positions have XOR
zero as shown in the same integer check. It would follow that
each has at least six, contradicting total h0<=16.
Therefore P is identically zero in both profiles, and the
second Pfaffian P'=Pf(M(a)+D) is affine.

For V let k count low entries and n2 count the ones at value 2 in
the sign-normalized sector Y. Its mean r is -4, -2, or -6.
Writing L=2(14+r), the mean rule is 3 n10 + k + n2=L.
Parseval using Y in {-14,-6,2,10} gives
sum_z (J_v/2)^2=49-L/2-2k. For r=-4 this is 39-2k and the root
B_v(0) is zero, so the adjustment to C_v replaces its weight by
15-weight(B_v). For r=-2 or -6 the root B_v(0) is one and the
adjustment subtracts one from its weight. In all three cases
weight(C_v) is 2k modulo four. Hence in either profile P'(a)
equals the parity of the V defect count. In the twenty-defect
profile, at least twelve singleton sectors force P'=1. This
recovers its odd-count result without the 38,005-row local check.

## The one-flip profile has only even V defect counts

The ten mean -2 sectors (easy) form the weight-ten set of a
bent quadratic, and the six mean -6 sectors (hard) are its
complement. Easy sectors cannot have exactly one defect; hard
sectors must have at least one. These facts also follow
immediately from the mean equation modulo three, or from
the [prior one-flip argument](RANK-FOUR-ONE-FLIP-ODD-EXCLUSION.md).

With total defect count 16, P' cannot be constantly one: ten
easy odd sectors alone would use at least 30 defects. If P'
were nonconstant affine, its eight odd sectors would form an
affine hyperplane. Let r be the number of these eight sectors
which are easy. Then r is 4 or 6, since the weight-ten bent set
meets every affine hyperplane in 4 or 6 points. The eight odd
sectors would use at least 3r+(8-r) defects; there would also
be 6-(8-r)=r-2 even hard sectors, each costing at least two.
The total would be at least 4r+4 >= 20, a contradiction.
Consequently P'=0 and every sector has an even defect count.

Each of the six hard sectors now needs at least two defects.
The remaining budget is four, so at most two easy sectors
can have any defect. Equivalently, start from a count of two
in each hard sector, zero in each easy sector, and add two
increments of size two, with repeats allowed.
