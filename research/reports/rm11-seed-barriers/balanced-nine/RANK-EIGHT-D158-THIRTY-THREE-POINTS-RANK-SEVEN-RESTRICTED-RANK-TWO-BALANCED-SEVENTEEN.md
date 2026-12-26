# The balanced rank-two digit excludes seventeen singletons

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
take a seven-dimensional minimum-direction span U on which the
restricted quadratic digit has polar rank two. If that digit
is balanced, there cannot be exactly seventeen singleton
cells. The [weight-32 digit and seventeen singleton cells](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-FIFTEEN.md)
are not treated here. This is a written reduction with exact
external verification, not an end-to-end Lean proof.

At restricted digit weight 64, the first two moments force
the origin to be a doubleton, and exactly three nonzero
directions in U have W=1. After a linear change of coordinates,
the digit is q=ab XOR c, with three independent coordinate
linears. There are four 16-point blocks with q=0. The total
weight of the next cut bit K on those four blocks is 60.
The cubic part of K is determined by the singleton sites A
and the correction abc from dividing the integer expression
-2q by four; the latter follows from q=ab+c-2abc over the
integers.

All four blocks have the same cubic terms in their four
remaining coordinates. If those terms were nonzero, no
block would be constant and each would have even weight
at most 14. Therefore the common cubic terms vanish.
A nonconstant quadratic on four coordinates has weight
at most 12. Thus three blocks are constant one, and the
block containing zero has weight 12. The three quadratic
derivatives in the four tail coordinates must agree and
have rank two.

The exact Walsh/cubic normalization yields 390,758
balanced-digit rows. The preceding filter leaves 3,407
rows and 3,285 distinct geometric charts. Enumerate
the quadratic and linear portion on the zero block,
then independent affine additions on the other three
q=0 blocks, and the three remaining cross terms. This
gives 13,272 words across the 1,659 distinct cubic forms.
The normalized singleton span always contains all three
coordinate linears of q; an outside c direction would
have no tail-quadratic derivative, violating rank two.

Let D be the eight doubleton sites. In the annihilator of
the singleton span, q=0, W_A=17, and nonzero W_D must
be -8 or -4. For singleton rank at most five their
sum with W_D(0)=8 is negative, impossible. At singleton
rank six the two quotient masses of D are (0,8) or
(2,6). The origin is in D, so only (2,6) is eligible,
but the six-site outer side cannot have Walsh magnitude
at most four in every nonzero tangent direction.

For the full-rank singleton span, there are 848 A,K
checks. The augmented Gram and affine-annihilator
bound from the [thirteen-singleton reduction](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-THIRTEEN.md)
leave 46. The Fourier levels of D differ by eight
where there are two options. Their sum and squared
sum pin the number of high choices and their weighted
sum. For every remaining case, at one physical site
both its permitted occupancies are impossible: under
the corresponding required count in the two character
halves, the smallest and largest weighted sums cannot
reach the target. A separate verifier recomputes these
46 contradictions with integers and no optimizer.

The [source](w136-m33-min12-rank7-restricted-r2-balanced-seventeen-1040.tar.gz.b64)
and [fresh terminal](w136-m33-min12-rank7-restricted-r2-balanced-seventeen-1040-terminal.log)
reproduce the result from the [public cubic data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat)
with Python 3 and C++20. Decode and extract, then run
`bash replay.sh PATH_TO_CUBIC_DATA`.
