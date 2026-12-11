# All rank-six profiles have positive root deviation

The last zero-deviation rank-six case of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897)
is ruled out. This does not exclude any entire rank-six profile.
The proof uses exact finite checks, not Lean.

The [half-difference argument](RANK-SIX-ZERO-ROOT.md) leaves only
the rank-six weight-144 endpoint at zero deviation: d=148,
48 V lows, and 16 magnitude-two entries in each non-origin V
spectrum. Hence each of the three non-origin spatial v rows
has support 28 and its complementary u row has support 36.
At the endpoint U has exactly four singular zeros and all
36 active sectors flat. Its distinguished inverse row is zero.

## Reduce the half-sum to one of two local spectra

A flat active sector has four entries ±12 summing to zero, so
its inverse has magnitude twelve at exactly one non-origin
position and zero at the other two. A singular sector with
no zero has the same property with magnitude eight. A singular
sector with two zeros has inverse magnitude four at exactly
two non-origin positions. A singular sector with four zeros
is entirely zero. Counts of singular zeros must be even because
the spectrum has sum zero.

For each non-origin u row let A,S,D count magnitudes 12,8,4.
Parseval at support 36 gives 9A+4S+D=144. Its signed
ternary Walsh support has size S+D, since only magnitudes four
and eight survive mod three. A ternary Walsh support of size
zero or three is impossible: the former gives the zero inverse,
and the latter has affine dimension at most two, making the
inverse support weight a multiple of sixteen, not 36.

If all four singular zeros occupy one sector, then D=0 in
all three rows and the positive S counts are multiples of
nine summing to 27. Thus all have S=9 and A=12.

Otherwise two sectors have two zeros each. Then sum S=26
and sum D=4, with each D at most two. The D counts are a
permutation of (0,2,2) or (1,1,2). The equation above gives:
- For D=0, the ternary support size is at least nine.
- For D=1, it is at least twelve (the size-three option is impossible).
- For D=2, it is six, fifteen, or twenty-four.

The three support sizes must sum to 30, so at least one D=2
row has size six; that row has S=4 and A=14.

## Replay

The verifier enumerates every affine-normalized ternary
support and sign assignment of sizes six and nine, again
using an affine character to make the designated basis signs
positive. Among 23 and 32,464 signed normalized tables,
respectively, exactly 10 and 6,500 have centered inverse
weight 36. None has the required full magnitude counts.
This eliminates both possibilities and hence all three
rank-six cases with t=0.

Replay: `python3 rank-six-zero-root-flat-u.py` with NumPy.

## Two deletions at the weight-144 endpoint

In this same quadratic type, t=2 is impossible as well.
A single flip alone already fails the half-difference defect
bound. For two deletions, the signed root perturbation has
two terms: the normalized V means differ from -8 by ±2 on
exactly 32 directions. Each of those directions needs a
V low, so m>=32. The two occupied U root positions give
magnitude two on an affine frequency hyperplane. The weight-36
active set of the six-variable elliptic quadratic meets that
hyperplane in 16 or 20 points. Each such U sector needs an
active low, since the inverse mean of four values all ±12
is divisible by three. Thus h2>=16, and
h0+2h2+2m+2t>=2+32+64+4=102>100, a contradiction.
