# Rank six: a zero-deviation distinguished row forces the elliptic endpoint

This is a restriction on the three rank-six profiles in the published
quadratic-residue reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
It does not exclude any rank-six profile with positive root deviation.
The argument uses an exact finite replay, not Lean.

Use the half-sum and half-difference of the two sign tables as in the
[structural preprint](https://isitsolved.com/journal/2611.00013/structural-obstructions-and-radical-coset-constraints-for).
In rank six let a be the six active frequency coordinates, b the
two radical frequencies, and Y=(-1)^Q V in {-14,-6,2,10}.
The six-dimensional support L of H_8((-1)^Q) may be an affine
coset (when Q is linear and nonzero on its radical). Translate the
spatial radical index so that L is the distinguished row. This
does not change Y; it cancels the radical sign factor of V.
The transform of the active sign is 8 epsilon. We consider
t=0, meaning v|L=-epsilon, so every Y sector has mean -8 and u|L=0.

## Reduction to three short ternary spectral supports

Each sector now has one of three types, listed by number of
low values (values -6 or 2):
- 0 low: all three non-origin local V magnitudes are 6.
- 2 low: the non-origin magnitudes are 2, 2, 6.
- 3 low: all three non-origin magnitudes are 2.

To verify the list, let n_2 count values 2 and n_10 count values
10. Their mean requires 3 n_10 + k + n_2 = 3, with four values
in the sector. The resulting multisets and their four-point
Walsh inverses give the three rows above, for every placement.

For each of the three non-origin spatial rows, the ternary v table
has 64 entries. Its 64-point Walsh magnitudes are 2 on some set D
of size n and 6 elsewhere. Thus its support size is 36-n/2.
All local V projections are even, so the support size of each
spatial row is even and n is divisible by four. For any nonzero
translation x, its signed autocorrelation is
-1/2 times the Walsh sum of the indicator of D at x. The
autocorrelation is even, by pairing every term with its translate.
Consequently the Walsh sums of D are divisible by four, and the
XOR of D is zero.

Since the transform is invertible modulo three, this v row is
exactly the centered ternary inverse of its signed spectrum on D.
If n=0 this row is zero, incompatible with weight 36. If n=4,
its frequency support has affine dimension at most three, and
its inverse support weight is divisible by eight, not 34.
The supplied replay rules out n=8 and n=12. It normalizes an
affine basis of D, enumerates all completions with XOR zero,
and makes the basis signs positive by one affine character.
In each case it checks the centered inverse weight, then the
entire required Walsh magnitude spectrum. There are 2,554,026
signed tables after normalization (181,945 pass the weight test);
none has the target spectrum. Hence each of the three rows
needs n>=16.

## Consequences for the three rank-six profiles

The sum of the three n is exactly the total number m of V lows,
by the three local types. Thus m>=48. On the other hand, the
separate Parseval identities at t=0 give d=172-m/2 and
h0+2h2+2m=60, 80, 100 for Q weights 112, 128, 144 respectively,
where h0 counts singular U zeros and h2 counts active U low
magnitudes. In the first two types m>=48 is impossible.

For weight 144, the published h0>=2 and m divisible by four force
m=48, each non-origin row with n=16, and d=148. Here Q vanishes
on its radical; an active U sector has mean zero and cannot have
exactly one magnitude-four entry. Thus h2 is zero or at least
two, and h0+2h2=4 forces h2=0, h0=4. All active U sectors are
flat. This endpoint remains open in this note.

Replay: compile `rank-six-zero-root-small-v.cpp` with C++20 and run it.

## Adjacent positive-deviation restrictions

For any rank-six profile, write v|L=-epsilon+e. The z deletions
contribute entries of magnitude one to e and the w sign flips
entries of magnitude two; t=z+2w. Since every spatial row has
even support, z and t are even. The mean of the Y sector a is
-8+(-1)^{q(a)} H_6(e)(a). If this differs from -8 modulo three,
the sector must contain at least one low value: both high values
are 1 modulo three, and the sector has four entries. Thus m is
at least the ternary Walsh support size of e. Modulo three e is
a signed word of weight z+w. Normalizing its affine support and
signs as above gives the exact minimum ternary Walsh support
over all signed words of each of these weights:
 
| z+w | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum support | 64 | 32 | 48 | 16 | 32 | 24 |

The relaxation allows every sign choice, without forcing it
to correspond to the fixed epsilon or a prescribed set of flips.
The minima are exact for that relaxation, and give valid lower
bounds in the original problem. The published h0 bounds and
Parseval imply m+t <= 28, 39, 49 for weights 112, 128, 144
respectively. Consequently the weight-112 profile cannot have
t=2; at t=4 it can only have four deletions and no flips, and
at t=6 it can only have two deletions and two flips. For all
three weights, a single flip alone is impossible, and so is
a single flip with two deletions or three flips with no deletions.

Replay the small-root support minima with
`python3 rank-six-small-root-change.py`.
