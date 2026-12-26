# Nine flips at half-distance 168 are impossible

In both surviving rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
the nine-flip branch at d=168 is impossible. Only the seven-flip
branch now remains at this distance. Neither full rank-eight
profile is closed and there is no Lean claim.

## Force a small side with a six-term correction

By [the flip-shape screen](RANK-EIGHT-D168-RESIDUAL-FLIP-SHAPES.md),
translate coordinates so F is the union of the nonzero vectors
in three 2-planes P_1,P_2,P_3 in direct sum. This preserves the
Walsh bounds; a spatial translation multiplies the corresponding
spectra by a common character and does not change polar rank.
Take c nonzero in P_1 and split by the two frequency hyperplanes
for that direction. The ternary low support E has size m=19.
Its Walsh pair-sum requirements for this cut consist of 56
crossing and 88 noncrossing directions. Indeed H(1_F) has ternary
support at precisely those characters trivial on exactly one
or two of the three planes, with four lifts per character of
their six-dimensional span. The cut counts are direct from this
product of three four-point character spaces.

If i≤9 of the low frequencies are in the smaller side, crossing
pair capacity is i(19−i), and within-side capacity is
binomial(19,2)−i(19−i). Comparing with 56 and 88 forces
4≤i≤6. Hence the small side lies in an affine hull of dimension
at most five. Let A be its centered half-row's integer transform,
and T the signed transform of its correction as in
[the half-row argument](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md):
```
2 A - 6 T = sigma b,     b in {12,-4,-20,-36}.
```
A vanishes outside the affine hull of the ternary low frequencies,
so at least 96 entries vanish.

Use the spatial quotient along c, represented in a complement
containing P_2 and P_3. Of the flip points, the other two nonzero
points of P_1 pair with each other; this projects them to a single
nonzero point u. The point c projects to zero and is unpaired.
The other six points project to the nonzero parts of P_2 and P_3
and are unpaired. Each unpaired position supplies exactly one
term across the two corrections, as in the
[170 circuit proof](RANK-EIGHT-D170-CIRCUIT-EXCLUSION.md).
At the paired position the two correction values are one nonzero
sign and one zero: the odd half-row terms vanish and the two
projected combinations of the epsilon signs are their sum and
difference, divided by two. Thus the correction positions partition
these eight projected points between the two sides.

The small side's correction cannot have at most four terms: its
affine rank would then be at most three and the half-row rank
lemma would force the side to span affine dimension seven.
At zeros of A, |T| is two or six, so the correction size is even;
it must be six or eight. The XOR of all its spatial support points
must vanish, since with nonzero XOR the parity of the number of
negative signed characters would vary and at most 64 of the 128
frequencies could attain the required parity for |T| two or six.
The XOR of all eight projected points is u≠0. The only pair of
points whose XOR is u is {0,u}, by the direct sum. The correction
therefore uses exactly the six nonzero points of P_2 and P_3.

## Compare two quadratic signs

Each of the two triples contributes its signed character sum
to T. The product of the three character phases on a plane's
nonzero points is +1. At any zero of A the number of negative
terms in the six-term sum must be even (sum of six signs of
magnitude two or six), so the two triple sign products agree,
say equal to delta. For each triple its signed character sum is
3 delta at one value of the two-bit restriction and −delta
at the other three. Let J_2 and J_3 indicate those special
values, functions of two linear bits per plane.

If both indicators are one, T=6 delta and the equation at
A=0 requires sigma=delta. If exactly one is one, T=2 delta
and sigma=−delta. If neither is one, T=−2 delta and
sigma=delta. Thus at every zero of A the quadratic sign sigma
agrees with delta·(−1)^(J_2+J_3), a sign of quadratic polar
rank at most four. The restriction of the ambient rank-eight
polar form to a 7-dimensional frequency side has rank six,
so the two sign exponents are distinct. Their difference has
degree at most two, so its nonzero set has size at least 32
on the 7-cube, by the elementary minimum distance of RM(2,7).
For completeness, the degree-d minimum weight 2^(n−d) follows
by writing a nonconstant polynomial as x_i P+Q for a variable
it uses and inducting on the nonzero derivative P, since each
nonzero P gives a one in at least one of the two slices.

The difference vanishes wherever A does, and A is supported
on the small side's affine hull. Therefore that hull has
dimension at least five. Since the side contains at most six
points, it is exactly an affine basis of size six and rank five.

## An affine basis of peaks cannot lie in the correction's peak flat

Normalize the six signed low coefficients to 0 and the five
basis vectors, all positive. In five variables its centered
inverse integer Walsh spectrum has magnitude nine at the
six frequencies of Hamming weight four or five,
an affine basis. Replication up to sign to seven variables
multiplies this to 36 on an affine basis of its actual
five-dimensional hull. The bounds |b|≤36 and |T|≤6 in the
half-row identity force |T|=6 at every one of those peaks.
But the magnitude-six locus of a six-point signed transform
is where all characters align. Those positions form one
affine flat of codimension four, since the six spatial
correction points have affine rank four. (Equivalently, both
plane restrictions must take their special values.) It
cannot contain a five-dimensional affine basis. Contradiction.

Run `python3 rank-eight-d168-nine-flip-replay.py` for the direct
cut counts, the small quadratic-sign table and peak basis.
