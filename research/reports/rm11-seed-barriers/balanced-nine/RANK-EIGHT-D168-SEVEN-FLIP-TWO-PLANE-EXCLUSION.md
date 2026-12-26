# The rank-four seven-flip shape at d=168 is impossible

For both remaining rank-eight quadratic types of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
the [quotient census](RANK-EIGHT-D168-RESIDUAL-FLIP-SHAPES.md)
leaves two types of seven-flip sets. This rules out affine rank
four. At d=168 the sole remaining shape is the rank-five
six-point circuit plus an exterior point. Neither whole
rank-eight case is solved and this is not Lean verification.

## The flip shape and its cuts

The 25 normalized rank-four survivors have exactly two distinct
four-point affine dependencies and one six-point dependency
(the symmetric difference of the first two), by direct replay.
The two four-point affine planes meet at one point, so after
translation F is their union P∪Q, with intersection {0} and
four-dimensional direction span V=P⊕Q. Here m=21.

For any nonzero spatial pairing direction c in V, projecting
F along c gives a set of affine rank at most three. At least
two flip points are paired: if c is in P or Q this happens
inside that plane, and otherwise write c=p+q for nonzero
p in P and q in Q. Thus there are at most six projected
positions, and each of the two signed correction words is
supported in a 3-flat and uses at most six terms.
The [integer half-row argument and exact signed join](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md)
therefore apply on both sides. The rank lemma forces each
side to affinely span seven, hence to have at least eight
low points. The nine-point signed join excludes size nine for
corrections supported on at most six points in a 3-flat.
As the two sides total 21, the smaller side must have
size eight or ten, for every nonzero c in V.

## The projected pair counts are impossible

Let v be the 16 occupancies obtained by projecting the
21-point low spectrum to V*. Let S(c) be their integer
Walsh transform. Then S(0)=21, and for c≠0 every |S(c)|
is five or one. Let k count the fifteen nonzero c with
|S(c)|=5. Parseval gives
```
sum v^2 = (456+24k)/16.
```
The unsigned flip transform H(1_F) is nonzero on all
sixteen frequencies annihilating V (value seven), hence
the pair-sum requirement needs at least fifteen nonzero
directions with quotient difference zero. The exact number
of available unordered pairs at quotient difference zero
is sum binomial(v_j,2)=(15+3k)/4. Thus k≥15, so k=15.

It follows that S(c)^2=25 at every nonzero c. Inverting the
squared Walsh transform gives autocorrelation (441−25)/16=26
at every nonzero quotient difference, or thirteen unordered
pairs for each such difference. But the unsigned transform
is nonzero modulo three on some nonzero quotient difference
and then all its sixteen lifts. For example take a character
trivial on P and nontrivial on Q: its sum on F is 4+0−1=3,
which vanishes, so instead take a character nontrivial on
both P and Q, whose sum is 0+0−1=−1. Its sixteen lifts
require sixteen distinct E-pairs. Thirteen cannot suffice.

The small shape census and integer capacities replay with
`python3 rank-eight-d168-two-plane-replay.py`. The nine-point
join is the exact previously published integer replay, not a
new machine-checked Lean proof.
