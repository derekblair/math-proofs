# Rank-eight half-distance 170 is impossible

This closes the final half-distance-170 branch in both rank-eight
quadratic types for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
By the earlier [flip-shape screen](RANK-EIGHT-D170-FLIP-SHAPES.md)
and [subsequent eliminations](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md),
the remaining F is an eight-point affine circuit of rank six, with
a 17-point ternary spectrum. The earlier arguments give d≤170,
so both rank-eight profiles now require d≤168 by evenness.
Neither complete rank-eight profile is closed; no Lean claim.

Translate the eight-point circuit into its linear direction space
V, which has dimension six. For an arbitrary spatial pairing direction
c outside V, choose a linear complement of c containing V. The projection
on this complement preserves all affine dependencies and dimensions
of F. In the notation of the [integer half-row argument](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md),
on each frequency side the integer transform A of the centered half-row
and its correction R satisfy
```
2A - 3R = sigma b,     b in {12,-4,-20,-36}.
```
The two spatial correction words with transform R/2 partition
F. Indeed F is in the zero truth half and at each f in F their
two coefficients are (epsilon(f)−h(f+c))/2 and
(epsilon(f)+h(f+c))/2. Exactly one is nonzero, and equals
epsilon(f). Write k≤4 for the number of terms in the smaller
correction and 8−k for the other.

## The small correction side contains at least ten spectral points

The smaller correction has affine support of dimension at most
three, so the rank argument in the flat-flip report gives full
affine rank seven on this **frequency** side. It has at least
eight ternary spectral points.

If it has eight, the signed affine-basis normal form gives
A=27 on an affine basis of eight positions after normalization,
up to a character sign. There the equation requires
|R/2| in {3,7} since |R/2|≤4: in normalized positive-peak
coordinates, 54−6(R/2) must have magnitude 4,12,20 or 36.
Of at most four signed spikes only a bank of three can attain
one of those odd levels, and its magnitude-three positions
lie in a proper affine flat (the three signed characters
must agree). They cannot contain a basis.

If it has nine, the fully spanning normalized spectrum is
0, seven basis vectors, and an extra point of Hamming
weight 2 through 7 with either sign. Each integer transform
has peak at least 36 by direct exact replay. But the correction
with k≤4 terms gives |A|≤18+3k≤30. Thus the short correction
side has at least ten spectral points, and the other at most seven.

## Two terms on the small correction side are impossible

The side with at most seven spectral points has a proper affine
hull, so A vanishes at least somewhere and indeed at every
point outside that hull. At every zero of A the displayed
identity forces |R/2|=2 or 6, because b is divisible by three.
The correction size 8−k is therefore even. If k=4 then both
corrections have at most four terms, hence both sides span
affine dimension seven, giving at least eight points in
the side just shown to have at most seven. Thus k=0 or 2.

If k=2, the larger correction uses six points from the affine
circuit. Those are affinely independent. The XOR of the six
points is nonzero, since an even subset of an affine basis
cannot sum to zero. Its signed transform R/2 has magnitude
2 or 6 exactly where the number of negative terms is even:
the sum of six signs is 6−2j. The parity is a nonconstant
affine function of the frequency, given by the XOR just
identified. Therefore precisely 64 frequencies can have
A=0. The small spectral hull has dimension at least six,
and consequently dimension exactly six and size exactly
seven, an affine basis of its hull. After normalization this
is the full seven-point basis spectrum in six variables.
Its centered inverse has an integer Walsh peak of magnitude
27 (direct replay below). In the 7-dimensional side the
inverse replicates up to sign along one coordinate, doubling
the peak to 54. This exceeds the bound |A|≤18+3·6=36
from the six-term correction. Thus k=2 is impossible.

## Zero terms on every outside cut contradict the full integer cap

The arbitrary direction c outside V must therefore have k=0.
One correction is identically zero, so there is a common sign
eta(c) with h(f+c)=eta(c) epsilon(f) for every f in F.
For any f_1,f_2 in F and y outside V set c=y+f_1. This gives
```
h(y) h(y+f_1+f_2) = epsilon(f_1) epsilon(f_2).
```
Pick six independent such differences spanning V. The six
identities show that on each of the three exterior cosets
of V, h is a signed character of V, and the character is
the same on all three cosets. Fix that inner character.
The four full 8-dimensional Walsh coefficients above it are
the four-point Hadamard transform of the four signed partial
sums on the V-cosets. Three sums have magnitude 64. Parseval
on the four-point quotient makes the largest full magnitude
at least sqrt(3)·64. The integer equation for h globally gives
|Hh|≤36+3w=60, a contradiction. This closes the circuit case.

Run `python3 rank-eight-d170-circuit-replay.py` for the signed-basis
integer max and peak checks. The rest is written linear algebra,
not a Lean verification or a resolution of the original
open problem.
