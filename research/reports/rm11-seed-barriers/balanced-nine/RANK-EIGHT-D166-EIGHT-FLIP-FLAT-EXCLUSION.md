# The affine three-flat of eight flips is impossible at d=166

This excludes one eight-flip shape at half-distance 166 in both
remaining rank-eight profiles of the
[balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4).
It also excludes full-rank eight-point spectral sides whenever
all correction sites are unpaired and there are at most eight
of them, without assuming that they are in an affine three-flat.
These are written arguments with exact replay, not Lean proofs.

## Eight flips forming a flat

As in the [six-flip case](RANK-EIGHT-D166-SIX-FLIP-LOW-RANK-EXCLUSIONS.md),
the half-row equation is 2A−6T=σb for b in {12,−4,−20,−36}.
If the flip set is an affine three-flat, any projection places
both correction sets in affine dimension at most three. The
half-row rank lemma makes both sides full rank seven. An
internal pairing direction collapses the flat to four points,
so each correction uses at most four. This excludes size
nine by the peak cap. An eight-point affine basis has A=27
on a frequency affine basis; with up to four corrections
this requires T=3 at all eight frequencies, impossible for
three distinct correction characters.

For every transverse direction all corrections are unpaired
and drawn from a projected affine three-flat. Their signs
equal the actual centered spatial row. The size-eight
peak permits T=3 or 7 and hence an odd count, with counts
one, three and five already impossible by the affine
peak/disjoint-coordinate lemma. For size nine the peak cap
requires at least six correction sites. The finite replay
enumerates the 188,976 affine three-flats in seven dimensions,
a signed affine basis and (for size nine) each additional
point modulo coordinate permutations, and each nonzero
eligible correction subset. The XOR filter is the Walsh
mod-four invariant. In both cases no selection satisfies
even the first eight magnitude checks, ordered by decreasing
absolute A. There were 560 and 57,186 candidates after XOR.

Both spectral sides therefore have at least ten points
in every direction. For the 23 distinct spectral points
the imbalance has absolute value at most 3 at each nonzero
direction. Binary Parseval requires its sum of squares over
nonzero directions to be 256·23−23²=5359, exceeding 255·9.
This closes the affine-flat shape.

## General unpaired size-eight exclusion

For a normalized eight-point side the Walsh peak is A=27
at y*=127 and its seven one-bit neighbors. After excluding
three and five terms as above, seven unpaired terms must
give T=3 or 7 at all eight peaks. Thus there are either
zero or two negative terms at y* and at each neighbor.
An unpaired term that is positive at y* has a spatial
position of weight 2 or 3; a negative term has weight
0, 5 or 6 (compute the centered residue of 8−2j times
the sign (−1)^j).

If there are no negatives at y*, every coordinate touches
zero or two positive positions. If there are two negatives
and a coordinate touches m of them and n of the positive
positions, then n=m or n=m−2. In the second case the
five positive terms have at least ten coordinate incidences,
so the two negative positions have at least ten incidences
in total and neither can have weight zero.

The replay enumerates the two cases with these exact
coordinate constraints. After checking the XOR invariant
and the pointwise magnitude equation, 35,280 candidates
remain; 25,200 yield an actual quadratic sign σ of polar
rank six. For each, the Walsh transform W of σ is supported
on a hyperplane and takes nonzero values ±16. Extending the
restriction of σ from its seven-dimensional frequency
slice to a quadratic in eight dimensions means choosing
an affine sign (character l and constant z) on the other
slice. Such an extension is bent exactly when l shifts
the support hyperplane to its complement. At each
unpaired correction point x, the bent-dual sign at its
actual lift must be a(x). Explicitly, the replay allows
W(x)+zW(x+l)=16a(x) or W(x)−zW(x+l)=16a(x) independently
at each point. This relaxes constraints on actual lift
choices, including when they are not in one spatial slice.
No extension matches all seven correction signs even in
this relaxation.

Both replays require only standard C++20:
```sh
c++ -std=c++20 -O3 rank-eight-d166-eight-flat-join.cpp -o /tmp/eight-flat
/tmp/eight-flat
c++ -std=c++20 -O3 rank-eight-d166-eight-side-seven-unpaired.cpp -o /tmp/eight-unpaired
/tmp/eight-unpaired
```
