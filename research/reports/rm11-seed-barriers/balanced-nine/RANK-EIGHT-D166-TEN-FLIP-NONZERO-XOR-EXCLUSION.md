# Ten flips with nonzero XOR are impossible at d=166

This excludes the nonzero-XOR part of the ten-flip branch
in both remaining rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The zero-XOR ten-flip branch remains. This is a written
proof and exact moment replay, not Lean verification.

With ten flips there are 21 distinct ternary spectral
sites of full affine rank eight. We need to exclude
smaller frequency sides of size at most seven, rather
than eight. Such a side has a proper affine spectral
hull: its affine rank is at most six. Use again
2A−6T=σb, b in {12,−4,−20,−36}, and denote by k the
number of occupied correction sites. These sites are
distinct in the seven-dimensional spatial projection,
even if some are produced by paired flips.

If k is odd then A cannot vanish anywhere since T is odd,
impossible in a proper hull. For k≤4 the low-rank
correction lemma also forbids a proper hull.

## Six and eight occupied sites cannot cause a small side

For k=6 and nonzero XOR, A can vanish only on a single
affine half (the parity of the six negative-term count
there must give |T| in {2,6}). A proper hull must then
be exactly the complementary affine six-half. The only
possible size at most seven is its seven-point affine
basis. Its centered transform has peak 27 before the
twofold lift, beyond the cap 18+3k. This argument does
not use the signs or pairing of the correction sites.
For k=6 with zero XOR, distinctness makes the points
either a six-point affine circuit of rank four or a
set of rank at most three. The low-rank lemma and the
[six-circuit phase calculation](RANK-EIGHT-D166-SIX-FLIP-CIRCUIT-EXCLUSION.md)
exclude both, without assuming the inverse correction
signs agree with the centered spatial row.

For k=8, the same parity and peak argument handles
nonzero XOR. For zero XOR the projected correction set
is of rank at most six. At ranks three and four the
[low-rank and periodic phase arguments](RANK-EIGHT-D166-EIGHT-FLIP-COMPLETE-EXCLUSION.md)
apply, and at ranks five and six the
[zero-XOR phase replay](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-CIRCUIT-EXCLUSION.md)
applies. In that replay the necessary sign W(x)/16 at a
correction site in the Walsh support is valid even if
the site is paired: both bent-dual spatial lifts then
have the same sign. Rank-six spectral hulls at this size
are again ruled out by the seven-point peak. The last
size-eight argument of that proof is not needed here.

## The remaining correction count

If k=10 then all ten original flip sites must be unpaired
and appear in the correction. If their projected XOR is
nonzero, parity again places the A-zero locations in one
affine half. A rank-six seven-point spectral basis would
give |A|≥54, exceeding even the cap 48. If the original
ten-site XOR is nonzero, it projects to zero only when
the pairing direction is that XOR. Thus at most one
nonzero direction can have a side of size seven or less.

By the binary affine weight-moment calculation, the
255 nonzero linear forms cannot all have smaller side
weights 8, 9 or 10 except possibly one with size 1 through
7. The exact replay eliminates all 268 candidates from
the second moment, using nonnegativity and divisibility
of the dual moments by 512. Hence ten flips with nonzero
XOR cannot occur.

```sh
python3 rank-eight-d166-ten-flip-code.py
```
