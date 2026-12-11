# Fourteen flips at distance 162: nonzero-XOR eight-site sides excluded

In the fourteen-flip case of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
this excludes eight-site sides with nonzero correction XOR.
The rank-six zero-XOR cases carrying 10 or 12 corrections
and the seven-site sides are not excluded here. The checks
are exact but not Lean-verified.

By the previous short-side and
[all-correction exclusions](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-ALL-CORRECTIONS.md),
only correction counts k=10 and 12 need be tested. With
nonzero XOR, the spectral hull is the occupied six-dimensional
half. Normalize its basis signs to positive. The scalar parity
and magnitude palette leave five extra-point types, all with
positive sign, with Hamming weights 2,3,4,5,6 and centered
weights 82,82,94,94,58, respectively.

As in the
[flipped-side check](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-FLIPPED-EXCLUSION.md),
for total paired count p the opposite size-15 row must
have count k'=14−p−k and weight 142−3p−w. The previous
size-15 low-count replays exclude:

* k=10, w=58, p=4, corresponding to (k',w')=(0,72).
* k=10, w=82 or 94, all p≥2.
* k=12, w=82 or 94, all p. In particular k=12, w=82,
  p=0 targets (2,60), which has no pins even with the
  relaxed allowance for paired positions.

In every remaining case enumerate projected signed counts
and then signed lifts, normalizing by an affine shear so
one lift is zero at each retained projected basis location.
The Walsh palette fixes the correction parity differently on
and off the occupied half, and uniquely specifies the phase
when its magnitude is accepted. Enforce rank six and the
necessary centered sign pins.

For w=58, all relevant small occupied pair counts give
zero projected rows (k=10: 0–3; k=12: 0–2). For w=94,
k=10, both j=0 and j=1 occupied-pair searches give zero
projected rows for both extra-point types. For w=82,
k=10, the two j=0 searches have 254,460 and 256,356
rank-six scalar phases and zero pin passes. Each j=1
search has 3,456 pin passes, but j=1 forces p=1, so the
only collapsed pair is already occupied on the small
side. The opposite therefore has k'=3, w'=57 and **zero
occupied pairs**. This is precisely the earlier
[unpaired size-15 replay](RANK-EIGHT-D162-FOURTEEN-FLIP-FULL-S8-EXCLUSION.md):
207 scalar-prefilter rows, 1,656 rank-six corrections,
and zero pins. This excludes the last two types.

```sh
c++ -O3 -std=c++20 rank-eight-d162-w14-r6-nonzero-xor-projected.cpp -o /tmp/s8-nonzero
python3 rank-eight-d162-w14-r6-nonzero-xor-forms.py | while read -r row; do /tmp/s8-nonzero $row || exit; done
```
