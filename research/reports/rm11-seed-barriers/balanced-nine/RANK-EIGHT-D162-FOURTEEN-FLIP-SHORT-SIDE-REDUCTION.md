# Fourteen flips at distance 162: rank-five short sides excluded

This is a reduction for
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
not a proof of nonexistence. It concerns fourteen flips at
half-distance 162 in the two remaining rank-eight profiles.
The calculations use exact integers, not Lean.

For a side of size at most seven, the
[short-side table](RANK-EIGHT-D162-SIXTEEN-FLIPS-EXCLUDED.md)
applies unchanged. The rank-five, six-site, k=12 branch is
already impossible with at most three occupied paired sites;
here at most two can be occupied. The new checks below
exclude all flipped rank-five branches at k=14. It follows
that a side of size at most seven must be the rank-six
nonzero-XOR seven-site basis, of centered spatial weight
86, with k=12 or 14. The deficient eight-site possibilities
are not settled.

## Seven-site flipped phase

Normalize to a positive affine basis with one signed extra
point. Among the surviving rank-five shapes, the six
weight-68 rows and twenty weight-92 rows have respectively
a unique normalized peak B=13 or B=15. The signed palette
with the flipped phase forces all fourteen terms positive
at the peak, and at least ten negative terms at each of
six low positions. Every allowed correction switches
at most four times across these six comparisons with the
peak. Thus the required 60 negative incidences exceed
the available 56. There are no paired sites at k=14.

## Six-site flipped phase

Normalize the six signs to positive on an affine basis
of a five-dimensional spectral hull. The spatial row a
is a lift of its five-dimensional quotient row and has
weight 84. All fourteen corrections are unpaired and each
has its forced nonzero inverse sign. For frequencies in
the hull the correction transform only depends on the
multiplicities in the five-dimensional spatial quotient.
An exact cut search finds 7,965 projected multiplicity
rows after 7,144,101 nodes.

For a fixed projected row, consider its nonempty projected
locations in the order used by the search, greedily
retaining an affine basis. One lift at each basis location
can be chosen arbitrarily from that location's subset.
An affine map from the quotient to the two lift coordinates
can translate each chosen lift to zero independently.
The spatial shear preserves a and the nonempty lifted
multiplicities, and induces a Walsh relabeling and sign
change, preserving the phase, inverse pin and correlation
conditions. Thus it suffices to keep subsets that contain
the zero lift at the retained basis locations.

The lift search tests the pointwise flipped-phase palette
at all 128 frequencies, followed by the necessary rank-six
condition and the inverse sign pins. It visits
120,957,931 lift nodes; 6,571,719 scalar rows remain,
5,322,411 give rank six and 17,280 pass the sign pins.
None passes the opposite correlation bound. Indeed the
opposite side has no corrections, 17 spectral sites and
spatial weight 58, hence requires correlation 22 by the
[paired Walsh identity](RANK-EIGHT-D164-NINE-FLIP-SIZE-EIGHT-EXCLUSION.md).
At each pinned row the computational upper bound counts
opposite Walsh-support locations where a is zero, and
subtracts the number of pinned correction sites there.
Other locations do not supply a positive contribution.

## Six corrections at a deficient eight-site side

The earlier
[deficient size-eight analysis](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md)
covered six corrections but tested at most five occupied
paired slots in the affine-phase join. Allowing six yields
the same 216 scalar affine-phase joins, with zero
matching the inverse signs. This fills the one extra
local pairing possibility left by the fourteen-flip count.

```sh
python3 rank-eight-d162-w14-seven-site-peaks.py
c++ -std=c++20 -O3 rank-eight-d162-w14-six-site-shear.cpp -o /tmp/w14-six-shear
/tmp/w14-six-shear
c++ -std=c++20 -O3 rank-eight-d162-w14-six-all-paired.cpp -o /tmp/w14-six-paired
/tmp/w14-six-paired 6
```
