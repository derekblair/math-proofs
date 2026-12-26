# Deviation eighteen is excluded for rank-six weight 128

After the [deviation-sixteen closure](RANK-SIX-WEIGHT128-DEVIATION16-FRONTIER.md),
this residue has deviations 18 and 20 left. At deviation
18 the low count is exactly 18: it is at least 16,
at most 18, and its sum with the deviation is divisible
by four. The total occupied weight of the other three
rows is 108 − 2w, where w counts flipped entries in
the distinguished row.

## Complete root coverage

Ranks below four are impossible because the root has
at least nine positions. The rank-four ternary support
census allows eight, six or two flips. The real cap
leaves two orbits of support 16 at eight flips and
five orbits of support 12 at six flips, and no roots
at two flips. Exact signed four-slice joins exclude
both surviving cases.

For rank five and six use the dense split from the
deviation-sixteen proof. For an n-point unsigned root
in a cube of size M, the sum of squares at nonzero
frequencies is Mn−n². If k has the parity of n and is
the least nonnegative integer of that parity with
(M−1)k²≥Mn−n², some nonzero absolute coefficient is
at least k. Therefore a densest affine hyperplane
has at least (n+k)/2 points and spans the hyperplane.
Normalize an affine basis inside it and one point
outside. Enumerate the two ternary spectra in the
scaled-down cube and join their support masks by
the exact formula 2(|A|+|B|)−3|A∩B|. For rank five
the joined count must be at most nine, because its
64-point transform repeats the support twice.
For rank six the joined count must be at most 18.
Rank-six n≤13 is excluded by the packed root census.

### A separate exact enumeration for a smaller half of size two

The smaller half then has spectral support B an
affine hyperplane of size 16. If A omits r positions
of B and has s positions outside B, the joined
support is 16+r+2s. At cap 18, either s=0 or s=1.

If s=0, the spatial values of A come in signed
pairs along the vector normal to B. Enumerate the
occupied pairs and their signs, checking the
normalized basis signs. If s=1, the relevant sum
or difference of each spatial pair is a nonzero
character value modulo three. Therefore every pair
is occupied. The larger spatial half has at most
16 points when n≤18 and the smaller half has size
two, so this requires exactly one occupied point
per pair. Its sign follows from the character and
which member is occupied. Enumerate both choices
with the basis signs fixed. Finally recompute the
actual ternary supports, retaining those at cap.

For all other smaller-half sizes the packed
enumeration checks the exact number of overlapping
frequencies. The matching search either scans the
stored masks or enumerates all removals and
additions yielding a match, based on the smaller
candidate count. Negative memoization only reduces
repeated calculations. Each shape consolidation
comes with an actual affine map and sign character;
each real mean consolidation uses an actual
affine map. The marked Gram lift uses the literal
coefficient after a flip, not its ternary residue.

## Exact row checks

| Affine rank | Flips | Real mean orbits by ternary support |
|---:|---:|---|
|4|8|2 of 16|
|4|6|5 of 12|
|5|6|5 of 12, 21 of 18|
|5|5|11 of 16|
|5|4|10 of 14|
|5|3|23 of 18|
|5|2|1 of 10, 15 of 16|
|5|0|1 of 12, 7 of 18|
|6|4|9 of 17|
|6|3|1 of 15, 10 of 18|
|6|2|1 of 13, 12 of 16|
|6|1|3 of 17|
|6|0|6 of 18|

The unlisted cases have no real roots. In the
rank-six zero-flip case, 1,515,073 normalized signed
forms compress to 21 exact signed-shape classes
before applying the Gram lift.

For a given support size, a modified exterior
sector costs at least two surplus lows. Therefore
each row has at most floor((18−|Ω|)/2) exterior
tags. Enumerate all tags in this range, keeping
the exact literal local menus and packed ternary
slice reconstruction. No representative has a
triple with its required occupied weight and exact
low count.

Deviation 18 is therefore excluded. Only deviation
20 remains in this particular residue. This is
exact computer-assisted work, not a Lean proof or
an unrestricted solution.

Replay: `CXXFLAGS=-march=native python3 rank-six-t18-closure.py`
with Python 3 and C++20. The compiler flag is optional.
