# Exact certificate for the last one-flip rank-four case

This rules out the profile (t,m,w)=(2,16,1) at distance 146 in the
anisotropic rank-four residue of Lou–Xu–Wang Open Problem 1. It uses an
exact finite replay, not a Lean verification. The other surviving
rank-four profile (t,m,w)=(0,20,0) is not covered by this argument.

The [constant-parity result](RANK-FOUR-ONE-FLIP-ODD-EXCLUSION.md)
makes every spatial row even. The
[Pfaffian parity argument](RANK-FOUR-DISTANCE146-PFAFFIAN-PARITY.md)
gives at least eight common defect-free directions among the ten
sectors of normalized V mean -2. In each of these eight sectors the
frequency values are eight -14 and eight +10, so the energy of its
16-point inverse is 148. Its distinguished entry has squared
magnitude four. Every other entry is even and divisible by three:
the spectrum is constant modulo three, whose inverse at each
nonzero position vanishes modulo three. Hence the other entries
take magnitudes 0, 6 or 12, and contribute exactly four energy
units in that sector in units of 36.

For U use the [even active counts](RANK-FOUR-DISTANCE146-EVEN-COUNTS.md)
and the same Pfaffian argument: a singular sector has a multiple
of four zeros. Thus the possibilities are 0, 4, 8 or 12 (the total
is at most 12 because the all-flat active case was excluded
[earlier](RANK-FOUR-REMAINING-PARITY.md)). The distinguished
half-sum row is empty. Enumerate the normalized nonflat active
count patterns under the 120 quadratic isometries, then the
possible individual magnitude multisets and singular zero counts.
These give each candidate summed vector of squared U projections,
support 110, count 15, and the required exceptional magnitudes.

For every fixed U count pattern, the stabilizer acts on
the possible common eight-sets of V directions. The verifier
generates the mean -2 set for each possible flipped position and
enumerates all 720 distinct eight-sets, then takes orbit
representatives for each stabilizer. The local row bank is
generated without a solver: enumerate all ternary U spectra
supported on the six singular and exceptional active directions,
invert exactly modulo three, and keep each even U support and
its integer projections. On its complement, enumerate all V
sign choices up to global sign. For each common eight-set,
discard local rows where one required V magnitude is not
0, 6 or 12; record the remaining V energies on each of the
eight directions, keeping their joint compatibility.

One of 2,057 integer separators for each representative pair of U
count pattern and V eight-set is nonnegative on every
retained local row, but negative on **every** required
conserved total of that pair. The same separator certifies
all choices of U zero counts and allowed projection
multisets within each representative pair. Rows exceeding
every candidate total in a nonnegative coordinate can be
discarded before checking the separator. This rules out all 63,873 conserved totals. All dot products
are checked with exact integers.

Replay with Python 3, NumPy, and a C++20 compiler:
`python3 rank-four-one-flip-even-exclusion.py`. The checker
regenerates the bank in a temporary directory; it consumes
no cached numerical output and uses no optimizer.
