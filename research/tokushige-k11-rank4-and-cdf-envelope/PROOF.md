# Rank-4 plus grouped one-dimensional suffix certificate

This alternate tail certificate is for the nine final grid-phase profiles
in the computer-assisted proof of Tokushige's Problem 12 at dimension 34.
It replaces the eighteen full two-dimensional later-rank calculations
by small one-hue CDF comparisons. It does not claim a proof of the entire
dimension-34 result in Lean.

## Dominating finite laws

A law is a finite nonnegative integer mass vector, read as a weighted bag
of score outcomes. For equal total mass, if A's cumulative mass below or
at every cutoff is at least B's, then A is stochastically at most B. Indeed,
expand both bags into sorted lists of equal length. At every index the
entry in A is at most the entry in B, since B cannot have more entries
through a smaller cutoff. Index the three independent row bags separately
by their three index ranges. Applying this comparison coordinatewise
compares their sums under the product pairing, and hence bounds their
upper or lower tails as appropriate. The generic nondecreasing-test and
convolution statements have a separate Lean 4.34.1 kernel check in
`WeightedNatLaw.lean` (only standard axioms).

Fix one hue. Its count distribution is the one-dimensional projection of
a supplied row law. The same bank suffices for each hue: changing the
target hue is exactly a uniform change of the center colors. For each of
the two row sizes, partition the distinct projected laws into 17 groups.
Within a group, use the pointwise minimum and maximum of the CDFs to
form new artificial laws (successive differences of the CDFs). They have
the same mass as the actual row laws and dominate them from both sides.

For a fixed center, a given hue belongs to one group in each row. Use
the convolution of the three group's upper laws for the upper tail and
of its lower laws for the lower tail. Add the two tails *before*
maximizing over group triples. This preserves the requirement that the
upper and lower tail refer to the same center's group triple. Multiply
the resulting bound by three for a union bound over hues. For rank r
the allowed hue range is [12-r,11+r]; below-zero cuts are empty.

## Exact counts and replay scope

There are 122 ordinary and 129 exceptional distinct one-hue laws. The
grouping algorithm greedily merges the groups with the smallest
increase in CDF span compared to the larger of the two current spans;
ties use creation indices. Only the resulting cover and dominance
relations matter to validity. The replay checks the partition and all
pointwise comparisons, not an optimality claim for the clustering.

There are 2,601 group triples after symmetry between the two ordinary
rows. Using the rigorous existing rank-4 bound 20,465,273,736, the sum of
all bounds is 46,237,787,550, strictly below the phase-pool mass
46,438,023,168 by 200,235,618. This calculation is an alternate exact
suffix proof with only rank 4 needing a two-dimensional bound.

`bash REPLAY.sh` regenerates the supplied bank from the existing C++
bank enumeration, reruns the exact integer computation, and verifies
both the reported bounds and the explicit hull/assignment packet.
`cat WeightedNatLaw.lean WeightedInterval.lean | lean --stdin` independently checks the reusable
order lemmas. Group assignment, numeric envelope maxima, real bank
generation, and the earlier atlas are not certified by the Lean file.

## Lean replay of rank 4 for the supplied banks

The file `Rank4Full.lean` contains the previously verified exceptional
stage and the two ordinary stages. Its endpoint is
`Tokushige34.Ordinary4.rank4_full_supplied_banks`. Lean 4.34.1 accepted
the exact file in 105.51 seconds with 1,953,908 KiB peak RSS, a single
worker and 3 GB memory cap. The stated result equates the adaptive
envelope to 20,465,273,736; it does not identify that number as an
attained maximum over fixed centers. It uses only the standard axioms
`propext` and `Quot.sound`, no `sorry`, no native decision. The claim
is over the explicitly supplied banks, not a kernel certificate of
bank generation.

The appended interval module was checked in Lean 4.34.1 together
with the order module. It proves the two-sided three-row bound and
the weighted three-hue union bound without assuming independence
between hues. The fixed hull data and numeric maxima still use
the separate integer replay above.
