# Tokushige length 29: the all-light architecture is impossible

Scope: the all-light pair-margin architecture only, with exact finite replay. This does not exclude arbitrary length 29 or improve the full cutoff of 85. It is not a Lean proof.

In the pinned zero-row-sum gauge at length 29, an all-light instance has difference histogram (9,10,10) in the order 0,1,2 for every pair of rows. Append a virtual column of zero labels. Each pair histogram is now (10,10,10). We do not assume the augmented profile is block-free and never use a witness involving the virtual column.

Choose two rows A,B and normalize A columnwise to zero. The two unchanged buckets B−A=1,2 each contain exactly ten real positions. In either one B is redundant for neutral-block irreducibility, so its four-row projection lies in the existing exact 42,382-profile length-10 atlas. By globally translating C,D,E, put the B−A=1 projection in atlas normal form. This operation keeps the augmented pair histograms flat, and does not move the virtual column out of the B−A=0 bucket. The B−A=2 projection is an atlas profile with one of 27 independent relative translations.

For any C,D,E row let h_t be its histogram in bucket t of the augmented profile. Flat differences to A and B give the shift identity proved in the [length-30 packet](../tokushige-length30-flat-cutoff85/PROOF.md), in particular h_2(v)=h_1(v+1). Translate all of C,D,E by +1 in the B−A=2 bucket for lookup only; then the two histogram triples agree exactly, and pair differences between C,D,E are not changed. Also, for each mutual difference of C,D,E, the two unchanged buckets together contain at most ten of each residue, because the virtual-augmented full profile is flat. This necessary test does not require any knowledge of the other nine real positions, the labels on the virtual column after normalizing, or any choice of its eventual neutral mark.

## Exhaustive pair check

Index all the translated size-ten records by their three anchor histograms and then their three mutual differences. Join each of 42,382 canonical first records to all second records with the same lookup anchor histograms, keeping exactly those whose combined mutual-difference counts are at most 10. At the grouped signature level there are 4,464,373 tests and 3,016,343 admissible pairs; expanding profile multiplicities yields **4,609,986** record pairs. Records are not necessarily distinct symmetry orbits.

The C++ terminal reconstructs the two real buckets, reversing the lookup translation. It independently checks that all ten pair-margin partial counts are at most ten. It searches for a neutral triple or a pair of disjoint base-rainbow triples with opposing centered hue histograms, as in the length-30 proof. Every returned witness is checked literally, including distinct positions and all five hue distributions. All 4,609,986 pairs contain a neutral six, entirely in the twenty real positions. There are no unresolved pairs, no cap, and no use of the virtual column or the length-nine bucket.

To replay, supply the frozen length-10 atlas JSON from the earlier [classifier](../tokushige-six-91-cutoff/PROOF.md), also reproducible by the classifier in the adjacent length-30 packet. Use Node and a C++20 compiler: `sh ALL-L-replay.sh /absolute/path/to/profiles10.json`.
