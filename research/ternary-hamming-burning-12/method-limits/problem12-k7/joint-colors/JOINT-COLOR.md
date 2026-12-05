# Joint color counting closes 4,921,767 raw k=7 prefixes

This is a computer-assisted scope theorem for Tokushige's stronger simultaneous-band problem at k=7 (dimension 22), not a full answer. It extends the 281 balanced size partitions from the preceding certificate by 270 disjoint partitions. For all 551 accepted size partitions, the supplied checker verifies that every matching nine-type ordered prefix has a product slice that satisfies the first three bands and admits a word satisfying every later band for arbitrary later centers.

For a balanced product slice, the block histogram has two equal entries, so all its allowed orderings are global cyclic shifts within that block. Shifting both the tested words and a later center in the block by the same amount preserves their difference counts. Thus the exact bank of block distributions depends only on the block size, not the phase choice used to meet the first three bands.

For each block and each possible later-center histogram, sum over 3-by-3 contingency tables. Each term counts tested words with fixed histogram against a fixed center. Keep the counts of differences 0 and 1 jointly (the third follows from the block size). Multiply these bivariate polynomials across independent blocks. For each later band, count the coefficient once exactly when any of the three color counts lies outside the band, then maximize this count across all possible center-histogram tuples. Grouping identical block sizes and identical local polynomials only removes repeated products. The sum of the maxima at positions 4 through 14 is strictly less than the slice mass for every accepted new shape.

The independent code transposes the local counting problem, fixes the tested word, varies the center, and converts by double counting. It verified all 270 new exact joint bounds, independently of the generator. In the matched bad event, two high colors are impossible and two low colors imply a high color. TernaryBandDisjoint.lean formalizes this disjoint-event identity, but not the numerical profile census or the conditional completeness theorem.

The independent phase checker verifies 4,921,767 of 5,852,925 raw profiles (84.09%). It leaves 931,158 profiles outside this certificate. Counts are before further symmetry quotient; the affine-prefix result can overlap these counts. No priority claim.

## Replay

Compile verify-joint.cpp and verify-joint-profiles.cpp with a C++20 compiler and optimization enabled. Run the former in this directory to reproduce all 270 joint rows, or run six shards by passing a shard index 0 through 5 and the number 6. Run the latter with no arguments to reproduce the normalized prefix census. The one-color balanced rows included in the combined input have a separate proof and verifier in the sibling balanced-profiles directory. The prefix checker verifies first-three-band feasibility, not those previously proved capacity values.
