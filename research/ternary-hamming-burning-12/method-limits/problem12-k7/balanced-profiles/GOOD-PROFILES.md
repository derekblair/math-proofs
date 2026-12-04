# More than 1.44 million normalized prefixes pass Tokushige's k=7 band test

This is a computer-assisted result for a subclass of initial triples, with arbitrary later centers, not an unrestricted or Lean proof.

Translate the initial center to zero. Each coordinate of the next two centers is one of nine pairs \((a,b)\in\mathbb F_3^2\). Up to coordinate permutation the prefix is described by the nine nonnegative multiplicities summing to 22. There are \(\binom{30}{8}=5,852,925\) raw profiles; no quotient for further symmetries is used in the counts below.

A slice fixes the word's three counts on each pair type, using globally any permutations of that block's near-balanced counts (the counts differ by at most one). Whether a slice satisfies the first three bands depends on the assignment of its counts to the nine types. Its size and the upper bound on the later bands, by contrast, depend only on the multiset of positive block sizes. We therefore supply a single tail certificate for each accepted size partition, and verify first-three-band feasibility separately for all raw profiles with an accepted shape.

For every later center, each color count is the total Hamming match count against an appropriate shift of that center. The contingency-table shape replay computes local match distributions for all possible center histograms. Convolution gives the combined distribution. Maximize each scalar two-sided event separately in exact mode, or dominate the two one-sided tails independently by blockwise stochastic envelopes in envelope mode. The sum of all bad sets from positions 4 to 14 is at most three times the sum of the scalar bounds and is strictly below the slice's mass. Positions at least 15 are vacuous.

The shape checker verifies 281 partitions (241 exact and 40 envelope). The separate profile checker rebuilds each admissible slice search by direct base-three enumeration of all phase choices for blocks with sizes not divisible by three. The C++ direct enumeration found a feasible assignment for every profile with a certified shape: 1,442,655. The remaining 4,410,270 profiles are not decided by this certificate. The count is of normalized ordered center-pair profiles, not further symmetry orbits.

Run the Node program verify-balanced-shapes.js on GOOD-BALANCED-SHAPES.tsv. Compile verify-profile-feasibility.cpp with C++20, then run in this directory. The checkers do not require the generator. The proof complements the affine-prefix result in the parent directory; results may overlap, and the counts should not be added.
