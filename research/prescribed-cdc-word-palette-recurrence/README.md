# Kernel proof of the 16-bit palette-table recurrence

This folder supplies the part of optimized relative flux relabelling that is independent of the graph and of the 120 particular label permutations. Given any one-hot destination map on 16 positions, the reference image of a 16-bit word collects the destinations of its set bits. Duplicates are handled by OR; the destination map need not be injective.

Ordinary Lean proves that n AND (n-1) deletes exactly the least set bit of a positive n, that its distance from n is the corresponding power of two, and that the log2 index stays in range for words. It then verifies the monotone-array recurrence over every prefix, together with high and low byte arrays that always agree with the reference image. Rejoining the two bytes gives the original unsigned word exactly.

This is a standalone typed recurrence and bit/byte proof. It is not yet an identity between the shipped table maker and this fold, a proof of complete relative flux movement, an arbitrary-tree dictionary theorem, or a solution of the six-mark conjecture. No native_decide or compiler axiom is used.
