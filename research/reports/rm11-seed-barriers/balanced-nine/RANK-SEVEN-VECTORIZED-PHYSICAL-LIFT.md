# Vectorized exact physical lift

The exact rank-seven search checks the 128-point physical support
for each compatible four-channel signing. This implementation
keeps two one-hot ternary bit planes while inverting all 32
quotient fibres together. It interleaves the four occupancy masks
into two machine words and uses precomputed character masks to
evaluate the same Walsh inequalities, with the tightest caps first.

[Lean](RankSevenInverseVector.lean) certifies the one-hot update
and the local H4 cardinality formula for all trits, using the
kernel's decision procedure. The [C++ differential test](rank7-vector-physical-test.cpp) compares the actual vector inverse
with an independent scalar inverse on all 81 local trit inputs
and 50,000 seeded masks, including the interleaving and exact
cardinality formula. [Recorded comparisons](rank7-vector-differential.log) also agree end to end on six
existing search scopes, including 1,180,320 projected phase
matches in row 19, q=18, index 87.

Build with a C++20 compiler. To reproduce the inverse comparison,
compile and run `rank7-vector-physical-test.cpp` from this directory.
To replay a case, compile `rank7-generic-projection-vector-lift.cpp`
and pass the existing configuration and numeric profile. The Lean
file and scalar differential validate specific components; they do
not certify the entire C++ enumerator. This is a faster
implementation of a search step, not a new asymptotic claim or
a new orbit exclusion.
