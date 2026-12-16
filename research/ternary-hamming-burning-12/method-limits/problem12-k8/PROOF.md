# Tokushige's stronger Problem 12 at k=8: an exact computational proof

For every ordered list of 25 centers in the ternary Hamming graph of dimension 25, there is a word w such that for every position i, all three symbol counts of w minus the i-th center modulo three lie in [9−i, 8+i]. This proves the k=8 case of [Tokushige's simultaneous condition](https://arxiv.org/abs/2406.19945), section 3.2. It is stronger than determining the ordinary burning number in dimension 25. The full result is exact and computer-assisted, not a Lean proof or a solution for arbitrary k. No priority claim is made. See also the [distinct k=6 proof](https://hexagonmath.org/2611.01429v1) and the k=7 certificate in this PR.

## Proof reduction

Translate the first center to zero. The differences of the second and third centers then give nine coordinate types; the ordered type sizes sum to 25. Coordinate permutations eliminate all other data in the first three centers. There are 13,884,156 raw profiles.

Our witness set is a Cartesian product across chosen blocks, each block consisting of words with one fixed balanced ternary histogram. The phase of that histogram can be chosen separately in each block without changing its mass or its exact later-band capacities: cyclically shift both the tested words and a later center within that block. The bank of attainable joint difference-count distributions models arbitrary later centers, not merely centers constant on the first-three coordinate types.

For each block size and each possible histogram of a later center, count the joint distribution of two difference-symbol counts by 3-by-3 contingency tables; the third count is determined. Convolve over blocks. At a later position i with 4≤i≤16, sum the mass outside the joint band and maximize separately over all center-histogram choices. Positions at least 17 are vacuous. The verifier transposes the contingency count and corrects by double counting, independently of the search. It confirms strict total tail-budget slack for all 917 supplied size partitions.

## Complete early-band census

For 11,114,190 raw profiles, each type can be its own block; direct balanced-phase enumeration verifies that every such profile admits a slice satisfying the first three bands. The remaining 2,769,966 profiles comprise 154,190 canonical cases under the 18 independent center shifts and common sign maps. The verifier checks every certificate's block partition, balanced phases, and earliest-band extrema by literal arrangements on every mixed block.

All but one canonical case use blocks that are unions of whole types. The last case has profile (2,2,2,2,2,2,4,4,5). Using types numbered 0 through 8, move one coordinate of type 0 into the type-1 block and one coordinate of type 6 into the type-2 block. Keep all other coordinates in their own type block. The resulting block sizes are (1,3,3,2,2,2,3,4,5), with phases (0,0,0,0,2,1,0,2,0), where phase j puts the extra counts at j and then j+1 modulo three. The total mass of this Cartesian set is 622,080 and the exact maximum-sum tail budget is 614,681. Its earliest-band componentwise minima are (9,8,8; 8,7,7; 6,7,6) and maxima are (9,8,8; 10,9,9; 10,11,10). All satisfy the permitted early intervals. The independent split-block verifier checks the supplied multiplicities, including the redistribution, directly.

For every normalized profile, all words of its certified set satisfy the first three bands, and the total number of words in the set excluded by the later bands is strictly below its mass. Consequently at least one word satisfies all 25 constraints.

## Replay

Run REPLAY25.sh with a C++20 compiler, gzip, and sha256sum. It checks exact shape capacities in six disjoint shards, early-band feasibility in ordinary profiles, and all remaining profile certificates. No search code is needed. The proof relies on the arithmetic and complete certificate replay, not the timing or termination of the search. The numerical census is not yet formalized in Lean.
