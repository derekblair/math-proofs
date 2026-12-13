# Tokushige's stronger Problem 12 at k=7: an exact computational proof

For every ordered list of 22 centers in the ternary Hamming graph of dimension 22, there exists a word w such that for each position i, all three symbol counts of w minus the i-th center modulo three belong to [8−i, 7+i]. This is Tokushige's simultaneous condition for k=7, not merely the previously known ordinary burning number in dimension 22. The proof is exact and computer-assisted, not fully formalized in Lean. It does not resolve arbitrary k.

See [Tokushige, section 3.2](https://arxiv.org/abs/2406.19945), the [distinct k=6 computational proof](https://hexagonmath.org/2611.01429v1), and the [color-band and burning-number dossier](https://ideosphere.ai/papers/hamming-burn). The latter records the equivalent count intervals and the ordinary n=22 result. No priority claim is made.

## Compression and Cartesian witnesses

Subtract the first center from every word and center. Each coordinate now has one of nine ordered pairs of second- and third-center symbols. Up to coordinate permutation the first three centers are classified by nine type multiplicities summing to 22. There are 5,852,925 raw profiles.

For every profile we choose a Cartesian set S of candidate words. Partition the occupied coordinate types into blocks, keeping all positions of a type together. In each block prescribe a balanced color histogram with counts differing by at most one, then allow all words with this histogram. Its possible phases, the cyclic shifts of the three counts, all give the same mass and table of later-band capacity: jointly shifting the tested letters and a later center preserves their differences.

The mass and later-band bound thus depend only on the multiset of block sizes. The two shape checkers certify 551 size partitions with later bad-set budget strictly below the mass of S. For 281, the proof bounds single-color events by exact maxima or stochastic envelopes. For the other 270, retain the full joint distribution of two difference-symbol counts, with the third fixed by block size. Contingency tables give the exact distribution for every possible later-center histogram in each block. Convolve across independent blocks and maximize separately for each band. Constraints from position 15 onward are vacuous.

## Enforcing the first three bands on every word in S

For 4,921,767 raw profiles each occupied type can be its own block. An exhaustive phase check verifies that all three early bands can hold everywhere in the Cartesian set.

For the other 931,158 raw profiles, coalesce some coordinate types and select phases for the coalesced blocks. Adding a constant independently to the second and third centers merely rotates their difference counts. Common negation of the word and both centers also permutes those counts. The 18 transformations reduce these remaining profiles to 51,914 canonical profiles. For each one, the explicit certificate lists a partition and one balanced phase per block. The independent verifier enumerates all arrangements inside every coalesced block and computes the minima and maxima of all nine early counts. The sums of those extrema lie in the three early bands. Therefore every word in the Cartesian set satisfies all three early conditions.

Since the total number of words in that set excluded by any later condition is strictly smaller than its mass, a word satisfying all 22 conditions exists for every ordered list of centers.

## Replay

Run REPLAY-FULL.sh with a C++20 compiler, Node.js, gzip and sha256sum. It verifies both shape tables, the ordinary phase census, and the complete coalesced certificate. The two compressed pieces decompress in order to one checked TSV. The verifier does not require the search code. Lean verifies a supporting disjoint-color identity; the numerical shape tables and complete prefix census are not yet formalized.
