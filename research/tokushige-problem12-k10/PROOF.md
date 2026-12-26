# Tokushige's Problem 12 at k=10: exact computer-assisted proof

In the ternary Hamming graph of dimension 31, for every ordered list of 31 centers there is a word whose three difference-symbol counts against center i all lie in [11−i, 10+i]. This is the k=10 case of [Tokushige's simultaneous-band problem](https://arxiv.org/abs/2406.19945), section 3.2. It does not settle arbitrary k and is not fully formalized in Lean.

## Proof

Translate the first center to zero. Coordinate permutations reduce the first three centers to the nine sizes of the ordered symbol-pair classes of the second and third centers. There are exactly 61,523,748 raw profiles.

Choose a Cartesian set of words by partitioning coordinates into blocks and prescribing a balanced color histogram on each block. Phases of a balanced histogram are cyclic shifts. Shifting a test word and an arbitrary later center together in a block leaves their differences unchanged. Thus the multiset of block sizes controls the mass of the Cartesian set and its exact attainable joint later-color distributions, independently of the phases that satisfy the first three bands.

For each block and each center-color histogram, contingency tables give the exact distribution of two difference-symbol counts; the third follows from the block size. Convolve across blocks, and for each position from 4 through 20 separately maximize the exact bad mass over all later-center histograms. No position from 21 onward imposes a constraint. The supplied verified table covers 2,184 size partitions whose sum of later bad masses is strictly below their Cartesian mass. The verifier uses transposed local counts, not the generator's direction of counting. Failed, timed or absent partitions are not used in the proof.

Forty-one million five hundred seventy-three thousand eight hundred sixty-two raw profiles can keep every occupied type as its own block. The ordinary checker confirms feasible balanced phases for the first three bands in every such profile. The other 19,949,886 raw profiles reduce to 1,109,166 canonical profiles under the 18 transformations consisting of independent constant shifts of the second and third centers and a common sign. The main certificate gives explicit balanced phases and whole-type block groups for 1,108,776 of them. The separate certificate for the last 390 gives exact type multiplicities within every block and permits splitting a type. In either format, each coordinate is used once. All mixed-block extrema are checked by enumerating literal arrangements. Their grouped minima and maxima lie within the three early bands, so the whole Cartesian set meets the early requirements.

Every normalized profile is therefore certified, and the combined bad-mass bound leaves at least one word in the Cartesian set satisfying every later band. This proves the finite case.

## Verification and literature

Run REPLAY31.sh with a C++20 compiler, xz, and sha256sum. It checks the two-dimensional capacity table, ordinary phase feasibility, and the complete residual certificate; search code is not needed. No case with a timeout is accepted as a witness. The proofs of the first-three-band reduction and some convolution identities are available in Lean in related [PR #296](https://github.com/derekblair/math-proofs/pull/296); this whole numerical case is not a Lean theorem.

The [k=6 study](https://hexagonmath.org/2611.01429v1) treats the same stronger simultaneous property, not merely the ordinary burning number. See [PR #296](https://github.com/derekblair/math-proofs/pull/296) for independently replayed k=7,8,9 finite cases and the scope of the earlier proofs. No priority claim is made.
