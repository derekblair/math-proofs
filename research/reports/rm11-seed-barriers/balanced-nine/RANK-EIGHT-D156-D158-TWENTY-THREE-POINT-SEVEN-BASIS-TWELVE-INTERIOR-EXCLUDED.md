# Twelve corrections on a seven-point basis force a transverse radical

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a seven-site, affine-rank-six short side with twelve corrections cannot have its quadratic radical inside the short frequency hull. This is local to the short side and holds at both distances. The transverse radical, where twenty local configurations are known, still needs opposite-side checks. This is exact finite replay, not Lean verification.

Use the [peak and signed moment reduction](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-TWELVE-CORRECTION-GEOMETRY.md). All twelve corrections have negative sign after moving the peak to zero, their XOR is the period vector e, and the two possible interior cases are four support-half corrections on bit-zero with XOR e, or six on bit-one with XOR zero. The normal lies in the low six-dimensional frequency hull. By permuting those six coordinates it suffices to test one normal of each Hamming weight.

## High-coordinate normalization

The short centered row repeats along the single high spatial bit. A low coset contains at most two sites, and occupying both contributes e to the XOR.

- Four support-half corrections: the four projected points have zero XOR. A repeated low point would require two doubled cosets; their XOR would be zero rather than e. Thus their projection is an affine plane. The four high bits have odd parity, and a high-bit affine shear normalizes them to one high bit.
- Six support-half corrections: three doubled cosets have XOR e and are impossible. A double and four singles give a projected affine plane of singles, with odd high-bit parity on the singles. Normalize to one high bit there; the doubled coset occupies both bits. Six distinct projected points with XOR zero form an affine circuit: a smaller even dependence would force two of the other points to agree. Evaluation of affine forms on the circuit gives exactly the even bit patterns. Normalize all high bits to zero.

Enumerate admissible low positions at weights 2 through 5 (the other weights have the wrong centered sign). Reduce these normalized charts by the exact coordinate permutations fixing the radical. This leaves 5,093 charts across the two counts and six normals.

## Paired scalar replay

All ordinary corrections are on the complementary half and have low weights 3 or 4. For fixed support-half transform U, each radical frequency pair has full transforms `U+V` and `(−1)^h(U−V)`, with phase signs differing by `(−1)^h`. The scalar palette on both entries gives a finite set of allowed counts of the selected ordinary coordinates in each character half. Enumerate the set with exact remaining-capacity bounds, then check its XOR, every scalar entry, the full phase rank, its actual Walsh-support half and the signs at the fixed support-half corrections.

The replay visits 4,221,759 subset states. It gives 171,124 scalar rows, 76,256 rank-six phases, and no compatible pins. No opposite-side enumeration or timeout is used.

Decode [the replay](w136-m23-min7-r6-k12-interior-2142.tar.gz.b64), unpack it and run `bash replay.sh`.
