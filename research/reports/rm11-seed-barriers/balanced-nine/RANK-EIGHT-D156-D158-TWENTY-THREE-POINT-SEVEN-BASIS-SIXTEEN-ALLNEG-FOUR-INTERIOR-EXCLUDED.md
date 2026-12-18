# Four interior support sites are impossible with sixteen negative corrections

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), take an affine-basis seven-cut with sixteen corrections aligned negatively at the short peak and with an interior phase radical. This rules out exactly four corrections on the Walsh-support half at both remaining distances. It is an exact finite replay, not Lean verification. The other interior counts and the two-positive mode remain open.

At the centered peak the scalar sign is negative. With an interior radical z, the support half given by bit h, and B corrections on it, the signed mate value is

    −(−1)^h A(z) + 3(16−2B),

where A has values (−54,18,18,−6,−6,2,2) by low Hamming weight. At B=4 the allowed palette forces h=0 and radical weight one or two. Under the seven-coordinate symmetry these are the same type: low characters correspond to even subsets of seven positions, with the removed coordinate restored by parity. Thus use z=1. In the complementary half there are twenty centered zero sites and twelve ordinary corrections, leaving opposite capacity 8. The [opposite capacity formula](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-CUT-PHASE-BUDGET.md) requires at least 12+4p at w=20 and 4+4p at w=23, where p counts collapsed pairs. The first budget is impossible; the second requires p≤1.

The XOR of the four support corrections is the high vector e and that of the twelve ordinary corrections is zero, using the [polar matrix identity](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-FOURTEEN-TRANSVERSE-EXCLUDED.md). Therefore the low support labels must form an affine plane: two repeated labels would use two doubled fibers and give total high XOR zero instead. Its high bits have odd parity. A high affine shear realizes all even changes on this plane, so it suffices to take the final high label one. Enumerate the 515 low support planes, exclude more than one collapsed site, and require a nonempty compatible scalar palette at every radical pair. This gives 225 planes after capacity and 185 after the scalar filter. Their exact stabilizer of the character z in the coordinate permutation group has order 240 and leaves six representatives.

For each of the six support rows, search the twelve ordinary sites in the complementary half, all with negative sign, exact XOR, both scalar entries of every pair, rank six, and the support sign pins. The replay gives 19,456 scalar rows, 6,912 rank-six phases and 6,144 pins. At w=23 the final exhaustive opposite check runs 10,496 pair-mean tests with no survivors.

Decode and unpack [the exact replay](w136-m23-min7-r6-k16-allneg-int-b4-2217.tar.gz.b64) and run `bash replay.sh`.
