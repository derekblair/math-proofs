# Sixteen negative corrections cannot use eleven transverse support-half sites

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), an affine-basis seven-cut with sixteen local corrections cannot have eleven corrections on a transverse Walsh-support half when all sixteen align negatively at the short peak. This holds at both distances. Other sixteen-correction cases remain open. This is exact replay, not Lean.

At the recentered peak A=−54 and T=−16, so the phase sign is negative. Normalize a transverse radical to the high frequency axis and the support half to bit zero. If B is the number of support-half corrections, the signed mate transform on the outside half is `2B−16`, which is −2 or 6. Thus B is seven or eleven. This replay treats eleven.

The five complementary corrections are all negative and ordinary, so the low positions have weights three or four. Their low XOR is zero: the local correction XOR is the period vector e, while the phase polar matrix `sum xxᵀ + eeᵀ` kills e. The latter matrix is obtained from the second bit of the negative character count plus an affine function defining the phase, as in the [fourteen-correction reduction](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-FOURTEEN-TRANSVERSE-EXCLUDED.md). The low XOR on the support half is zero as well.

Enumerate the 5,096 possible five-sets, quotient by the seven-coordinate symmetry to six ordinary representatives, and check that each radical pair allows some support-half Walsh value. Only one ordinary representative survives. Search its eleven-site support complement using exact paired-palette count constraints, then verify the scalar equation, phase rank and signed pins. The replay gives 40,794 scalar rows, 16,478 rank-six phases and 554 local pins. Grouping by the exact ordinary stabilizer and discarding the impossible pair budgets leaves 272 representatives. The remaining opposite means give 72 checks at w=20 and 590 at w=23, all zero.

Decode [the replay](w136-m23-min7-r6-k16-allneg-b11-transverse-2159.tar.gz.b64), unpack it and run `bash replay.sh`.
