# Six-point affine basis at distance 158: two four-support cases remain at k=16

In the [distance-158 branch](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-CUT-REQUIRES-AFFINE-BASIS.md) of Lou–Xu–Wang Open Problem 1 with a 23-point spectrum, suppose a minimum six-cut is an affine basis and has 16 centered corrections, four on the support half of its phase. No transverse radical is possible. The only remaining interior classes are z=7,h=1 with one or two budget losses, and z=31,h=0 with one to four losses. This is a scoped exact reduction, not a Lean proof or a solution to the conjecture.

Use the same signed affine-basis chart and support-plane normal forms as the [fourteen-correction certificate](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-RANK-FIVE-FOURTEEN-FOUR-PINS.md). The support XOR calculation comes from the two phases' polar matrices and is unchanged by the increased correction count. For a transverse radical the four support sites have odd seventh-bit parity, and for an interior radical they form a plane. There are twelve ordinary corrections. Let Z be the number of zero centered cells on the ordinary half and e the number of ordinary corrections at those cells. The necessary upper capacity is Z−12+e. Since e≤p for total loss p, the opposite-mean bound at budget 20 requires
`Z−12+e ≥ 10+4p`, hence `3p ≤ Z−22`.

The transverse value is Z=22, forcing p=0. In the interior classes (z,h)=(1,0),(1,1),(7,0),(7,1),(31,0),(31,1), the respective values of Z are 24,20,16,28,40,4. Three classes have no feasible capacity, and class (1,0) can only have p=0. The other two have p≤2 and p≤4, using the correction budget in the last class.

When p=0 all sixteen corrections align at nonzero centered sites. The exact support-plane normalization leaves four transverse and 56 interior signed charts. The replay imposes the paired low scalar palettes, lifts ordinary counts to actual high sites, and checks full scalar signs, rank and support pins. The four transverse charts leave no signed pin. All 112,128 interior pins have radical class (1,1) or (7,0), with 13,824 and 98,304 respectively. Both fail the capacity bound, so no p=0 case remains. No claim is made about the two remaining positive-loss classes, other support counts, or distance 156.

Decode and unpack [the exact replay](w136-m23-min6-r5-k16-b4-aligned-2317.tar.gz.b64) and run `bash replay.sh` with Python 3 and C++20.
