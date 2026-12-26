# Rank-six signed class 1 is excluded at 25 points

This is part of the 25-point, affine-rank-eight, weight-136,
distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
Twelve of eighteen classes in this branch are now excluded.
The 25-point branch and the original problem remain open.
The census is exact external computation, not a Lean certificate.

The 134 normalized radical slots for this class have correction
counts 12, 14, 16 and 18, with 47, 53, 26 and 8 slots respectively.
Earlier replays exclude [12](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ONE-TWELVE-EXCLUDED.md),
[14](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ONE-FOURTEEN-EXCLUDED.md)
and [16](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ONE-SIXTEEN-EXCLUDED.md).
All eight slots at 18 are interior. The 4,228,650 tangent joins
reduce to 1,104,750 projected seeds using the exact three-type
completion on omitted zero pairs.

For each seed the low Fourier half is fixed. To test a physical
lift, evaluate the high half as the Walsh transform of the
signed difference of the two positions in each spatial fibre.
This is the ordinary character pairing along the high bit. The
gauge and the independent product count are unchanged. There
are 1,416,941,568 lifts, of which 5,475,996 pass the scalar
palette, 3,292,380 have quadratic phase rank six and 1,064,412
satisfy the local signed conditions. Since the correction
budget is 18, the opposite test has quota zero. Both plain and
optimized configurations reject all 1,064,412 calls with no
orbit reduction of the signed bank. An independent checker
recounts every quota and directly evaluates 256 Walsh controls.

## Further rank-five progress

For rank-five class 4, count 14 is also excluded: 42 of 59
radical slots fail earlier joint moments. The other 17 produce
16,417 tangent joins, 424 projected seeds and 3,883,744 affine
gauge lifts. Of these, 39,882 meet the scalar palette, 25,920
have phase rank six, and 3,564 meet the signed constraints.
The two opposite configurations reject all 6,372 calls.
This does not exclude the entire rank-five class 4.

## Replay

Concatenate [part 0](m25-r6-j1-eighteen-and-r5-j4-fourteen-part-00)
and [part 1](m25-r6-j1-eighteen-and-r5-j4-fourteen-part-01) and
base64-decode. The gzip SHA-256 is
`a849d87e28a9b3e9d1512401938997a70fb6aca70854a9367ba797afb975f013`.
Run `bash replay.sh 6` for the count-18 case and
`bash replay.sh 5` for the separate rank-five case. The earlier
reports and archives justify the upstream reductions.
