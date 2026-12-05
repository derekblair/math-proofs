# The four-site weight-32 centered row is impossible

In the nineteen-point branch of the weight-136 rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a four-site cut at half-distance 156 or 158 cannot have centered weight 32. The [weight-128 case is also excluded](RANK-EIGHT-D156-D158-NINETEEN-POINT-FOUR-PLANE-FULL-SUPPORT-EXCLUDED.md). The rank-three, weight-80 row is the only remaining short-side type when the minimum cut is four. This is a short written proof, not Lean verification.

Normalize the weight-32 centered spatial row as the indicator of a five-dimensional subspace F. Its integer Walsh half-row is +32 on a two-dimensional frequency subspace H and zero off H. Use the [ordinary short-side phase](RANK-EIGHT-D166-FINAL-EXCLUSION.md): the number k of small corrections is even, at least 18, and at most the total w≤27; their XOR is zero. The local equation A=3T+σb gives T(y)∈{10,14} on H, with σ negative at 10 and positive at 14. Off H the signed products σT are −2 or +6.

Let K be the affine Walsh support half of the rank-six quadratic phase σ, with normal z, and let B count corrections on K. Pairing T with σ gives ΣσT=16B. Each of the four distinguished values satisfies σT=(T²−12)/4−32; all the ordinary values satisfy it without the subtraction. Parseval therefore gives B=2k−32. In particular B<k.

An ordinary correction is inside F and its sign agrees with that centered row, so its sign is positive. A correction outside F occupies a collapsed pair and lies in K by the [half-phase pin](D160-W11-TEN-CUT-SIGNED-RADICAL-HALVES.md). Thus every correction outside K lies inside F with positive sign. Its Walsh contribution V(y) is the constant k−B=32−k on H.

If z∈H, the whole F lies in one half of z. It cannot be in K because then every correction would be in K, contrary to B<k. Therefore K is the half z·x=1 and every correction in K uses a collapsed pair: B≤p≤w−k. This forces k=18. The phase changes sign across a frequency shift by z, so T(y) and T(y+z) are 10 and 14 in one order. Their average is exactly the contribution V(y) of the complementary half z·x=0. This gives V(y)=12, contrary to 32−k=14.

If z∉H, take y∈H so y+z is ordinary. The Walsh contribution on K is U(y)=(T(y)+σ(y)σ(y+z)T(y+z))/2. It is 2 or 6 when T(y)=10, and 6 or 10 when T(y)=14. Hence V=T−U is either 4 or 8, and 32−k forces k=24 (k=28 is unavailable). At k=24 we have V=8, so U takes only the values 2 and 6 on H. Averaging U over H counts the signed K corrections inside F. They are all positive, so at most six of the B=16 K corrections are inside F. The other ten or more need collapsed pairs, exceeding p≤w−k≤3.

This excludes the centered weight-32 row in both cases.
