# Two-point cuts with twenty-two corrections are impossible

For the nineteen-point branch of the weight-136 rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), this excludes every two-site cut at half-distance 158. At half-distance 156 a two-site cut now requires 24 small-side corrections and two or three collapsed pairs. The four- and five-site minima are untouched. This is a written reduction with exact integer replay, not Lean verification.

## Three cells of the correction support

Use the [projection bound](RANK-EIGHT-D156-D158-NINETEEN-POINT-TWO-CUT-PROJECTION.md) for the two-site side. Its ordinary quadratic phase has rank six and radical z distinct from d, the normal to the centered spatial support. Translate the support of W to z·x=0 by a spatial shift with d·x=0; this leaves A(0)=A(d)=64. Use coordinates (v,h,t) with v in F₂⁵, h=z·x and t=d·x.

When k=22, B=8. For each frequency y in {0,d}, the signed correction transform restricted to W support has absolute value at most eight. In the earlier four-element projection palette only −6 fits, forcing T(y)=18, σ(y)=−1. Hence the ordinary (unsigned-by-σ) projection on h=0 is +6 at both frequencies. Every correction at a centered zero is paired and must be in W support (the half-phase pin); the h=1 corrections therefore have t=0. There are at least two t=1 corrections, and at most two because six positive units are needed in the t=0,h=0 cell of size at most eight. Consequently:

- h=0,t=0: six positive sites P with signed mass six;
- h=0,t=1: two sites with opposite signs;
- h=1,t=0: fourteen sites N, one negative and thirteen positive (their mass is 18−6=12);
- h=1,t=1: empty.

The ordinary phase's polar matrix is the correction second moment over F₂. Its kernel contains z, so each of the h=0 and h=1 subsets has XOR zero. In v-coordinates the two t=1 sites differ by the nonzero XOR e of P. The fourteen N sites XOR to zero.

The affine transformations v ↦ Lv + a + bh + ct permit independent translations in the three occupied cells, with a common invertible linear L. Normalize the minority opposite signs to 0 positive and e negative and the negative N site to 0. A six-point set P with nonzero XOR has affine rank three, four or five. Rank three is a three-flat minus a pair, rank four has a unique affine relation which must have length four (length six would give XOR zero), and rank five is an affine basis. Each description gives one orbit of six-point sets under affine transformations and yields the explicit templates in the replay.

## Exact replay

For a template P the local Walsh row at dual coordinates (y,a,b) is

    T = H(P)(y) + (−1)^a H(N)(y) + (−1)^b(1−(−1)^(e·y)).

The code covers all C(31,13)=206,253,075 choices of the positive N sites in each template. It checks zero XOR, the four ordinary scalar constraints at each of the 31 nonzero y, and the rank-six Walsh phase and its actual signs at the pinned correction sites. Only rank-three P survives. The 24,576 survivors split into four orbits under invertible maps preserving the three-flat direction and e. Such a map preserves the two-point complement of P up to a translation, which is allowed independently of the two other normalizations. The explicit 9,216 matrices and every resulting orbit are checked against the survivor set.

For each representative, apply the same [opposite half-mean budget check](RANK-EIGHT-D156-D158-SEVENTEEN-FINAL-EXCLUSION.md) used for the earlier projected correction rows, with the two locally occupied paired sites fixed. The zero-half capacity after subtracting the fourteen ordinary opposite-half small corrections is 18. The total correction and collapsed-pair rows are (24,2), (27,2), (27,3), (27,4), and (27,5). All twenty representative/row checks terminate with no surviving mean.

For (24,2) there is also an independent simpler direct check. There are no opposite corrections, so the opposite mean budget has exactly six sign changes among the thirty-two zero sites in the opposite phase-support half. Explicitly test all 906,192 choices for each representative. Compute each candidate's 64 means by direct integer character sums and reject as soon as one leaves the allowed mean palette {−18,−14,−10,−6,−2,2,6}. None survives even this weaker necessary test.

Decode and unpack [the replay](w136-m19-k22-2018.tar.gz.b64), then run `bash replay.sh` with C++20 and Python 3. No interrupted or timed-out run contributes to the exclusion.
