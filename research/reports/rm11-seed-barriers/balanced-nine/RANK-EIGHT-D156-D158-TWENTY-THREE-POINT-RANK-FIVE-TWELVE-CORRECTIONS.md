# The affine-basis six-cut needs at least fourteen corrections

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), an affine-rank-five short side with six spectral points cannot have twelve local corrections. This applies to both distances, 156 and 158, since no opposite budget is used. The short local count is even and must therefore be at least fourteen. This is a written reduction with exact finite replay, not Lean verification or an exclusion of rank-five sides in general.

## Fixed phase half and two distinguished corrections

Use the [six-cut phase screen](RANK-EIGHT-D156-D158-NINETEEN-POINT-SIX-CUT-PHASE.md). Its lower bound and phase description depend only on the short row, not on the ambient support size. Normalize the six signed points to the all-positive affine basis on the first five axes. The centered signed spatial row is
`F(x)=center₃(−6+2·popcount(x mod 32))`, with each of its 32 entries repeated on four sites. The lifted Walsh row A is zero outside H, the first five frequency axes. Inside H it has coefficients +4 (six), −12 (twenty), and +36 (six).

At k=12 the phase is the exceptional flip q=q₀+1_H, and precisely two corrections lie on the true Walsh-support half. The correction XOR is zero. Let z be the nonzero radical of q, whose rank is six. Applying the polar matrix of q₀ to z gives the XOR of the two corrections on the true half: this uses the expression of the ordinary polar matrix as the sum of the rank-one matrices xxᵀ of the correction sites with zero total XOR. Applying the polar matrix of 1_H to z gives the same result, because q kills z. The XOR is nonzero, so z is transverse to H. Change frequency coordinates fixing H pointwise to send z to the sixth axis. The two-dimensional spatial period is then the span of the sixth and seventh axes, and the two corrected sites have the same first-five coordinates and differ by the seventh axis. Translate along the sixth spatial axis to make the true support half its zero half. These coordinate changes preserve the normalized short row. Swapping the two sites by translation along the seventh axis permits one ordering of unlike signs.

There are consequently 54 charts for the pair. In a nonzero spatial coset both signs must equal F. In a zero coset choose both positive, both negative, or opposite. Each of the other ten corrections is on the complementary half, so is ordinary. There are 21 nonzero five-bit cosets available, each with two positions of the prescribed sign.

## Exact search

Enumerate counts 0, 1 or 2 in each of the 21 cosets, totaling ten. On H the Walsh transform of this row depends only on the counts. With T denoting the correction transform, check the signed palette σ(A−3T)∈{6,−2,−10,−18}, where σ∈{±1} is unique when it exists. Require σT≡2 mod 8 on H and σT≡6 mod 8 off H. The first generator uses exact per-coordinate suffix bounds to prune a prefix only when no admissible T is in its reachable interval. The second uses a full count enumeration, masking compatible pair charts at the end. Both continue with each actual lift of the count vector, retain XOR zero, check the full scalar equation and phase rank, and test the signed Walsh values at the two distinguished corrections.

| Check | Count |
|---|---:|
| Count vector with pair chart surviving on H | 135 |
| Spatial lifts with zero XOR | 47,520 |
| Full signed scalar palette and phase congruences | 20,160 |
| Quadratic phase of rank six | 8,640 |
| Required distinguished Walsh signs | 0 |

Every rank-six survivor has the distinguished pair at first-five coordinate zero, with both signs positive, but the actual phase has Walsh coefficient zero at both sites. This contradicts their definition. The remaining k≥14 rank-five, rank-four, and full 23-point cases are not settled here.

Decode [the replay](w136-m23-min6-r5-k12-2105.tar.gz.b64), unpack it, and run `bash replay.sh` with a C++20 compiler.
