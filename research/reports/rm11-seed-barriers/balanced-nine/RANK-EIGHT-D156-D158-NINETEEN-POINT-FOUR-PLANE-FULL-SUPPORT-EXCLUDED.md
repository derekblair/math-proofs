# Full-centered-support four-point plane requires 36 corrections

In the nineteen-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a four-site spectral side that is an affine plane cannot have centered spatial weight 128. Such a side would require at least 36 local correction terms, more than the totals 27 and 24 available. The weight-32 affine-plane side and the rank-three four-site side are not excluded. This is an exact local analytic obstruction, not a Lean proof.

Normalize the four spectral sites to a binary plane. After normalizing the three affine-basis signs, the fourth sign must be negative to have centered spatial weight 128. Its integer Walsh half-row is (−64,−64,−64,+64) on that plane and zero elsewhere. The ordinary phase is forced as in the [three-cut argument](RANK-EIGHT-D156-D158-NINETEEN-POINT-THREE-CUT-EXCLUDED.md). The palette and the bound of 27 terms imply T ∈ {−18,−22} at each negative coefficient and T ∈ {18,22} at the positive one.

Let D be the four signed sums of correction terms on the four spatial cosets dual to the plane, so that T restricted to the plane is the four-point Walsh transform of D. The four-point transform of the sign vector (−1,−1,−1,+1) has all magnitudes two. Taking its inner product with D therefore gives

    72 ≤ Σ |T| ≤ 2 Σ |D| ≤ 2k,

where k is the number of local correction terms. Thus k≥36. The same exact arithmetic replay is `python3 w136-m19-three-cut-signs-1955.py`.
