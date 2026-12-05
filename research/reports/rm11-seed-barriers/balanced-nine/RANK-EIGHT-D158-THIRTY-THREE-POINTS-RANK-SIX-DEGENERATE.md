# A six-dimensional minimum span has degenerate polar restriction

If the minimum directions of an XOR-normalized 33-point set of minimum affine cut twelve span a six-dimensional space U, the restriction of its even half-weight quadratic to U has polar rank at most four. This covers both whether the normalized origin is in the point set and whether it is out. It only concerns the rank-eight, weight-136, half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The original problem remains open, as do six-dimensional spans of lower polar rank and higher-dimensional spans. The certificate checks are exact but not Lean.

## Complete the missing origin-absent branch

The [preceding proof](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SIX-FULL-POLAR-ORIGIN.md) excludes origin-included configurations with full polar rank on U. Its first certificate bank leaves 162 of the origin-absent, full-polar cases. To treat those, extend the previous relaxation. A column for a quotient cell now chooses an actual subset of its four local points, not just an occupancy count. Its columns therefore specify each of the three inner Walsh coefficients X_x(t). Projected Walsh columns still use the six basis directions and the same exact palette and ambient count constraints.

For each nonzero complementary frequency t, impose the bounds for each exterior Walsh value W(y,t)=Σ_x χ_y(x)X_x(t), using digit d(y,t)=Q_U(y)+Q_T(t). If d=0 the permitted values are −7,1, and if d=1 they are −3,5. In either case the square on the two allowed values is an affine function of W:

    W² = (8d−6)W + (7+8d).

Consequently one more linear equality per exterior row imposes exact Parseval: 64Σ_x X_x(t)² is the sum of these affine expressions over y. This is a necessary equality even though the individual columns may have real weights in the relaxation. The complete enlarged system is infeasible in **161** cases, with exact integer separating vectors checked independently against the explicit columns. The remaining case has weight 36 on U, a two-dimensional complementary quadratic of weight 3, and ambient quadratic weight 120.

## Last case: the inner-zero layer is too large

Write a for the number of minimum directions, u and v for the projected counts of W=5 and W=1, n0 for the origin cell occupancy, and E=Σ_x n_x². Let σ(x) be the sign of the Walsh transform of (−1)^{Q_U}, which has magnitude eight. In this last case σ(0)=−1. Counting the nonzero positions of both digit types and applying the projected moments gives

    u+v = 33−2a+8n0,
    E = 51+2n0−v,
    M := Σ_x σ(x)n_x = −39+4a+2v−8n0.

For each of the three exterior rows, the complementary digit is one. Expand its affine-square Parseval identity with the Walsh sums at zero and with the sign of Q_U. This gives

    2Σ_x X_x(t)² + 4X_0(t) − Σ_x σ(x)X_x(t) = 21.

Sum across the three rows. Local Parseval gives Σ_{t≠0}X_x(t)²=n_x(4−n_x). Since the global origin is absent, Σ_{t≠0}X_0(t)=−n0. Let p_x indicate whether the inner zero occurs in cell x and let D=Σ_x σ(x)p_x. Then Σ_{t≠0}X_x(t)=4p_x−n_x. Substitution gives 4D=201−2E−4n0+M, so

    D = 15+a+v−4n0.

The inner-zero layer population B=Σ_x p_x is at least D. The three exterior Walsh entries at projected direction zero are each at most 5, and their sum is 4B−33. Thus B≤12. The origin-absent condition gives n0≤3, and the third-moment parity at quadratic weight 120 makes a odd. Since the minimum directions span six dimensions, a≥7. If n0≤2 then D≥14, impossible. If n0=3 then a+v≤9, hence a≤9. But now u=57−2a−v≥39, contradicting the fact that Q_U has only 36 digit-one positions and W=5 occurs only at those positions.

## Replay

The [fresh terminal](w136-m33-min12-rank6-fullpolar-final-0846-terminal.log) covers the preceding 180 certificates, the 408 pinned origin-included certificates, and these 161 final separating vectors. The checker independently forms the necessary inequalities and validates the last layer argument's finite integer conditions. Concatenate the two numbered parts of `w136-m33-min12-rank6-fullpolar-final-0846.tar.gz.b64.part*`, decode, verify compressed SHA-256 `0b15d058774cd3fe49f32201e80ff4f5ddbf3c2c92212eb688f88b3bbb781bca`, unpack, and run `bash replay-fullpolar-final.sh` using C++20, Python 3 and NumPy. No numerical optimizer is required for replay.
