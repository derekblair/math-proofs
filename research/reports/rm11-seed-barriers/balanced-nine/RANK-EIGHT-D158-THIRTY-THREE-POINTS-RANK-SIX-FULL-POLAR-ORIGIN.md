# A necessary quadratic type for the origin-included, rank-six branch

Consider the same 33-point, minimum-cut-twelve branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). Suppose the minimum directions span a six-dimensional space U, the restriction of the normalized even half-weight quadratic to U is polar-nondegenerate, and the XOR-normalized point set contains the origin. Then the restriction has weight **28** and the anchored quadratic on its two-dimensional polar-orthogonal complement has weight **3**. In particular the ambient quadratic has weight **136**. This is a necessary condition, not a construction or an exclusion of all rank-six spans. The exact check is not Lean.

## Projection and energy constraints

Choose six independent minimum directions as a basis for U. Each is a zero of the quadratic, so its polynomial in this basis has zero linear terms. Enumerate the 156 orbits of the 15 possible pair-coefficient sites under basis permutations; 47 have polar rank six. The quadratic basis permutations preserve the six constrained minimum directions. In the polar-orthogonal complement all cross characters vanish for full polar rank, so only the eight anchored two-variable quadratics are needed.

For each projected cell x choose an occupancy n_x in 0,…,4, with the origin included or excluded as prescribed in its own cell. The projected Walsh row W(y) is the inverse-paired Fourier transform of these occupancies. Its six basis-direction values are 9. The other allowed values are −7, 1 or 9 (quadratic digit zero) and −3 or 5 (digit one). Use exactly one possible occupancy in each cell and one possible Walsh value in each nonzero direction. The exact count, frequency identities and Parseval relation are

    Σ_x n_x = 33,
    W(y) = Σ_x χ_y(x)n_x,
    64 Σ_x n_x² = 33² + Σ_{y≠0} W(y)².

On the three exterior rows there is no value 9. Let D_x(t) be the inverse of the default row (−7 or 5, determined by the quadratic digit) and X_x(t) the true inverse. Parseval in the 64-coordinate projection gives

    Σ_{x,t≠0}(4X_x(t)−4D_x(t))² = 16 · (number of small entries outside U).

Each cell's minimum energy for a prescribed occupancy and origin flag is computed from its four-site fiber. The checker independently enumerates all 16 subsets for this local calculation. Let a be the number of entries W=9, let C_j count the projected entries in palette class j, and let z be the origin flag. Moving the small entries inside U onto the left side gives the inequality

    sum of local minimum energies + 16(C_1 + C_−3) − 32a ≤ 16(51−16z).

Also each projected palette count must fit its exact ambient count, given by the earlier [moment equations](RANK-EIGHT-D158-THIRTY-THREE-POINTS-SIX-MINIMUM-CUTS.md). These constraints are linear in the occupancy and Walsh choice indicators after listing the costs and squared values in the columns.

## Exact certificates and what remains

Allowing nonnegative real weights on the columns is a relaxation. An integer dual proves an exclusion when it is nonpositive on the slack directions, gives a lower bound column by column, and has a strictly greater value than the permitted energy. The checker tests those relations as Python integers independent of the optimizer. Each of the 180 verified certificates excludes one of the 376 distinct relaxed cases; the other 196 are unexcluded. At z=1 their only type is g=136, weight 28 on U and weight 3 on the complement. There are 34 unexcluded z=1 basis patterns in that type. No existence is inferred from an unexcluded relaxation.

Fresh source replay regenerated the 47 basis patterns, all 752 labeled cases before redundancy removal, and every exact certificate check. See the [terminal log](w136-m33-min12-rank6-polar6-0836-terminal.log) and [archive](w136-m33-min12-rank6-polar6-0836.tar.gz.b64.part00). Decode and verify compressed SHA-256 `b4aad812d288fe25e9694fae2f9d75f6a1b8d9c6357b824d85723cff4d65dc8f`, then unpack and run `bash replay-polar6.sh` with C++20, Python 3 and NumPy.
