# Full polar rank in dimension six forces the normalized origin out of the point set

The initial screen left one quadratic type. The extension below excludes that remaining type, so this entire origin-included case is impossible.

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

## Extension: the remaining origin-included type is impossible

In the remaining type, there are three exterior rows with digit bias 1, because the complement is two-dimensional and its quadratic is nonzero on all three nonzero frequencies. Write a for the total number of minimum directions, u and v for the counts of W=5 and W=1 within U, E for the sum of squared occupancies, and n0 for the origin cell occupancy. Let σ(x) be the sign of the Fourier transform of (−1)^{Q|U}, which has magnitude eight everywhere. The projected moments give

    Σ_x n_x σ(x) = −16+2a+v−u,
    E = (191+2a+u−3v)/4,
    u+v = 37−2a+8n0.

Indeed, the restrictions have 28 digit-one and 35 nonzero digit-zero positions, and the first identity is Fourier orthogonality. The second is Parseval and the third is Fourier inversion at the origin.

For the prescribed type, the three scaled default inverses at x are all 3σ(x), except at x=0 where each is −1. At each positive-sign nonempty cell the minimum-energy fiber contains its inner zero; at each negative-sign cell the minimum-energy fiber contains its inner zero only if the cell is full. Among origin-included fibers at the origin, inner zero is already prescribed. For any fixed occupancy, violating these membership rules when there is a choice increases energy by 96. All sixteen subsets of the four-point fiber verify both statements; equivalently, the membership change swaps two scores whose difference is twelve in the expansion of the three squared errors.

Let P count the positive-sign nonempty cells and F the negative-sign full cells. The minimum possible total exterior energy, before requiring any global compatibility of the fiber choices, is

    3944 + 24 Σ_x n_x σ(x) − 16E + 96(F−P) − 32n0.

This follows by summing 27+64n+24σn−16n² in each cell, subtracting 96 for the cells counted by P, adding 96 for the cells counted by F, and adding the origin correction 104−32n0. Since the positive-sign mass is (33+Σ_x n_x σ(x))/2 and includes n0 points in one cell, P is at most this mass minus n0 plus one. Also F≥0. Comparing the resulting lower bound with the available energy 16(7+2a−v+u) gives 22a≥443+u+v+16n0, hence a≥20+n0. The origin relation also gives 2a≤37+8n0, and the third-moment parity makes a odd.

Pin n0∈{1,2,3,4} and every permitted odd a in those bounds. Across the 34 remaining basis patterns, **408** exact integer certificates cover all pairs. Of these, 103 certify infeasibility of the base relaxation and 203 give strict energy contradictions. The other 102 give a bound within 96 of the permitted energy, and occur only at n0=4 and a∈{25,27,29}. In these 102 cases, every actual fiber must therefore attain its local minimum. In particular the layer at inner zero has exactly B=P+F points. The sum of the three exterior Walsh values at projected direction zero is 4B−33, and each is at most 5, so B≤12. Substitute this into the exact margin:

    E_min − 16(7+2a−v+u) = 2556+8a+52v−44u+96(F−P)
                           ≥ 2556+8·25−44·28−96·12 = 372 > 0.

Thus the remaining type also fails. The conclusion is that **a six-dimensional full-polar minimum span forces the normalized point set to omit the origin**. This does not exclude origin-absent configurations or lower polar ranks. The [new exact terminal](w136-m33-min12-rank6-origin136-0842-terminal.log) and [source archive](w136-m33-min12-rank6-origin136-0842.tar.gz.b64.part00) cover the previous 180 certificates and the new 408. Decode, verify compressed SHA-256 `248f0af119bd6adc22616d14d247eaddb458448f835114b53c2ff8eab4baebc7`, unpack, and run `bash replay-origin136.sh`. The replay independently constructs all columns and checks integer inequalities; it does not use a numerical optimizer.
