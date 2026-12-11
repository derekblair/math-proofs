# A six-dimensional minimum span has polar rank at most two

Consider the XOR-normalized 33-point, minimum-cut-twelve case in the rank-eight, weight-136, half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). If its minimum directions span exactly six dimensions, their quadratic restriction has polar rank zero or two. The [previous step](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SIX-DEGENERATE.md) excluded polar rank six. This report excludes polar rank four. It is a written reduction with exact integer checks, not Lean or a solution of the original problem.

## Reductions by dual certificates

Enumerate the 92 polar-rank-four quadratic restrictions in a basis of six minimum directions up to basis permutation. With the same polar-orthogonal gauge and local inverse energy as in the previous step, the first relaxation excludes 1,332 of 1,856 distinct templates, by checked integer duals. The actual-fiber-mask relaxation with exterior Walsh intervals and each row's Parseval equality excludes 405 of the remaining 524. All 119 cases left omit the normalized origin and have quadratic weight 24 on U.

Within these cases, write n0 for origin cell occupancy, a for the number of minima, u and v for the projected W=5 and W=1 counts, and E for the sum of squared occupancies. Applying projected affine moments gives

    u+v=39−2a+8n0,   E=60+2n0−v.

The projected third moment T3, divided by 64, satisfies T3−3n0 E+2n0³ ≡ 0 (mod 6), by separating triples with a repeated location. The similarly normalized fourth moment T4 satisfies T4−3E²+2E ≡ 0 (mod 24). The repeated terms are 3E²−2Σ n_x⁴ and n_x⁴≡n_x² (mod 12). Enumerate the integer tuples meeting these and the ambient counts. In the trivial-cross cases also use the sign-weighted preferred layer: the signed sum on the dual quadratic support lies between −6 and 10, or at most 9 when the preferred layer is inner zero, since the origin is absent. For complementary digit of odd parity this signed sum is (5+a+v−4n0−2δ)/2, with δ indicating that preferred layer is inner zero. It follows by summing the three exterior affine-square equations using the anchored quadratic's phase.

Apply linear inequalities satisfied by every surviving tuple in (n0,a,v). The checker verifies each inequality on the exact integer tuple list, whether or not it was generated as a convex-hull facet. **88** more exact separating vectors eliminate the trivial-cross cases (ambient weights 112 and 144). There remain 31 basis patterns of one type: the cross map has rank two, the inner quadratic is zero and the ambient weight is 120.

## The final full-cross type

The radical of Q|U has dimension two. Its four occupancy cosets consist of the unshifted support A of the dual quadratic transform and three distinct shifts C_t, one for each nonzero exterior frequency. Q|U has weight 24, hence a four-dimensional bent core of weight six. The scaled default inverse in each shifted coset is −6σ(x) in the targeted row t and zero in the other two. In A it is zero except that all three origin values are −4. For any shifted cell with occupancy n the minimum squared energy is 36, except 4 for n=2. A nonminimum choice costs at least 96 extra. In A outside the origin the energy is 16n(4−n); the origin minimum (origin absent) is 32n0−16n0²+48.

Enumerate the four coset masses by inverting the radical row (33 and three values in {−7,1,9}). For each possible mass split and projected square moment, distribute occupancies 0 through 4 among every 16-cell coset. Comparing their least possible energy with 16(66+8n0−2v) leaves 13 scalar tuples, all n0=3 and v∈{1,3}. The fresh replay finds exactly five histogram types. Four leave no energy slack, and the fifth leaves only 96. A single nonminimum choice in the latter can flip one odd entry in its targeted row, or redirect the ±2 value of one doubleton to a different row. Any other deviation costs more.

For exterior row t the exact affine-square identity is Σ_x X_x(t)²+2X_0(t)+Σ_{x∈C_t}σ(x)X_x(t)=11. Since n0=3 and the origin is absent, X_0(t)=−1. The resulting three integer equations leave five candidate histogram-and-deviation arrangements. None can have the correct targeted core spectrum: invert in the radical coordinates at C_t. After multiplying by the quadratic sign, each core frequency must be in {−6,−4,−2,0,2}. If the targeted row has squared energy E_t, signed amplitude L_t=−ΣσX_t, and K frequencies congruent to two modulo four, these five value counts must be nonnegative with sum 16, first moment −4L_t, second moment 16E_t and count K of residue two modulo four. For zero odd entries K is forced by the doubleton parity; for two odd entries K=8 since their positions differ; otherwise K can safely range over {0,8,16}. The exact check rejects every remaining arrangement.

## Replay

The [terminal log](w136-m33-min12-rank6-polar4-final-0858-terminal.log) includes the 1,825 verified separating vectors, the complete integer histogram enumeration and the final five infeasible menu checks. Concatenate the numbered parts of `w136-m33-min12-rank6-polar4-final-0858.tar.gz.b64.part*`, decode, verify SHA-256 `adf93c8dc648aa8ecb7d71c3462acca3890499e95d1f77afd3542f07787288d7`, then unpack and run `bash replay.sh` with C++20, Python 3 and NumPy. No optimizer is needed to verify the certificates.
