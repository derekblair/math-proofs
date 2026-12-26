# A seven-point affine basis at twelve corrections has three phase geometries

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a seven-site short side of affine rank six with twelve corrections must have one of three phase geometries. This is a reduction applying to both distances, not an exclusion or a Lean proof.

Normalize the seven signed sites to the affine basis. Shift the largest short Walsh peak to zero. In six-bit short-hull frequency coordinates the grouped short row at weights zero through six is `(−54,18,18,−6,−6,2,2)`. Its spatial signs on the same low weights are positive at 0,1,6, negative at 3,4 and zero at 2,5. These are the ternary-centered Walsh sums of the signed basis; the extra spatial bit repeats the row.

The phase equation is `A−3T=σb`, with `b∈{6,−2,−10,−18}`. At the peak it forces T(0)=−12 and σ(0)=+1, so all twelve corrections have negative sign. T is divisible by four on H and congruent to two modulo four off H; hence their spatial XOR is the period vector e in the extra coordinate. There are at most two corrections at each low site. Counts by low Hamming weight are nonzero only at weights 2 through 5; weights 2 and 5 consume collapsed pairs.

The [grouped moment replay](w136-m23-min7-r6-k12-signed-mass-2137.py) enumerates low weight compositions and uses the Krawtchouk sum for each frequency weight. For each grouped sum it enumerates the possible pairs (sum T², sum σT) in the exact scalar palette. The complementary 64 values have σT∈{−2,6}, so Parseval fixes the number of sixes there. Use `sum σT=16B` for B corrections on the support half. The replay leaves 16 weight compositions per budget and B≤6. The low double-occupancy count is at most four.

Let n(y) be the number of negative correction summands. At k=12 the phase exponent is the second bit of n(y) on H and its complement off H. Thus the polar matrix is `sum_x xxᵀ + eeᵀ`, by expanding `binomial(n,2)` modulo two; the off-H indicator is linear. Let z denote the radical and h the support bit (the support half has x·z=h). The XOR of corrections in the bit-one half is `e·(z·e)`. The phase at z is `σ(z)=(−1)^h`, since σ(0)=+1. Splitting the correction sum by halves therefore gives

    σ(z)T(z) = 12−2B.

- **Transverse z:** normalize z=e by fixing H pointwise, and translate in the period so h=0. Since z lies off H, 12−2B is −2 or 6. The bound B≤6 forces B=3. Their XOR is zero, so the three support-half sites are the nonzero points of a linear two-plane in the low coordinates.
- **Interior z, h=0:** B is even. B=0 would give zero support-half transform on a radical pair outside H, but the mean of the two signed palette T values there is nonzero. Applying the palette at z using `A(z)∈{18,−6,2}` gives B=4 when h=0. These four sites have XOR e.
- **Interior z, h=1:** the same substitution allows B=2 only if A(z)=−6, but two distinct sites cannot have XOR zero and the bit-one XOR here is zero. The remaining case is B=6, with XOR zero; these sites form a six-site affine circuit of rank four.

The three remaining geometries still require opposite-side checks.

In the transverse case an exact local census now checks all 455 admissible low two-planes, reduced to nine coordinate-permutation representatives. The other nine corrections are negative ordinary points on the complementary half, so their low weights are 3 or 4. For each plane, the support-half transform is −3 on the annihilator and +1 elsewhere. Using that transform, the scalar constraints on a radical pair become exact allowed counts of the nine ordinary points in each character half. Exhaustive subset branching with these exact count intervals gives 13,456 scalar rows, 5,008 rank-six phases, and 256 signed pins. They lie over two normalized planes and reduce to twenty configurations by their coordinate-permutation stabilizers. All have no occupied short paired correction. These are local configurations, not solutions of the opposite completion problem.

Decode [the replay bundle](w136-m23-min7-r6-k12-geometry-2140.tar.gz.b64), unpack it and run `bash replay.sh` with Python 3 and a C++20 compiler.
