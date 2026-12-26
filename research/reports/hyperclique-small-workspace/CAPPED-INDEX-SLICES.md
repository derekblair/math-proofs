# Output-coordinate slices and capped inner blocks

**Written proof, not Lean-verified or independently reviewed.** In the read-only exact counting model of [the original draft](PROOF.md), deterministic time O(n^(4−min(5ε,1)/200)) and workspace O(n^ε) suffice for 3-uniform 4-hyperclique counting, for each fixed 0<ε≤1. For an explicit unweighted Max-3-SAT input on N variables this gives O*(2^((1−σ/40)N)) time and O*(2^(σN)) workspace for fixed 0<σ≤1/20. For these workspace exponents this improves the previous explicit slope 1/1300 in this draft; no global best or polynomial-space constant-exponent claim.

## Slice the two output indices before creating a tile

Use Fischer's signed recursion and on-demand input entry computation from [the original draft](PROOF.md). Use q=2^64 and even full depth m, where n=q^m after constant-factor padding. Each of the four external coordinates at a leaf has length L=√n, while a,b≤L and c≤2^m. Set B=2^(3m). Every tile size used below is a power of two dividing L.

The two transverse product blocks share exactly two matrix indices that remain after their two respective inner sums. Fix those two output indices to single values first and process one external tile at a time. This slices only a sum of products of two completed contractions; it does not take a product of partially summed contractions. For each pair of fixed external coordinates inside the tile, stack the two other external coordinates to make the rows and columns of an ordinary matrix product. If the external tile side is r and an inner block has length z≤r, a total of O((r/z)^2) square products computes its contributions to the r×r array. Use the fixed rational bilinear square algorithm with exponent <12/5 from the preceding proof, and set λ=2/5. Sum inner blocks into the same output cells before multiplying entries from the two transverse blocks. For two fixed matrix output indices only O(r^4) live output cells are needed, plus O(r²) for the square work buffers. Apply the earlier small-modulus bit-space accounting; no signed leaf materialization.

For AB/CD use tile side c with inner blocks of length c. There are ab choices of fixed matrix output indices. Total leaf time, suppressing polylogs, is L⁴ X with X=ab c^λ.

For BC/DA use side r=min(max(a,b),B). The two summed dimensions are respectively b and a. For an inner dimension z in {a,b}, use blocks of length min(z,B), which always divide z and r, even when the two products require different block lengths. The time for that product summed over all tiles and fixed output indices is L⁴ c² z/min(z,B)^(1−λ): each pair of fixed external coordinates in a tile pays O(r² z/min(z,B)^(1−λ)), and the other two external coordinates of that tile supply the r² output entries. Accounting for both products and their final dot yields L⁴(Y+Z), where
```
Y = c²(a^λ+b^λ),   Z = B^(-(1−λ)) c²(a+b).
```
Indeed z/min(z,B)^(1−λ)≤z^λ+B^(-(1−λ))z. Both pairings have space soft-O(B⁴)=soft-O(n^(3/16)); the AB/CD pairing has c≤B. This output slicing is what avoids an extra factor ab or c² in live memory.

## Average the oversized blocks, rather than charging their worst leaf

Per leaf choose the cheaper pairing. Since min(X,Y+Z)≤min(X,Y)+Z, a valid time bound follows from summing X^(7/8)Y^(1/8)+Z over all leaves. Nonnegative subadditivity bounds the first summand by the sum of two monomials, (a^(37/40)b^(7/8)+a^(7/8)b^(37/40)) c^(3/5).

For monomial a^i b^j c^k, one step in the a direction multiplies its total by q q^i+binom(q,2) 2^k, and a step in the b direction substitutes j for i. Its normalized multiplier per depth step over the entire alternating tree is therefore
```
R(i,j,k) = sqrt((q^(i−1)+(1−1/q) 2^(k−1))
                 (q^(j−1)+(1−1/q) 2^(k−1))).
```
Normalization is by q² per step, exactly cancelled by L⁴=n⁴/q^(2m). For the first two monomials, R² < (1/25+19/25)(1/250+19/25) < 2^(−2/3). Here q^(−3/40)<1/25, q^(−1/8)=1/256 and 2^(−2/5)<19/25, verified by raising to integer powers. For the two overflow monomials the shared coefficient B^(−3/5)=2^(−9m/5) supplies the needed saving: R(1,0,2)²=(3−2/q)(2−1/q)<6<2^(8/3), and 9/5−4/3>1/3. Consequently the total is soft-O(n⁴ 2^(−m/3))=soft-O(n^(4−1/192)). The enumeration of all nodes is covered: each node's normalized recurrence uses fewer than q² children, and each leaf time estimate already charges at least one elementary operation.

## Derive the small-workspace frontier

For any fixed ε split each original domain into blocks of size ⌈n^θ⌉ with θ=min(5ε,1). Run the capped algorithm on one four-block combination at a time. This yields soft-O(n^(4−θ/192)) time and soft-O(n^(3θ/16)) workspace, with 3θ/16≤15ε/16. Slack absorbs the suppressed factors and gives the stated bound. For Max-3-SAT take ε=4σ and use the existing four-variable-block implicit reduction, including target-count-vector enumeration and witness recovery. All assertions use the same arithmetic and input representation as in the earlier draft; no faster unrestricted-time algorithm or new square matrix multiplication bound is asserted. The improvement uses capped *internal* FMM blocks, output-index slicing and an averaged penalty, not a new signed recursion or a new domain-chopping reduction.

[Exact replay](check-capped-index-slices.mjs) checks the scalar exponent bounds and compares the two blocked/sliced pairings against literal signed traces. It uses ordinary loops for the block products, not implementation benchmarks of the asymptotically fast square primitive.
