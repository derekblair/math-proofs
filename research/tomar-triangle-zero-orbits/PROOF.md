# An exact census of triangle-profile two-zero arrangements

In the all-triangle four-subplane profile, the lines through two zero-depth points reduce to exactly **112204** configurations up to the applicable point and plane relabellings. This counts the two-zero layer only. It neither asserts that each configuration extends to an ambient core nor that any passes the actual-plane conditions.

## Graph, factorization and rectangles

The eight zero points form K8 under their pair labels. The sixteen 0013 lines give four matchings, one for each singleton color and its complementary depth-three point. Each matching covers all eight zeros. The remaining graph H is cubic with twelve edges. Its edges split into three groups of four, one for each unordered pair of complementary depth-two labels. For a group, arrange its four zero edges in a two-by-two rectangle indexed by the two literal points of each depth-two label. Adjacent cells must hold disjoint zero edges. This is precisely the requirement that no zero point repeat with a given depth-two point. The two-zero census includes these rectangle placements, rather than merely counting valid partitions.

For any such H, each unordered four-factorization F of its complement supplies the four singleton colors. A permutation of the four selected planes absorbs any ordering of these factors. Fix them sorted by their edge masks. The literal singleton at each matching edge may likewise be fixed by independent permutations of the four singleton copies of each color. Each rectangle can be put into a canonical form under swapping either its two rows or its two columns, corresponding to interchanging the two copies of a depth-two label. Distinct rectangles use disjoint label pairs, so those swaps are independent.

## Exact orbit census

Classify the six cubic graphs H on eight vertices. For each H in turn, enumerate complement factorizations and quotient them by Aut(H). Fix one unordered factorization from each orbit. Its stabilizer permutes the four factors and therefore induces a corresponding permutation of the four plane names. This action permutes the three rectangle types, transposing a rectangle when it exchanges the ordered representatives of complementary label sides.

To count fixed configurations of a stabilizer element g, enumerate the assignments of three allowed edge packets to the three rectangle types. Their edge sets must be preserved under the prescribed type permutation and g's action on zero edges. For a cycle of rectangle types, choose a normalized cell assignment at its first type and propagate it by the edge action and each required transpose. The choice is fixed exactly when its resulting assignment back at the first type equals the initial assignment modulo row and column swaps. Independent type cycles multiply their fixed counts. Burnside then gives the number of two-zero classes for each factorization orbit.

| Cubic representative in prior replay order | Automorphism group order | Unordered factorizations of the complement | Factorization orbits | Two-zero classes |
|---:|---:|---:|---:|---:|
| 1 | 1152 | 24 | 2 | 2426 |
| 2 | 16 | 8 | 3 | 22218 |
| 3 | 4 | 6 | 3 | 50632 |
| 4 | 12 | 4 | 1 | 11344 |
| 5 | 48 | 12 | 5 | 12336 |
| 6 | 16 | 6 | 2 | 13248 |

The replay enumerates the labelled H objects, uses all 8! zero permutations to transport them, and prints counts for the individual factorization orbits. It also explicitly constructs and canonicalizes all 33744 cell configurations over the first factorization representative of shape 3. Their 16872 orbits agree with the Burnside check independently of the cycle product calculation. It does not include completed 0112 or 1111 lines.

## Exact subsequent exterior stages

Once a two-zero configuration is fixed, each zero z still needs six 0112 lines. Each depth-two point not already paired with z supplies one slot, with singleton colors given by its complementary label. Every singleton color p has one literal copy already paired with z via 0013. The three remaining copies must be assigned bijectively to its three 0112 slots at z. To check that there are three slots, note that each zero is used by three edges of H. For each such 0022 edge exactly one of its depth-two labels avoids p. Among the six depth-two points avoiding p, exactly three are therefore still available at z. This gives at most 6^4 assignments per zero before global checking.

Each chosen 0112 line must use a new pair of singleton points. In a complete solution each singleton has exactly two exterior 1111 lines. Each such line contains one point of each singleton color, so during 0112 selection no singleton may be paired more than twice with copies of any other color. At completion the residual graph between each pair of singleton colors is exactly 2-regular on 4+4 points. The eight 1111 lines must partition all those residual edges into four-color cliques. Fix a singleton in the first color. It has two neighbors in each other color, so at most 2^3 triples can join it in a 1111 line. Consequently the entire final exact cover has at most 32 candidate four-point lines. A successful cover fixes the whole exterior; the internal plane choices can then be filtered by the existing binary matched-line relations.

The standalone exact replay is `node verify.js`. The reduction includes every abstract two-zero arrangement fulfilling the saturated local conditions. There is no stronger cap or full exterior census in this pass.

[Four-subplane profile and matched-line work in PR #165](https://github.com/derekblair/math-proofs/pull/165). [Tomar’s ambient core model](https://hexagonmath.org/pdf/2611.00389v1).


## Explicit representatives and independent all-shard checking

The default Node replay runs the Burnside count. Running
`node verify.js --representatives` additionally verifies every factorization
representative by direct orbit expansion: mark every row reached from a
configuration by a stabilizer operation and count it only once. This checks
all sixteen factorization orbits, not only the first control in shape 3.
Every Burnside subtotal is recovered independently of the cycle-product count.

`node verify.js --emit-representatives` emits one JSON line per two-zero
class, with the canonical three rectangle codes, edge mask of the cubic
graph, and four complement factor masks. Edges are indexed by their sorted
endpoint pairs on vertices 0 through 7, in lexicographic order. Rectangle
codes store their four edge indices from row-major cells in five-bit digits,
least significant cell first. The rectangles are in order (01|23),
(02|13), (03|12); the ordered sides of a rectangle fix row versus column.
The full emission was re-read as JSON, checked for exact distinctness and
hashed. It is an input for future 0112 search; no exterior completeness,
cap-three result, or full plane result is asserted.
