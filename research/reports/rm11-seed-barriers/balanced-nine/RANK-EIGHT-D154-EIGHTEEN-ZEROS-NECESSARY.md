# Half-distance 154 requires exactly eighteen singular zeros

After [excluding half-distance 160](RANK-EIGHT-D160-FINAL-EXCLUSION.md), the remaining weight-136 residue for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4) has half-distance 154, 156, or 158. At 154, this note excludes 12, 14 and 16 singular zeros of the half-sum transform. Only 18 singular zeros with no active magnitude-four points remain at that distance. This does not rule out distance 154, and none of these finite replays is an end-to-end Lean proof.

Write (U) for the half-sum Walsh transform and (W=U/4). The divisor is integral under the rank-eight palette. The quadratic residue (Q) has 136 active sites, where (|W|) is 3 or 1. It has 120 singular sites, where (|W|) is 2 or 0. Let (A) be its singular zero set of size (h), and (B) its active magnitude-one set of size (t). At half-distance 154, the spatial half-sum has 102 nonzero entries. The [square identity and moment bound](RANK-EIGHT-DEFECT-MOMENTS.md) give (h+2t=426-4cdot102=18), with (h) even and at least 12. Balance gives (0in A).

## Covering the zero and low sets

The XOR of (A) is zero, and its binary second-moment matrix is the inverse polar matrix of (Q). Hence (A) spans eight dimensions. Fix a basis of eight singular points to the coordinate vectors, leaving (h-9) additional nonzero columns after omitting the origin. The XOR identity makes each of the eight rows of these extra columns odd. The inverse moment matrix determines (Q) uniquely because it vanishes on the normalized basis. The earlier congruence (H1_A+2H1_Bequiv-2epsilonpmod 8) fixes the XOR of (B) by evaluation at the eight coordinate vectors. Here (epsilon=H((-1)^Q)/16) and (H) is unnormalized.

At (h=12), all four odd-row presentations represent a single linear orbit. Its stabilizer has order 2,592; the 1,575 eligible active triples fall into 12 orbits. At (h=14), the 3,332 odd-row presentations give four linear orbits. Only two admit active pairs with the required XOR. They have 36 such pairs each and give six orbits in total. The equivalence test uses the complete relation-column multisets in an exact relation basis, not a hash or partial graph invariant. Every stabilizer map enumerated is checked on all 256 coordinates.

At (h=16), the active set (B) has one point, so its XOR specifies the whole set. The cover sorts the eight rows and the added columns in a compatible lexicographic order. A globally minimal presentation remains after discarding a row only when an actual linear basis exchange yields a lower word. Thus the 479 retained presentations cover every possibility. They are not claimed distinct up to linear equivalence. Eight exact shards cover the sorted first row, and filter 56,815,826 sorted presentations through 1,488,905 local minima and 1,219 valid zero-set geometries before the final one-point filter.

## The integer sign obstruction

An integral spatial half-sum requires (H Wequiv0pmod{64}). If (m_x=|W(x)|) and (s_x) is its negative-sign bit, expanding each Walsh character as a product of terms (1-2y_i) gives
[
 sum_{xsupseteq J}m_x(1-2s_x)equiv0pmod{2^{6-|J|}}qquad(|J|le5).
]
This uses ordinary integer multilinear coefficients; necessity follows by evaluating the Walsh polynomial and applying integral inclusion-exclusion. Only the first three layers of these conditions are needed here.

The first layer, after dividing the sign term by two and taking parity, determines the signs on the 136 active sites up to nine affine sign bits. The matrix rank is 127 in every fixture; multiplying by a global sign and a Walsh character fixes the signs on any active affine basis. The second layer fixes a linear system for the singular-site signs. It leaves (24,22,20) free bits respectively at (h=12,14,16). The third layer requires the signed selection counts on every coordinate face (|J|le2) to agree modulo four. There are 37 such faces. On the second-layer affine sign space each high bit is quadratic, since the high bit of a count is the parity of its number of unordered pairs. A grouped Gray-code traversal exhausts all assignments after exact linear elimination. A separate direct traversal skips the quadratic representation and checks all face counts modulo four on the full second-layer affine space. Both reject every fixture.

| Singular zeros | Retained fixtures | Free bits in the direct replay | Third-layer survivors |
|---:|---:|---:|---:|
| 12 | 12 | 24 | 0 |
| 14 | 6 | 22 | 0 |
| 16 | 479 | 20 | 0 |

Decode and unpack the [12/14-zero bundle](w136-d154-small-zeros-1752.tar.gz.b64) and the [16-zero bundle](w136-d154-sixteen-1752.tar.gz.b64) separately and run `bash replay.sh` with Python 3 and C++20. No timeout is counted. The eighteen-zero case, and distances 156 and 158, remain open here.
