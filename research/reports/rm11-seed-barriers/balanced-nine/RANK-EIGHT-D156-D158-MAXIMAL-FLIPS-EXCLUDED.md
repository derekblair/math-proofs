# The maximal correction counts are excluded at both remaining half-distances

Following [the half-distance 154 exclusion](RANK-EIGHT-D154-FINAL-EXCLUSION.md), the weight-136 profile for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4) retains half-distances 156 and 158. At those distances this note rules out correction counts 31 and 28, respectively. Neither whole half-distance is excluded. These are exact computational exclusions with written reductions, not end-to-end Lean proofs.

In both cases (m+w= rac{3(256-d)-208}{2}), where (m) is the odd spectral size and (w) the number of corrections. The maximal (w) under the preceding bound (mge15) thus has (m=15).

## A two- or four-site side

Every affine split has two nonempty halves, since the spectral points span the eight-dimensional affine space. The small-side proof for (kle16) from the [distance-164 calculation](RANK-EIGHT-D164-SEVENTEEN-NINETEEN-FLIP-EXCLUSION.md) uses local correction count (k), not the total (w). Above that count, the same deficient-hull phase argument gives even (k), zero projected correction XOR, and the phase at zero centered Walsh support on all frequencies. This is independent of the new maximum (k). In particular (sigma Tequiv6pmod8), where (T) is the signed Walsh sum of the (k) local corrections.

Let (a_j) count its magnitudes, where (j=2,6,10,ldots). Parseval gives (sum_j (j^2-4)a_j/32=4k-16). The [signed Walsh moment](RANK-EIGHT-D162-TWENTY-TWENTYTWO-FLIPS-EXCLUDED.md) is (16B), with (B) the number of correction sites in the phase Walsh support. The signed values for (j=2,6,10,14,ldots) are (-2,6,-10,14,ldots). Eliminating (a_6) gives the extended identity
[
 B=2k-24-2(a_{10}+a_{14})-6(a_{18}+a_{22})-12(a_{26}+a_{30}).
]
Use (B=k) for correction affine rank six, (Bge4) for rank seven, and the existing exclusion below rank six. For each possible (j) the palette specifies allowed (|A|) by (|3sigma T+b|), (bin{6,-2,-10,-18}). The exact signed small-shape screen uses these constraints on the magnitudes and their counts. It rules out a one-site side for every allowed (k). Only the size-two centered weight 64 and the size-four centered weights 32, 80, and 128 occur in the cover used below.

If no two-site side exists, the affine code moment calculation on the 15 distinct sites gives at least 15 directions with a four-site side when the possible smaller sizes are (3,4,5,6,7). This calculation uses the exact second moment and nonnegative integral dual MacWilliams coefficients; it does not assume all retained distributions are realizable. Thus a candidate must have a two-site side, or, if none exists, a four-site side. The opposite side has full affine rank seven: a nonconstant tangent form constant on it would, by lifting in two ways, create a smaller side of size at most half the selected side. That contradicts the exclusion of size one for the two-site case, or the exclusion of sizes one and two in the chosen four-site case.

## Opposite rows and period-coset capacities

For a direction with (p) collapsed pairs and small-side centered weight (u), the opposite count and centered weight are (k'=w-p-k) and (u'=128+w-3p-u). The small-side weight-64 support is a six-flat; the weight-32 support is a five-flat. Any unpaired correction on that side lies in its centered support, so correction affine rank seven requires respectively at least one or two occupied pairs; rank six requires at least one when the support is a five-flat. The weight-80 support lies in a union of five cosets of a four-dimensional period. The weight-128 case needs no geometry test.

As in [the earlier maximal-count obstruction](RANK-EIGHT-D160-TWENTYFIVE-FLIPS-EXCLUDED.md), an opposite centered zero outside the selected small support uses a collapsed pair. For each opposite chart passing the scalar test, test all affine-period orientations by partitioning the 128 positions into the dual cosets. The minimum number of opposite zeros outside the possible support union is obtained from the smallest coset counts. If this lower bound exceeds (p), the chart cannot occur. For full-rank opposite sizes 11 and 13, the signed basis-exchange screen covers respectively 832 and 422,432 signed rows, yielding 764 and 825,431 chart/count rows before the coset comparison.

| Half-distance | Weight 32 groups | Weight 64 groups | Weight 80 groups | Weight 128 groups | Surviving groups |
|---:|---:|---:|---:|---:|---:|
| 156 | 42 | 36 | 56 | 12 | 0 |
| 158 | 25 | 20 | 36 | 4 | 0 |

Decode and unpack [the replay](w136-m15-high-flips-1819.tar.gz.b64), then run `bash replay.sh` with C++20 and Python 3. The code regenerates each required target, scalar bank, and exact period counts. The claims here do not extend to the next correction count or assert a solution of nonlinearity 242.
