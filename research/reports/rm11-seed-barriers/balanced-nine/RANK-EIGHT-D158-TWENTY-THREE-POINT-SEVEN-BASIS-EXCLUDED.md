# An affine-basis seven-cut is excluded at distance 158

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), there is no seven-point short cut of affine rank six at distance 158. This does not exclude smaller affine ranks, other cut sizes, or the remaining distance 156. It uses exact finite replays, not Lean verification.

The [correction floor](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-EIGHTEEN.md), [transverse exclusion](RANK-EIGHT-D158-TWENTY-THREE-POINT-SEVEN-BASIS-TRANSVERSE-EXCLUDED.md), and [twenty-correction exclusion](RANK-EIGHT-D158-TWENTY-THREE-POINT-SEVEN-BASIS-TWENTY-CORRECTIONS-EXCLUDED.md) leave an interior radical with eighteen corrections. At the centered −54 peak, T=−16 or −12, so there are one or three positive corrections. The signed mate palette

    σ((−1)^h A(z) − 3S + 6(B−2t)) ∈ {6,−2,−10,−18}

uses S=−T, phase sign σ, support bit h, support count B and positive support count t. For the actual normalized template on the two halves, the opposite capacity is the complementary zero count minus 18−B, and must be at least 16+4p. Also p≤2 since the total correction budget is 20. Together with ordinary sign capacity this leaves twenty interior parameter rows: one for B=6, one for B=8, five for B=10, seven for B=12, four for B=14, and two for B=16. The attached arithmetic selector prints the twenty rows.

Both B=16 rows have z=1, h=1 with all positive corrections on support. The two ordinary negative sites are a high pair x,x+e, so a unit y outside z missing from x has A(y)=A(y+z)=18 and V(y)=−2. The raw paired sum is 48, contradicting opposite palette signs, whose sum is a difference of magnitude at most 24.

For B=6 fix the signed support shape, by the affine circuit or double-fiber normalization. For B=8,10,12,14 fix the smaller ordinary side. Its centered signs are fixed by its position; the low XOR is zero, and its required high parity determines the singleton high orbit up to affine shears and the low stabilizer. Place remaining positive sites up to the stabilizer, then exhaust negative positions using full XOR, exact paired palette, quadratic rank, and signed pins. In each capacity-admissible pin row check every possible opposite mean. The results:

| Support count B | Signed input charts | Local pins | Opposite mean checks |
|---:|---:|---:|---:|
| 6 | 20 | 72 | 72 |
| 8 | 34 | 1,262 | 1,810 |
| 10 | 284 | 8,741 | 9,929 |
| 12 | 108 | 7,458 | 10,940 |
| 14 | 104 | 10,080 | 10,592 |

All tests in the table have zero survivors. Together these exclude all possible affine-basis seven-cuts at distance 158 in the 23-point branch. Decode and unpack [the exact replay](w136-m23-min7-r6-d158-k18-interior-2247.tar.gz.b64), then run `bash replay.sh` with Node.js, Python 3 and a C++20 compiler.
