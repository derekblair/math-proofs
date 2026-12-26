# At distance 158 the affine-basis seven-cut can only use eighteen corrections

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a seven-site short side of affine rank six at distance 158 cannot use twenty local corrections. Together with the [eighteen-correction floor](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-EIGHTEEN.md) and [transverse exclusion](RANK-EIGHT-D158-TWENTY-THREE-POINT-SEVEN-BASIS-TRANSVERSE-EXCLUDED.md), this leaves only eighteen corrections with an interior radical. That remaining case, distance 156 and the original conjecture are open. This is exact finite replay, not Lean verification.

At total budget 20, k=20 forces the number of collapsed pairs to be zero, as the opposite correction count is 20−p−k. Thus all signed correction positions lie on nonzero centered short sites. The peak T=−16 or −12 forces two or four positive corrections. Use interior radical representatives z=1,7,31 and let h be the support bit, B the support correction count and t its positive count. The signed mate palette and opposite capacity require

    σ((−1)^h A(z) − 3S + 6(B−2t)) ∈ {6,−2,−10,−18},
    number of complementary centered zero sites − (20−B) ≥ 20,

where S=16 or 12 and σ=−1 or +1 respectively. The necessary surviving combinations are:

| z | h | B | t when S=16 | t when S=12 |
|---:|---:|---:|---:|---:|
| 1 | 1 | 18 | 2 | 4 |
| 7 | 0 | 16 | 2 | 4 |
| 31 | 1 | 10 | 0 | 2 |
| 31 | 1 | 12 | 1 | 3 |
| 31 | 1 | 14 | 2 | 4 |

At B=18 both ordinary corrections are negative and have XOR e, the high vector. Thus they share an ordinary low label x of weight three or four. As in the [two-ordinary-site argument](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-SIXTEEN-TWOPOS-INTERIOR-FOUR-FOURTEEN-EXCLUDED.md), choose a unit frequency y off z missing from x. Then both short Walsh entries are 18, the ordinary Walsh sum is −2, and the two raw scalar entries sum to 48. Since the phase signs are opposite, they would have to sum to a difference of palette values, of magnitude at most 24.

The remaining cases use the same exact normalizations as the earlier [eight-and-ten support check](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-EIGHTEEN.md), now applied to signed ordinary rows with four, six, eight or ten sites. Fix the low single/double multiset with zero low XOR, quotient the high signs by affine evaluations and the low stabilizer, then place all positive support corrections up to the signed ordinary stabilizer. Complete the negative support positions, testing both scalar entries, the full XOR, the phase rank and the signed pins. No zero site is eligible for a correction in this case. The scope z=7,B=16 has 33 input charts and 384 pins; z=31,B=14 has 26 charts and 744 pins; z=31,B=10 or 12 has 164 charts and 5,964 pins. Each pin gives one admissible opposite mean test, all 7,092 of which fail.

Decode and unpack [the exact replay](w136-m23-min7-r6-d158-k20-2245.tar.gz.b64), then run `bash replay.sh` with Node.js, Python 3 and a C++20 compiler.
