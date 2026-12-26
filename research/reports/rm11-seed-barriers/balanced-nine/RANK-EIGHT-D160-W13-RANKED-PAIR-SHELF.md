# Thirteen corrections force at least 21 short directions with at most one pair

For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the thirteen-correction case at half-distance 160 previously required 13 size-nine or size-ten spectral directions with at most one collapsed pair. An exact correction-relation census raises this to **21**, with no assumption on the correction rank. If the spectrum contains a deficient nine-site line, or if XOR of the spectral positions is a spectral position, the minimum improves from 21 to **29**. These are necessary bounds, not a contradiction, a Lean proof, or an improvement of the overall half-distance cap.

## Pair classes of thirteen points

Label the thirteen distinct corrections. Mapping even subsets to the XOR of their positions gives an image of dimension r, their affine rank. The relation code has dimension 12−r, consists of even-weight words, and cannot have a weight-two word. Two unordered pairs have the same direction precisely when the XOR of their incidence masks is a relation. For distinct pairs this requires a weight-four relation and the pairs must be disjoint. Every weight-four word identifies three pairs of pairs.

To enumerate every possible relation code up to coordinate permutation, pick a basis for its row space and write the thirteen generator columns as vectors of dimension d=12−r. They span that dimension; select d independent columns, move them to the front, and apply an invertible row operation to turn them into the coordinate vectors. Sort the remaining 13−d columns. Their XOR must equal the XOR of the coordinate vectors, so the final sorted column is determined by the others. The exact census rejects all zero, weight-two and odd nonzero relation words, joins the three complementary pair groupings for each weight-four word, and checks all 78 pairs and the exact collision identity. Duplicate representations are harmless: this is a maximum and histogram census, not a count of equivalence classes.

| Correction affine rank | Legal sorted representations | Distinct pair histograms | Most directions with two or more pairs | Short directions with at most one pair | In the 60-direction subcases |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 1,695 | 9 | 13 | 39 | 47 |
| 8 | 53,899 | 21 | 21 | 31 | 39 |
| 7 | 1,045,331 | 48 | 31 | 21 | 29 |
| 6 | 6,107,211 | 81 | 31 | 21 | 29 |
| ≤5 | — | — | ≤31 | 21 | 29 |

The last row is elementary: at most 31 nonzero directions lie in the affine difference span. In that row the bound actually counts **zero-pair** directions. The other rows use the previous 52-direction minimum from the even spectral code, or the sharper 60 in the deficient-line and spectral-XOR subcases. The census was independently checked on 4,000 actual point sets by directly counting their XOR pair differences, rather than using a relation code.

```bash
g++ -std=c++20 -O3 rank-eight-d160-w13-relation-multisets.cpp -o /tmp/w13-pair
for r in 9 8 7 6; do /tmp/w13-pair "$((12-r))" >"w13-rank${r}-pair-profile-1122.log"; done
python3 rank-eight-d160-w13-rank-pair-controls.py
```
