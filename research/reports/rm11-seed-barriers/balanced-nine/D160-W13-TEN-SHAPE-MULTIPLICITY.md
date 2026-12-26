# The remaining rank-seven to rank-nine cases require many cuts of two ten-site shapes

For the thirteen-correction half-distance-160 endpoint in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the following many ten-site cuts must be coloop-free and have at most one collapsed correction pair:

| Original correction affine rank | Minimum |
| --- | ---: |
| 7 | 15 |
| 8 | 21 |
| 9 | 29 |

Every such cut has unsigned affine-relation type (4,8,8) or (6,6,8), so each uses at least eight local corrections by the [exact low-count replay](RANK-EIGHT-D160-W13-HIGH-RANK-TEN-LOW-COUNTS.md). This newly brings rank seven into the two-shape reduction and strengthens the earlier five-cut bounds at both higher ranks. It does not exclude an entire correction rank or settle the endpoint, and is not yet verified in Lean.

Let c₉ and c₁₀ be the two cut counts, h the number of all correction-pair directions of multiplicity at least two, and ℓ the number of deficient nine-cut lines. The [ten-coloop graph](RANK-EIGHT-D160-W13-TEN-COLOOP-GRAPH.md) bounds the number of coloop-bearing ten-cuts by 10c₉−12ℓ. Also no more than h−c₉ ten-cuts are repeated, since every nine-cut is repeated. Thus
```
number of qualifying ten-cuts ≥ c₉ + c₁₀ − h − 10c₉ + 12ℓ.
```

The [no-nine exclusion](RANK-EIGHT-D160-W13-NO-NINE-EXCLUDED.md) forces c₉≥1. The new exclusions of [four](D160-W13-FOUR-NINE-CUTS-EXCLUDED.md) and [five](D160-W13-FIVE-NINE-CUTS-EXCLUDED.md) cuts combine with the previous rank-dependent bounds. At rank eight, a six-cut configuration would consist of two disjoint deficient lines. Each line is the set of three nonzero points of a two-dimensional subspace; disjointness means their spans have zero intersection. The six directions therefore have one normalized type, {1,2,3,4,8,12}. That type is among the 31 rank-four supports in the [six-cut spectral replay](RANK-SEVEN-D160-W13-AT-MOST-FIVE-NINE-CUTS.md). Its exclusion uses only the spectral fibers and their exact evaluations, so the correction-rank-seven label on that replay is not a restriction for this type. This leaves only c₉=1,2,3 at all three correction ranks. At rank seven the systematic census supplies upper bounds h≤31,25,21 for c₉=1,2,3. The [rank-eight census](RANK-EIGHT-D160-W13-TWO-TEN-SHAPES-AT-HIGH-RANK.md) gives 21,17,15 for c₉=1,2,3, and the [rank-nine census](RANK-EIGHT-D160-W13-NINE-THREE-PAIRS.md) gives 13,11,7 for c₉=1,2,3.

The general spectral floor c₉+c₁₀≥52 makes the displayed lower bound positive in every case, even with ℓ set to zero. Consequently there is at least one coloop-free ten-cut. This permits applying the previously checked anchored two-half census for the three coloop-free shapes. It rules out (4,6,10) when c₉<8 and improves the limits for c₁₀ to 65,58,63 when c₉=1,2,3, respectively. Substituting those into the lower bound gives, in the same case order:

- Rank seven: 25, 15, 15.
- Rank eight: 35, 23, 21.
- Rank nine: 43, 29, 29.

Here we use ℓ=0 for the lower bound. If c₉=3 has a deficient line, the corresponding bound is 12 higher. The exact input profile census and arithmetic checker accompany the four-cut bundle.
