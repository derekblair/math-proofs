# Zero-pair directions in the one-, three-, five-, and seven-flip branches

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not Lean verification. None of these four branches is closed here.

The [short-side restrictions](RANK-EIGHT-D160-NINE-FLIP-SHORT-DIRECTIONS.md) rule out sizes up to eight for T≤7. At size nine, counts through six fail the local necessary conditions from the [nine-site shape analysis](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-LOW-COUNTS.md). For T=7 the only remaining local count is seven, with all corrections on that side and p=0. The [nine-flip replay](RANK-EIGHT-D160-NINE-FLIP-NINE-SITE-EXCLUDED.md) already had zero opposite correlation passes for this row at p=0, and lowering T increases the required correlation. No opposite mean test is transferred. This excludes nine sites for all four smaller totals.

At size ten, distinct sites have rank at least four. The deficient local rules allow no count below six and only even counts. For T=7, rank-four and rank-five cases fail the local six-count screen. Rank six at count six could have at most one pair, and the [rank-six size-ten replay](RANK-EIGHT-D160-NINE-FLIP-DEFICIENT-HULLS.md) has zero projected rows at that count, independent of T and the opposite side. Thus only full rank can survive for any of these totals. The full-rank signed local screen gives the following exhaustive cases at T=5 and 7; at local count k it permits up to min(k,T−k,⌊T/2⌋) pairs. Rerun the actual opposite means at each T.

| Total flips | Local count | Groups | Scalar | Rank six | Pins | Opposite checks |
|---:|---:|---:|---:|---:|---:|---:|
|5|2|3|18|12|0|0|
|5|3|5|0|0|0|0|
|5|4|7|1,822|228|0|0|
|5|5|10|2,524|240|72|72|
|7|2|3|18|12|0|0|
|7|3|5|0|0|0|0|
|7|4|7|3,405|594|0|0|
|7|5|10|7,605|1,484|72|216|
|7|6|13|176,696|47,120|5,186|10,164|
|7|7|11|174,408|29,778|2,139|2,139|

All opposite checks fail. For T≤3, the full-rank count-two and count-three local tests also transfer: no pins or scalar placements, respectively, and no need to transfer opposite means. At eleven sites with T=1 there are no full-rank counts zero and one by the earlier scalar screen, and deficient counts are impossible. The minimum smaller-side size is at least 11 for T=3,5,7 and 12 for T=1.

## A direct Parseval bound

For m=40−T occupied spectral sites, let A=m−2s₀ where s₀ is the lower bound on smaller-side size. For a desired short-side threshold h let B=m−2(h+1). If L nonzero directions have smaller side at most h, the exact second moment gives
`256*m-m*m <= L*A*A+(255-L)*B*B`.
Each pair of correction sites contributes to just one nonzero direction. Hence at most binom(T,2) of these short directions can have any collapsed pair. Substitution gives:

| Total flips | Short side range | At least this many short directions | At least this many with zero pairs |
|---:|:---|---:|---:|
|7|11–14|46|25|
|5|11–15|34|24|
|3|11–16|27|24|
|1|12–17|29|29|

The open work is to exclude or realize those remaining unpaired sides.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-few-flip-full-short-phase.cpp -o /tmp/rm9-few
for t in 5 7; do
  python3 rank-eight-d160-basis-only-relation-bank.py 10 7 |
  W9_TOTAL="$t" python3 rank-eight-d160-few-flip-full-short-screen.py 10 7 |
  awk -v t="$t" '{p=t-$4;if(p>int(t/2))p=int(t/2);if(p>$4)p=$4;print $4,$6,$7,$8,$9,p}' |
  sort -u | while read -r k x y a b p; do /tmp/rm9-few "$t" "$k" "$x" "$y" "$a" "$b" "$p"; done
done
```

## Stronger exact affine weight counts at five and seven flips

The [paired MacWilliams replay](exploratory/rank-eight-d160-short-shelf-counts.cpp) for the known minimum side size eleven leaves 30,579 admissible integer weight enumerators at length 33 and 489,544 at length 35. At seven flips every enumerator has at least 28 directions of size 11–13, leaving at least seven with no collapsed pair. At five flips every enumerator has at least 30 directions of size 11–14, leaving at least twenty with no collapsed pair. This improves the selected size ranges by one.

At five flips these selected sides have full affine rank because the deficient-rank palette requires at least six corrections. At seven flips the global character bound is 11, so sizes 12 and 13 are full-rank: an annihilating direction for their span would already exceed 11 on that side. A deficient eleven-site side must have zero imbalance on its opposite 22 sites in every nontrivial quotient character. Its quotient size is therefore a power of two dividing 22, so its rank is at least six. Rank six would need exactly six local corrections; the [local rank-six replay](RANK-EIGHT-D160-NINE-FLIP-DEFICIENT-HULLS.md) has zero rank-six phases at that count, before any opposite constraint. Hence all selected sides at seven flips are full-rank too.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-short-shelf-counts.cpp -o /tmp/rm9-shelf
/tmp/rm9-shelf 33 11 13
/tmp/rm9-shelf 35 11 14
```
