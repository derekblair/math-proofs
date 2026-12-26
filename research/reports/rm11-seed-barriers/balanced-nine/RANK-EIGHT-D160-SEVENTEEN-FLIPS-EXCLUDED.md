# Seventeen flips are impossible at half-distance 160

This excludes the 17-flip branch in both remaining rank-eight residue profiles of [Lou–Xu–Wang's balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4). It is an exact computational result, not Lean-verified. The overall half-distance cap remains 160.

The [short-direction reduction](RANK-EIGHT-D160-SEVENTEEN-FLIP-SHORT-DIRECTIONS.md) shows that a hypothetical support with 23 points must have a side of size six or eight. The [size-six replay](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE6-CLOSED.md) excludes the former. The earlier eight-site checks exclude [the low counts](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md), [ranks at most four](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-RANK.md), [full rank and ten corrections](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-FULL-AND-TEN.md), [rank five](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-RANK5-CLOSED.md), [higher weights](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-RANK6-WEIGHTS.md), [weight 58](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-WEIGHT58.md), and [sixteen corrections](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-SIXTEEN.md). Thus only rank six, centered weights 76 or 82, and 12 or 14 local corrections remain.

## Fourteen local corrections

The published pair caps give (p\le2) at weight 76 and (p\le1) at weight 82. The opposite side has 15 sites, count (3-p), and centered weight (145-3p-w) for small centered weight (w). It has full affine rank by the low-correction lemma. Exhaust the five opposite targets in the table below against 1,788,661 unsigned shapes and 228,948,608 signings. For two or three opposite corrections use the exact support XOR; at three corrections there are no collapsed pairs and thus all signs are fixed. At one correction use the singleton XOR and allow either sign at a paired center. Each scalar phase is rebuilt before testing its polar rank and signed pins.

Mark the opposite centered zeros and its unpaired correction sites. The [opposite geometry argument](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-SIXTEEN.md) makes these fit the small centered support, except for at most (p) marked positions. For each period line project the marks to the quotient. An occupied quotient point can be missing from the small support by paying the number, one or two, of its marked preimages. Complete to the small support size and check its exact absolute character-sum histogram. Completions requiring more than three added quotient sites are conservatively retained, not rejected. There are no geometry passes.

| Opposite corrections | Opposite weight | Shape candidates | Scalar | Rank six | Pins | Geometry passes |
|---:|---:|---:|---:|---:|---:|---:|
|1|63|0|0|0|0|0|
|2|60|1187|912|912|0|0|
|2|66|26246|118076|70506|8316|0|
|3|63|12412|86973|55297|0|0|
|3|69|316933|2497006|1395559|448946|0|

All 356,778 prefiltered keys matched the exact replay in order.

## Twelve local corrections

Here (p\le3) for both weights. Use the [two-fiber curvature and affine difference cuts](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-WEIGHT58.md) on the two normalized signed forms at each weight, retaining every allowed phase flag. The two coset slots are represented by successive bits in a canonical occupancy mask, and the projected and lifted spectra are cached only for the current placement. The sharded driver checks reconstructed spectra against a fresh signed Walsh transform at regular intervals. At weight 82 and zero occupied paired corrections, separate projections by the counts (0,1,2) at the first three deterministic unpaired cosets. Every projection has exactly one such prefix. All 54 keyed shards, 27 per shape, completed.

| Centered weight | Occupied paired groups | Projected | Scalar | Rank six | Pins | Opposite mean checks |
|---:|---|---:|---:|---:|---:|---:|
|76|0 through 3|1134762|6855690|5623260|104704|275968|
|82|0, sharded|2450280|15375358|12886360|500418|993924|
|82|1 through 3|5189680|26254840|22305876|450960|260040|

Every opposite mean check fails.

## Exact code contradiction

Every nonconstant direction now has shorter side in ({7,9,10,11}). The 23 sites span affine dimension eight, so evaluating all affine forms gives a binary dimension-nine code, with complementary weight pairs. The exact second moment gives
[
 a+b+c+d=255,qquad81a+25b+9c+d=5359.
]
As in the [distance-162 length-23 code calculation](RANK-EIGHT-D162-FOURTEEN-FLIPS-EXCLUDED.md), these leave 2,751 candidates. The nonnegative integral dual coefficient checks at degrees 4, 6, 20 and 22 leave 174, 45, 35 and zero, respectively. Thus the seventeen-flip case cannot occur.

## Replay

From `exploratory/`:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w17-opp-target-shapes.cpp -o /tmp/rm9-opp
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r6-k14-opp-geometry.cpp -o /tmp/rm9-k14
printf '%s\n' '3 69 0' '2 66 1' '1 63 2' '3 63 0' '2 60 1' > /tmp/rm9-k14-caps
cut -d' ' -f1,2 /tmp/rm9-k14-caps > /tmp/rm9-k14-targets
/tmp/rm9-opp 7 3 /tmp/rm9-k14-targets | /tmp/rm9-k14 7 /tmp/rm9-k14-caps

g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r6-means-hull.cpp -o /tmp/rm9-r6-hull
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r6-means-hull-shard.cpp -o /tmp/rm9-r6-shard
for j in {0..3}; do
  R6_MAXP=3 /tmp/rm9-r6-hull 12 "$j" 4 76 -1 0 48
  R6_MAXP=3 /tmp/rm9-r6-hull 12 "$j" 5 76 -1 1 31
done
for e in 2 3; do
  for j in 1 2 3; do R6_MAXP=3 /tmp/rm9-r6-hull 12 "$j" "$e" 82 1; done
  for a in {0..2}; do for b in {0..2}; do for c in {0..2}; do
    R6_MAXP=3 R6_PREFIX="$a$b$c" /tmp/rm9-r6-shard 12 0 "$e" 82 1
  done; done; done
done
python3 rank-eight-d162-fourteen-flip-code-moments.py
```
