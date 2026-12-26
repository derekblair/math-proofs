# Nine-site directions need at least ten corrections with fifteen total flips

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not a Lean proof.

The [signed affine relation census](RANK-EIGHT-D160-FIFTEEN-FLIP-RELATION-ORBIT-SCREEN.md) leaves two full-rank templates at nine corrections: the positive affine basis plus positive extra mask 3 or 15. Rank at most six is deficient and cannot have an odd local correction count. The templates have centered weight 87 and 81 respectively. Normalize the first template at peak 124, where all nine correction terms are negative. In the second, at peak 112 exactly one correction term is positive. The coordinate group preserving the extra mask and chosen peak gives the 12 possible representatives for this term. The exact tests take all other correction positions, enforce scalar sign counts and the support XOR, then verify polar rank, signed pins and opposite means with 16 occupied spectral sites.

| Centered weight | Search groups | Scalar | Rank six | Signed pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|81|12|10,448,328|9,044,592|168,744|262,608|
|87|1|2,652,480|2,203,200|133,920|116,640|

No opposite mean check survives. Together with the [eight-correction exclusion](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-EIGHT.md), a nine-site direction now needs at least ten local corrections. The 15-flip branch remains open.

```bash
cd exploratory
python3 rank-eight-d160-w15-size9-signed-relation-orbits.py 7 9
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r7-energy.cpp -o /tmp/rm9-fifteen-nine
/tmp/rm9-fifteen-nine 9 2 1 6
for x in 0 1 3 16 17 19 48 55 63 112 119 127; do
  R7_POS="$x" /tmp/rm9-fifteen-nine 9 4 1 6
done
```
