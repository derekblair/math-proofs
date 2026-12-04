# Thirteen-flip nine-site directions require eleven corrections

In the thirteen-flip branch at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), consider a nine-site direction with at most one collapsed pair. Fewer than ten corrections were already excluded. The [deficient-rank replay](RANK-EIGHT-D160-NINE-SITE-TEN-DEFICIENT.md) removes all deficient ten-correction cases. This exact partial result removes the full-rank ones as well; it is not Lean-verified.

At ten corrections the [signed affine screen](RANK-EIGHT-D160-THIRTEEN-FLIP-NINE-TEN-SHAPES.md) leaves centered weights 84, 90 and 72, with negative extra masks 3, 15 and 63 on the positive affine basis. For weight 84, the peak permits zero or two positive correction terms. With zero, partition on the occupancy of the first four deterministic negative candidates. With two, fix their unordered coordinate-pattern orbit under the permutations preserving the signed template and peak, then partition the ordered list of orbit representatives into sixteen residues. The other weights use the unsharded exact cut search. The opposite side has 18 occupied spectral sites.

| Centered weight or subcase | Groups | Scalar | Rank six | Signed pins | Opposite means rejected |
|:---|---:|---:|---:|---:|---:|
|84, positive count 0|16|8,804,640|7,505,760|634,080|170,640|
|84, positive count 2|16|14,454,924|12,181,336|439,700|56,100|
|90|1|4,539,240|3,747,384|231,120|0|
|72|1|0|0|0|0|

No opposite test survives. The thirteen-flip branch now requires a nine-site direction with at least eleven corrections or a ten-site direction with at least nine, with at most one collapsed pair. This does not change the distance cap.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-shards.cpp -o /tmp/rm9-shards
for i in {0..15}; do
  R7_POS_QTY=0 R7_NPRE=4 R7_BPRE="$i" /tmp/rm9-shards 13 10 3 -1 -1 0 1
  R7_POS_QTY=2 R7_POS_TOTAL=16 R7_POS_INDEX="$i" /tmp/rm9-shards 13 10 3 -1 -1 0 1
done
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-cuts.cpp -o /tmp/rm9-cuts
for e in 15 63; do /tmp/rm9-cuts 13 10 "$e" -1 -1 0 1; done
```
