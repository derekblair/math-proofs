# Fifteen corrections are ruled out on eight-site sides

This is a partial exact result for half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is neither a Lean proof nor a change to the overall cap.

With 15 total flips and 15 corrections on this side, no pair collapses and the opposite side has zero corrections and 17 occupied sites. Odd local count forces full affine rank. Normalize the eight sites to the positive affine simplex. Its eight peak frequencies are interchangeable by permuting the simplex points, with the accompanying sign character and affine map on the spatial row. At the minimum peak the negative count is four or six, and a minimum of six forces all eight counts to be six. The local search chooses the negative positions in a coordinate-permutation bank, then solves all 128 exact cardinality cuts for the remaining positive positions. It tests the support XOR, quadratic rank, signed pins and the opposite correlation and radical means.

| Minimum negatives at the peaks | Exact groups | Scalar placements | Rank-six phases | Signed pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|6|4|0|0|0|0|
|4|13|64,723,482|53,970,400|8,851,785|33,420|

At minimum six, four residues partition all 1,075 negative keys. At minimum four there are 6,084 keys; use residue 0 modulo 4 and the twelve residues modulo 16 not divisible by four. These keys cover the bank exactly. The efficient second solver keeps the same exact cuts and obtains the phase modulo 16; it uses the support XOR to evaluate its quadratic matrix from spatial outer products, as in the [thirteen-flip replay](RANK-EIGHT-D160-THIRTEEN-FLIP-SIZE8-FULL-RANK.md). Two older control cases give identical counts after the optimization.

At fifteen total flips the only remaining eight-site cases have full affine rank and thirteen local corrections. Nine-site directions need at least ten local corrections. The 15-flip branch remains open.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-peak-csp.cpp -o /tmp/rm9-15-csp
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-peak-phase.cpp -o /tmp/rm9-15-phase
for i in {0..3}; do R7_COUNT=4 R7_INDEX="$i" /tmp/rm9-15-csp 15 0 6; done
R7_COUNT=4 R7_INDEX=0 /tmp/rm9-15-csp 15 0 4
for i in {0..15}; do
  if (( i % 4 != 0 )); then R7_COUNT=16 R7_INDEX="$i" /tmp/rm9-15-phase 15 0 4; fi
done
```
