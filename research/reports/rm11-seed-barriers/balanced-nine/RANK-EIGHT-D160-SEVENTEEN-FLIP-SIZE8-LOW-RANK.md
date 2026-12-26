# Eight-site sides of affine rank at most four are excluded

This is a partial exact result on [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4) in the half-distance-160, 17-flip case. It does not close that case and is not Lean-verified.

The [signed palette and moment screen](RANK-EIGHT-D160-SEVENTEEN-FLIP-SHORT-DIRECTIONS.md) allows only rank three, centered weight 16, and rank four, centered weight 40, each with 14 or 16 local corrections.

For the weight-16 case, let (k) be the local count and (p) the total number of collapsed pairs. Then the opposite side has centered weight (b=129-3p) and count (k'=17-p-k). The same correlation inequality used in the [eight-site replay](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md), applied from the other side, requires
[
 U_o ge 2k'+2(b-96)/3+4p=56-2k.
]
But the opposite row has only (128-b=3p-1) centered zeros and (ple17-k). The upper bound is smaller than the requirement at both counts.

For rank four and centered weight 40, normalize the signed affine basis to positive coefficients. The ten normalized shapes of this weight form one signed affine orbit, represented by extra spectral sites (3,5,9), all positive. The projected correction counts are computed on 16 quotient points with eight slots per coset. Each quotient row records unsigned occupancy at prescribed-sign centers and the two signed occupancies at centered-zero cosets. Apply the exact reference-phase palette and the projected XOR. The 384 affine spectral symmetries act on each such shelf through the signed dual spatial maps, and each transformed key is verified to be in the shelf.

For the lifted replay, impose affine-shear anchors, one period-linear subset orbit, and the exact period-coordinate XOR. Enforce the remaining 112 frequency palettes, including the necessary affine differences of a quadratic phase in the period coordinates. At each leaf reconstruct the phase and check algebraic degree, rank and signed pins.

| Local count | Occupied paired | Projections | Orbits | Scalar lifts | Rank six | Pins |
|---:|---:|---:|---:|---:|---:|---:|
|14|0|6|1|4240|1656|0|
|14|1|30|3|46460|20670|0|
|14|2|321|14|243264|111366|0|
|14|3|1566|26|319381|154905|0|
|16|0|5|2|84329|37535|0|
|16|1|30|3|180180|81108|0|

## Replay

Run from `exploratory/` with assertions enabled.
```bash
set -euo pipefail
python3 rank-eight-d160-w17-size8-lowrank-shape-orbits.py 4 40
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-lowrank-projection.cpp -o /tmp/rm9-low-project
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r4w40-lifts.cpp -o /tmp/rm9-low-lift
while read -r k j rows; do
  /tmp/rm9-low-project 4 "$k" "$j" 0 3 5 9 1 1 1 |
    python3 rank-eight-d160-w17-size8-lowrank-projection-orbits.py 4 3 5 9 1 1 1 |
    /tmp/rm9-low-lift "$k" "$rows"
done <<'ROWS'
14 0 1
14 1 3
14 2 14
14 3 26
16 0 2
16 1 3
ROWS
```
