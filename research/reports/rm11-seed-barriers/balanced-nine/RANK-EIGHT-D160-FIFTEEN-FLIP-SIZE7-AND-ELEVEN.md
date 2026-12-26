# Seven-site sides and eleven-correction eight-site sides are excluded

This is an exact partial result for the [15-flip branch](RANK-EIGHT-D160-FIFTEEN-FLIP-SHORT-DIRECTIONS.md) at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It does not lower the overall cap or settle the open problem. There is no Lean verification.

## Seven-site sides

The local phase and Parseval screen from the [short-direction analysis](RANK-EIGHT-D160-SEVENTEEN-FLIP-SHORT-DIRECTIONS.md) leaves rank six and the half-XOR mode at 12 or 14 local corrections, or rank five at 14 corrections. Odd counts cannot occur in a deficient seven-site hull. These local conditions are independent of the number of original flips outside this side.

For rank six, normalize the signed affine basis to seven positive coefficients; the small centered weight is 86. The opposite side has 18 spectral sites, count (15-p-k), and centered weight (143-3p-86). Its necessary correlation is (2k-8+4p). Use the two-fiber curvature replay and the signed pins, with the 15-flip parameters. The upper correlation never reaches the requirement:

| Local (k) | Occupied pairs | Projected | Scalar lifts | Rank six | Pins | Correlation passes |
|---:|---|---:|---:|---:|---:|---:|
|12|0 through 3|561256|3496101|3033860|13440|0|
|14|0|6453090|56819966|48907527|2195222|0|
|14|1|1640100|14960834|12671857|574459|0|

The (k=14,j=0) run uses all 27 prefixes of the first three unpaired quotient occupancies, exactly once.

At rank five the only surviving signed local shapes consist of a six-site positive basis and one extra point. The two weight-68 changed-phase shapes and two weight-92 changed-phase shapes have no projected placements at (j=0,1). The two weight-80 reference-phase shapes have 180 signed quotient orbits in total, giving 61,052 scalar lifts and 50,168 rank-six phases, none with all the signed pins. The tests use four-slot period lifts, affine-difference cuts and a period-linear representative on one coset.

## Eleven corrections on an eight-site side

This count forces full affine rank. In the eight-peak search from the [previous 15-flip replay](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-LOW-COUNTS.md), take the minimum negative count as the designated peak count and allow both possible values. At (k=11) the opposite centered row has weight (58-3p), and count (4-p). All ten groups, (j=0,\ldots,4) with both peak choices, give 3,097,764 scalar lifts, 2,658,885 rank-six phases, 54,335 signed pins and 9,745 opposite mean checks. None survives.

## Replay

From `exploratory/`, with assertions enabled:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w15-r6-means.cpp -o /tmp/rm9-w15-r6
for j in {0..3}; do R6_TOTAL=15 /tmp/rm9-w15-r6 12 "$j" 0 86 1; done
R6_TOTAL=15 /tmp/rm9-w15-r6 14 1 0 86 1
for a in {0..2}; do for b in {0..2}; do for c in {0..2}; do
  R6_TOTAL=15 R6_PREFIX="$a$b$c" /tmp/rm9-w15-r6 14 0 0 86 1
done; done; done

g++ -O3 -std=c++20 rank-eight-d160-w15-size7-r5-projection.cpp -o /tmp/rm9-w15-seven-proj
g++ -O3 -std=c++20 rank-eight-d160-w15-size7-r5-means.cpp -o /tmp/rm9-w15-seven-lift
while read -r w b x sig; do
  for j in 0 1; do
    /tmp/rm9-w15-seven-proj 5 14 "$j" "$b" "$x" "$sig" |
      python3 rank-eight-d160-w15-size7-r5-orbits.py 5 "$x" "$sig" > /tmp/rm9-w15-seven-rows
    /tmp/rm9-w15-seven-lift 14 "$w" "$b" "$(wc -l < /tmp/rm9-w15-seven-rows)" "$x" "$sig" < /tmp/rm9-w15-seven-rows
  done
done <<'ROWS'
80 0 3 -1
92 1 3 1
80 0 7 -1
92 1 7 1
68 1 15 1
68 1 31 1
ROWS
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-peak-means.cpp -o /tmp/rm9-w15-full
for j in {0..4}; do /tmp/rm9-w15-full 11 "$j"; done
```
