# Twelve corrections are excluded on fifteen-flip eight-site sides

This is a partial exact result at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not Lean-verified and does not change the distance cap.

The [earlier rank-six weight screen](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE8-88-94-AND-SIZE9-SEVEN.md) and the [weight-82 replay](RANK-EIGHT-D160-FIFTEEN-FLIP-RELATION-ORBIT-SCREEN.md) leave only centered weight 76 at count 12. Its two normalized presentations are in the same signed affine class, with a single relation of length six and negative sign product. Take the positive basis and extra site 15 negative, and test its exact allowed flag, constant zero and vector 48.

There are at most three collapsed pairs. Use the two-fiber curvature and local signed pin checks. At zero occupied paired sites shard on the three possible multiplicities at each of the first two unpaired quotient cosets. These nine keys and the three groups with one through three occupied pairs cover the search exactly. Among 616,086 projected rows there are 3,686,551 scalar lifts, 3,027,312 rank-six phases and 55,136 signed pins. All 88,688 opposite mean checks fail.

The remaining eight-site counts are 13 and 15 at full affine rank, or 14 at rank six.

```bash
# Run from exploratory/, with assertions enabled.
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w15-r6-means.cpp -o /tmp/rm9-eight
for j in 1 2 3; do R6_TOTAL=15 /tmp/rm9-eight 12 "$j" 4 76 -1 0 48; done
for a in {0..2}; do for b in {0..2}; do
  R6_TOTAL=15 R6_PREFIX="$a$b" /tmp/rm9-eight 12 0 4 76 -1 0 48
done; done
```
