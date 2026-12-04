# Nine-site directions need at least nine corrections in the fifteen-flip branch

At half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), 15 total flips leave 25 sites across the two directions. A nine-site side consequently has 16 sites on its opposite side. This rules out eight corrections on the nine-site side, extending the lower bound of eight established earlier. It is a partial exact result, not a Lean proof or a change to the global distance cap.

The [signed affine relation screen](RANK-EIGHT-D160-FIFTEEN-FLIP-RELATION-ORBIT-SCREEN.md) gives no affine-rank-five templates at count eight; lower ranks have already failed the scalar conditions. The [full-rank replay](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-EIGHT-FULL-RANK.md) removes weights 84 and 90. Three rank-six templates remain. With j the number of paired corrections on the small side, the exact projected, scalar and rank-six counts below precede the signed-pin test.

| Centered weight | j | Projected | Scalar | Rank six | Signed pins |
|---:|:---|---:|---:|---:|---:|
| 66 | 0–7 | 0 | 0 | 0 | 0 |
| 78 | 0–7 | 13,293 | 21,841 | 16,957 | 0 |
| 72 | 1–7 | 616,154 | 1,186,843 | 904,188 | 0 |

For weight 72 and j=0, the active hull has the constant changed phase flag. The [eight-circuit and transverse-period argument](RANK-EIGHT-D164-NINE-FLIPS-EXCLUDED.md#deficient-rank-with-eight-corrections) is local to these eight corrections and this flag. They form an affine six-dimensional circuit and lie on the zero half of their own Walsh phase. The circuit span is transverse to the centered inverse's period, so projection is injective there. A shear in the period coordinate, preserving the centered inverse, puts all eight corrections in one slice. Hence the correction Walsh sums on the two frequency halves coincide; intersect the two local scalar predicates before selecting correction sites. Without quotient orbit compression this gives 25,920 scalar sets, of which 13,608 pass rank six and the signed pins, agreeing with the earlier local calculation.

For the all-positive template at masks 0, 1, 2, 4, 8, 16, 32, 15, and 51, enumerate its affine permutations explicitly. If the site map is t+L·x, in the six spatial coordinates its effect is Lᵀ together with the sign character of t. The verifier checks this transformation pointwise on the centered inverse. The 1,296 invertible affine maps are extended to fix the period coordinate. They identify correction sets together with their prescribed signs and preserve the whole two-sided Walsh, rank and correlation problem. The replay visits 25 projected orbit representatives; 14 pass rank and pins. The other 13,594 signed-pin rows need not be revisited.

The opposite Walsh support contains all eight small corrections and 28 centered zeros. Thus the correlation upper bound is 20, and the required value is 4p for p total collapsed pairs. It suffices to use 0≤p≤5. Test the 14 signed pins at each of these six pair budgets with 16 opposite occupied spectral sites. The fractional-looking mean constraints involve only integers: they use the opposite palette, the modular Fourier condition for blanks and the energy identity in the full-rank replay. All 84 tests fail. The 15-flip branch is still open at counts nine and above on nine-site sides, and in the remaining eight-site cases.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r6-means.cpp -o /tmp/rm9-def-nine
for j in {0..7}; do
  R6_TOTAL=15 /tmp/rm9-def-nine 8 "$j" 3 60 66 -1 1
  R6_TOTAL=15 /tmp/rm9-def-nine 8 "$j" 3 12 78 -1 -1
done
for j in {1..7}; do R6_TOTAL=15 /tmp/rm9-def-nine 8 "$j" 15 51 72 1 1 1 0; done
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r6-k8-circuit-orbits.cpp -o /tmp/rm9-def-nine-circuit
R6_TOTAL=15 R6_MAXP=5 /tmp/rm9-def-nine-circuit 8 0 15 51 72 1 1 1 0
```
