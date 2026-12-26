# Thirteen flips at half-distance 160 force a short direction with few pairs

This is a structural reduction in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not an exclusion of thirteen flips or a Lean proof.

There are 27 spectral sites when the total flip count is 13. The rank-eight reduction gives their full affine span. Side sizes at most five already fail the local palette and pin conditions for all the relevant counts. Size six could only use 12 corrections on the rank-five weight-84 template: the 14- and 16-count cases exceed the total flip count, and the earlier paired local replay excludes 12 corrections with at most one occupied pair. Size seven could only use the rank-six template with 12 corrections. Its [15-flip replay](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE7-AND-ELEVEN.md) has no correlation passes for any occupied-pair count, even at the old, weaker threshold. Decreasing the total flips from 15 to 13 preserves this local test and raises the required correlation by four, so size seven remains impossible. No opposite mean test is transferred to the new opposite size.

For each nonzero direction let s be the smaller of its two spectral-side sizes. Let a_s count these directions. The binary affine evaluation code has dimension nine; for each direction it contributes a complementary pair of weights s and n−s, as well as the two constant words. Distinct spectral sites give the exact second-moment identities
```
sum a_s = 255
sum (n−2s)^2 a_s = 256n−n².
```
Enumerate the nonnegative integer solutions. The Krawtchouk transform at index j must be a nonnegative multiple of 512 before division by 512, because it is the unnormalized dual weight count. Odd indices cancel under complement symmetry. This gives the following necessary bounds; the minimizing rows are not asserted to be realized codes.

| Total flips | n | Allowed smaller sizes | Counted directions | Minimum |
|---:|---:|:---|:---|---:|
| 13 | 27 | 8–13 | sizes 8, 9, 10 | 18 |
| 13 | 27 | 9–13 (no size 8) | sizes 9, 10 | 48 |
| 13 | 27 | 10–13 (no size 8 or 9) | size 10 | 48 |
| 15 | 25 | 8–12 | sizes 8, 9 | 21 |
| 15 | 25 | 9–12 (no size 8) | size 9 | 31 |

Now let p_d count unordered original flip pairs collapsing under the projection for direction d. Their total over all nonzero directions is exactly binom(w,2): each pair contributes once, to its difference. In the 13-flip branch there are at least three directions of size 8, 9, or 10 with p_d≤4, because only floor(78/5)=15 directions can have p_d≥5. If size eight is absent, there are at least nine directions of size 9 or 10 with p_d≤1; only floor(78/2)=39 can have p_d≥2. An occupied paired position uses a collapsed pair, so the latter case needs only zero or one local paired position. Similarly in the 15-flip branch there are at least four size-eight-or-nine directions with p_d≤5, or at least five size-nine directions with p_d≤3 if no size-eight direction exists.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-short-shelf-counts.cpp -o /tmp/rm9-short-shelf
/tmp/rm9-short-shelf 27 8 10
/tmp/rm9-short-shelf 27 9 10
/tmp/rm9-short-shelf 27 10 10
/tmp/rm9-short-shelf 25 8 9
/tmp/rm9-short-shelf 25 9 9
```

The half-distance cap remains 160. The thirteen-flip branch still needs local and opposite-side exclusions on the short directions above.
