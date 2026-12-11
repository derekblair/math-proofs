# High opposite correlation forces the simplex radical

In the 15-flip case at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the remaining eight-site case has full affine rank and 13 corrections. This gives a structural restriction on that case, not a full exclusion or a Lean proof.

Normalize the eight signed sites to the positive affine simplex in seven coordinates. Its centered spatial inverse a vanishes exactly at weights 1, 4, and 7. Write C for the 13 correction locations. Their XOR is zero. For the quadratic phase q, let B be the matrix with all off-diagonal entries one and diagonal zero. The baseline palette bit has polar matrix B: take the odd negative-count parity representative at each frequency, form the scalar value, and test which residue modulo 16 it has. The 128 baseline bits have degree two with exactly those quadratic coefficients. The correction adds the matrix sum of xxᵀ for x in C, with zero diagonal, because the phase bit changes with the second binary digit of each negative count. This is the same modulo-16 calculation as in the [quadratic-phase replay](RANK-EIGHT-D160-THIRTEEN-FLIP-SIZE8-FULL-RANK.md).

Let r span the radical of the polar form of q. Multiplying the polar equation by r gives
```
B r = XOR {x in C : x·r = 1}.
```
Since C has zero XOR, the same identity holds in the even half. Take the half H supporting the opposite Walsh phase. Every correction in H is unpaired, since an occupied paired correction must lie in the small phase's own Walsh support. In particular no correction in H is a zero of a. The upper correlation budget is
```
U = |{x in H : a(x)=0}| - |C ∩ H|.
```

The number of zeros in the even and odd halves is determined by the weight of r. Counting a point by its number of selected coordinates in r and its complement gives:

| Weight of r | Even-half zeros | Odd-half zeros |
|---:|---:|---:|
|1 or 2|21|22|
|3 or 4|23|20|
|5 or 6|17|26|
|7|35|8|

If U≥22, weights 1 and 2 require an empty C∩H, which forces Br=0 and is impossible there. Weights 3 and 4 require the even half and at most one correction in H. If there is one, it must be Br, which has weight four and is a forbidden centered zero. Thus U≥22 forces radical weight at least five. If U≥25, weights 5 and 6 require the odd half and at most one correction there. That point would have to be Br, which is orthogonal to r because B is alternating. This is again impossible. Therefore U≥25 forces r to be the all-ones vector and H to be its even half.

For local count 13 and two collapsed pairs, the necessary correlation is 26. All occupied paired corrections therefore lie in the odd half of the simplex zeros and can occur only at the seven unit vectors or the all-ones vector. The XOR of the odd-weight correction locations is zero. These restrictions narrow the search before the full Walsh phase or opposite means are built.

## Zero or two occupied paired corrections are excluded

Let j count occupied paired corrections on the small side and p count all collapsed pairs. At local count 13 the total budget gives j≤p≤2.

For j=0, the existing exact packed replay covers all four shards at minimum peak count three, and the all-high exact replay covers minimum peak count five. Use the opposite 17-site means at every correlation-feasible p. For j=2, necessarily p=2. Use the radical restriction above before the cut search; at each sample of the remaining scalar rows the solver also checks the original 128 signed values. The rank and pin checks and the zero-correction opposite mean search are exact.

| j | Minimum peak count | Scalar rows in replay | Rank six | Signed pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|0|3|3,837,682|3,245,185|427,050|51,018|
|0|5|18,714|5,329|0|0|
|2|3|2,970|858|240|240|
|2|5|0|0|0|0|

A separate paired-first replay normalizes the pair of occupied paired sites to {1,2} or {1,127}, noting that all paired sites are odd zeros. There are three distinguishable signings in the first case and four in the second. It orders the remaining negative columns within axis groups preserving the fixed pair, then independently runs the exact cuts. Its fourteen groups leave 292 signed pins under this different normalization, and all 292 opposite mean checks fail.

Thus any remaining eight-site direction at fifteen total flips has local count 13 and exactly one occupied paired correction. Nine-site directions remain separate. This is not a Lean proof and the distance cap is unchanged.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-peak-packed-shards.cpp -o /tmp/rm9-13-packed
for i in {0..3}; do R7_COUNT=4 R7_INDEX="$i" /tmp/rm9-13-packed 13 0 3; done
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-peak-equal.cpp -o /tmp/rm9-13-high
/tmp/rm9-13-high 13 0 5
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-two-pair-radical.cpp -o /tmp/rm9-13-rad
for n in 3 5; do /tmp/rm9-13-rad 13 2 "$n"; done
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-two-pair-bank.cpp -o /tmp/rm9-13-bank
for n in 3 5; do for i in {0..6}; do R7_CASE="$i" /tmp/rm9-13-bank 13 2 "$n"; done; done
```
