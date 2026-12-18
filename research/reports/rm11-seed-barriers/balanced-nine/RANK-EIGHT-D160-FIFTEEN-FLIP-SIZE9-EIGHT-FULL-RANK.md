# Eight corrections on full-rank nine-site sides are excluded

This is an exact partial result for half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not Lean-verified and does not change the overall distance bound.

With 15 total flips, a nine-site direction leaves 16 sites on the opposite side. At eight local corrections, the signed affine relation screen gives only two full-rank shapes: an all-positive affine basis with its extra point negative at mask 3 or 15. Their centered weights are 84 and 90. Weight 90 has no scalar row. For weight 84, after translating the peak to the origin, exactly one correction has positive sign at the peak. The coordinate permutations that preserve the extra mask 3 and the original peak 124 preserve the signed template; sort the coordinates of that single positive point within each of the two classes. This leaves 12 disjoint representatives. Do not apply this first-point rule to several positive corrections.

Apply the degree-two phase test, polar rank six, signed pins, and opposite radical means with 16 occupied spectral sites. The exact replays give 3,980,340 scalar rows, 3,723,570 rank-six phases, and 28,008 signed pins. For total collapsed-pair counts 0, 1, and 2, the opposite means reject all 23,040, 26,712, and 1,944 checks respectively; larger counts fail the correlation budget.

The accelerated replay imposes one more necessary condition. For an opposite normalized value t in {6,-2,-10,-18}, write I=1 for t=-2 or -10 and zero otherwise. Then t²=36−32I+96h with h=0,0,1,3 in palette order. Hence the energy is 4096+96 sum(h), and Parseval also gives 128(w'+3k'+6j'), where w' is opposite centered weight, k' its correction count, and j' its occupied paired corrections. For each radical-pair mean in increasing order, the attainable contribution to sum(h) is bounded by [6,4,2,1,0,0,0] and [6,4,3,3,1,0,0]; these are obtained by enumerating the 16 ordered palette pairs. Propagate these bounds along with the occupied-site counts. A separate replay without this energy condition has the same totals and zero survivors.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r7-means-peak-orbit.cpp -o /tmp/rm9-nine-orbit
/tmp/rm9-nine-orbit 8 2 -1 7
/tmp/rm9-nine-orbit 8 4 -1 7
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r7-k8-energy.cpp -o /tmp/rm9-nine-energy
for x in 0 1 3 4 5 12 13 31 63 124 125 127; do
  R7_POS="$x" /tmp/rm9-nine-energy 8 2 -1 7
done
```

The rank-six nine-site cases are separate; this does not finish the eight-correction count or eliminate the 15-flip branch.
