# Seventeen flips at half-distance 160: rank-five size-six sides excluded

This is a partial exact-computation result on [Lou–Xu–Wang, Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). Under the split from [the short-direction reduction](RANK-EIGHT-D160-SEVENTEEN-FLIP-SHORT-DIRECTIONS.md), the last two size-six, rank-five possibilities (centered weight 84 and local corrections 14 or 16) cannot occur. This does not close size eight, change the global distance bound, or settle the open problem. There is no Lean verification.

## Exact reduction

The six signed basis sites can be put at (0,e_1,ldots,e_5) with every sign positive; the centered inverse ternary row then repeats on four-site cosets. Write a quotient row as counts of unpaired sites with their prescribed sign and paired sites with their two possible signs. The projection checker enumerates such counts, enforcing the palette with the changed phase on the 32 quotient frequencies and the quotient projection of the spatial XOR condition. No more than (17-k) occupied paired sites are possible.

The affine permutations of the six spectral basis sites act on the quotient counts by the dual linear map and the affine translation character. This permutes the unpaired counts with their prescribed signs and swaps signed paired counts when the character is negative. Every transformed key is checked to lie in the original shelf. With each permutation acting trivially in the two complementary coordinates on the linear part, the action also lifts to signed spatial configurations; this is a change of coordinates and input translation in the split Walsh row.

For each signed representative, the lift checker places disjoint signed subsets on the four sites of each occupied coset. By a shear given by an affine function of the five quotient coordinates, an occupied position can be put at period coordinate zero in each successive affinely independent occupied coset. The remaining DFS uses only exact necessary constraints: zero period-coordinate XOR and (|T|\in\{2,6\}) at the other 96 frequencies, where the centered term is zero. At each leaf the palette determines the phase uniquely. Check its algebraic degree, rank-six polar form and signed Walsh pins. An unpaired correction pinned at a zero of this phase's Walsh row reduces the remaining unpaired capacity by one.

For (p) total paired directions, the opposite mean capacity lower bound is (72-2(17+128+17-84+3(17-k))/3+4p), using the same radical-mean accounting as the rank-three replay. The only lifts reaching it have (k=16) and one occupied paired site. Here (p=1), the opposite side uses no corrections, and there are no remaining paired special sites. The exact opposite-slice DFS chooses the required number of ordinary losses, allowing no losses that would require an opposite correction. For each complementary phase radical pair it checks the six allowed mean values and the aggregate occupancy interval for the opposite 17 sites. No assignment survives this necessary relaxation.

| Local corrections | Occupied paired sites | Projected rows | Representatives | Scalar lifts | Rank six | Pins | Capacity | Opposite means |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|14|0|7965|25|16403|12947|144|0|0|
|14|1|14205|34|31100|26060|132|0|0|
|14|2|8930|35|26028|20934|114|0|0|
|14|3|7512|25|11279|9725|0|0|0|
|16|0|55680|112|158748|132558|7296|0|0|
|16|1|171820|315|488782|407302|15220|108|0|

## Replay

Run from `exploratory/`. Do not define `NDEBUG`; the checkers validate input and output counts with assertions.

```bash
set -euo pipefail
g++ -std=c++20 -O3 rank-eight-d160-w17-size6-rank5-projection.cpp -o /tmp/rm9-project
g++ -std=c++20 -O3 rank-eight-d160-w17-r5-projection-orbits.cpp -o /tmp/rm9-orbits
g++ -std=c++20 -O3 rank-eight-d160-w17-size6-deficient-lifts.cpp -o /tmp/rm9-lift
while read -r k j rows; do
  /tmp/rm9-project "$k" "$j" | /tmp/rm9-orbits | /tmp/rm9-lift 5 "$k" "$rows"
done <<'CASES'
14 0 25
14 1 34
14 2 35
14 3 25
16 0 112
16 1 315
CASES
```

The rank-four size-six alternative and the size-eight direction still require a separate replay.
