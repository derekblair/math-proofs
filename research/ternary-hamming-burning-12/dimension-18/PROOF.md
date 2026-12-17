# The burning number of H(18,3) is 14

This settles the dimension-18 case for ternary Hamming graphs, listed as open in [HB13 of the Hamming burning results](https://ideosphere.ai/papers/hamming-burn). The argument concerns this single dimension. It is an exact finite computation with source and replay, not yet Lean-verified.

For an undirected graph, the burning number is the least number b for which balls with radii b−1, b−2, …, 0, one of each radius, cover the vertex set. The ball-cover definition agrees with the usual burning process: ignitions can be skipped or replaced if a scheduled center is already reached, because a ball centered there would be contained in an earlier ball by the triangle inequality.

## Upper bound

Start at the constant words of symbols 0, 1, and 2 in the first three rounds. At round 14 their radii are 13, 12, and 11. A word missed by all three balls would have at most 4 zeros, 5 ones, and 6 twos, totaling at most 15 instead of 18. Remaining ignitions are not needed for this cover.

## Lower bound

Suppose radii 12 through 0 cover. At each coordinate, permute the symbols to make the first three centers one of 000, 001, 010, 011, or 012. Permute coordinates to group the five types. Every possible first triple is represented by one of the 7,315 weak compositions of 18 into five parts.

The words remaining after radii 12, 11, and 10 have match counts at most 5, 6, and 7 with their respective centers. Propagate these three counts coordinate by coordinate, dropping states that exceed any cap. This is safe because each increment is nonnegative. The total volume of radii 9 through 0 is 65,985,902, so only the 1,443 profiles at or below that volume need further examination.

For each surviving triple, compute separately the maximum number of its remainder covered by a radius-9 ball and by a radius-8 ball.

1. On each of the four non-distinct coordinate types, a proposed new center is described by the multiplicities of its three symbols. Positions of equal triple type are interchangeable. On type 000, the unused two symbols can be swapped independently, so at most one appears in the new center's normalized profile.
2. For these four blocks, an exact four-counter DP retains the first-three match caps and records the proposed center's matches. On the all-distinct block, for each fixed histogram of proposed center symbols and for each histogram of the tested word's symbols, enumerate their 3-by-3 contingency tables. Multiply the row multinomials, and count the diagonal as matches. For each proposed-center histogram, sum the relevant contingency counts against the DP, then maximize over that histogram. A single histogram is used for the entire sum.
3. Use thresholds 9 and 10 for the two new centers. Subtract their separate maxima from the original remainder. This lower bounds what is still missed regardless of where or how the two balls overlap.

The loop covers 1,739,460 four-block histogram shapes over the 1,443 profiles. Its smallest remaining lower bound is 11,653,056. The total volume of radii 7 through 0 is only 7,504,604, so no cover exists.

## Replay

On a machine with a C++17 compiler and Python 3:

```sh
g++ -std=c++17 -O3 -Wall -Wextra prove18.cpp -o prove18
./prove18 > replay.out
diff -u REPLAY.log replay.out
python3 h18_three.py > three.out
diff -u H18-THREE.log three.out
python3 audit18.py
```

The independent Python code enumerates all triple profiles with a dictionary DP. Its entire set of 1,443 surviving residues agrees, and a separately written Python contingency calculation reproduces both exact maxima in the full-distinct case, where the final bound is attained. C++ separately checks that each contingency histogram distribution sums to the multinomial before using it. There is no Lean claim for dimension 18.
