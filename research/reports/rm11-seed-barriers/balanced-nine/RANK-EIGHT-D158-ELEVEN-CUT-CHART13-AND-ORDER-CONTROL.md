# Chart 13 exclusion and a negative optimization result

All eight left-XOR residues of chart 13 (weight 91, eleven signed local
corrections) have complete terminal records. The ordered budget-compatible
pair counter sums to 557,768,984,203. Zero pairs pass the scalar palette
test, so none reach a physical mean check. Replay using the prior
suffix-XOR workspace with:

```sh
bash run-sharded.sh 13 11 91 8
python3 audit-shards.py 13 11 8
```

This leaves 13 of 167 exact exclusions in the rank-eight, 31-point,
minimum-eleven branch (2 at ten corrections, 6 at eleven, 5 at twelve).
It is not an end-to-end Lean result or a solution to Lou–Xu–Wang Open
Problem 1.

## Why not lead with inside points?

Ordering nonzero template points before zeros means the left half must
consist solely of nonzero entries whenever the total outside budget
leaves at least one left-half's worth of inside entries. The variant
changes the ordering consistently for the stabilizer, the ordered split
and the suffix reachability cutoff. The retained physical orbit sets
agree in two complete controls, with one and 30 canonical pin keys,
respectively. A small abstract exhaustive control also compared the
orbit sets in 120 trials across 20,266 admissible tuples.

The alternative is slower on both measured controls despite fewer left
combinations: chart 38 k9 took 31.5s instead of 17.9s, and chart 1 k11
took 116.9s instead of 99.0s. These are illustrative single-machine
observations, not general complexity claims. Keep the numeric order
for production replay. The alternative and its controls are retained
for reviewers and to avoid repeating the same experiment.

```sh
g++ -O3 -std=c++20 m31-inside-first.cpp -o bin/m31-inside-first
g++ -O3 -std=c++20 orbit-keys.cpp -o bin/orbit-keys
python3 inside-first-control.py
bash control-inside-first.sh 38 9 91 original
bash control-inside-first.sh 1 11 85
```
