# Weight 90 is excluded at fourteen corrections in the fifteen-flip search

This is an exact partial result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not a Lean proof.

The [one-pair reduction](RANK-EIGHT-D160-FIFTEEN-FLIP-ONE-PAIR-DIRECTIONS.md) leaves full-rank nine-site directions with at most one collapsed pair. At count fourteen, the negative-extra mask 15 has centered weight 90. The [radical capacity bound](RANK-EIGHT-D160-NINE-SITE-RADICAL-CAPACITY.md) gives maximum opposite correlation 24; one pair would require 28, so p=0. The overlap limit at p=0 still requires 24.

There are nine radical/half choices before coordinate symmetry. Permutations within classes preserving extra mask 15 and the fixed peak give four representatives, written as (radical mask, opposite half): (48,0), (112,0), (113,0), and (127,1). The verifier chooses positive corrections up to the subgroup also preserving that radical. It checks the exact maximum number of corrections allowed in the opposite half, the required XOR in that half, and all scalar cardinality cuts. In the tight split it is enough to choose at most two negative corrections in the opposite half and require their appropriate XOR before searching the rest. All four representatives have no scalar row after these restrictions.

The two other count-fourteen templates, of centered weights 84 and 72, are separate and remain open here.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-fixed-half.cpp -o /tmp/rm9-fixed-half
python3 rank-eight-d160-w15-fixed-halves.py |
  awk '$1==14' | while read -r k e s p r h; do
    R7_RAD="$r" R7_H="$h" /tmp/rm9-fixed-half 15 "$k" "$e" -1 "$s" 0 "$p"
  done
```
