# Eleven flips force a nine-, ten-, or eleven-site side with few pairs

This is a partial exact result for half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not Lean-verified and does not decide the 11-flip branch.

There are 29 spectral sites at 11 flips. Side sizes through seven are already impossible. For sizes six and seven the local small-hull rules require at least 12 corrections; sizes through five fail before any opposite-side test. At size eight a deficient side has even local count, so the only previously admissible candidates to revisit have at most ten corrections. The [13-flip deficient replay](RANK-EIGHT-D160-THIRTEEN-FLIP-SIZE8-EXCLUDED.md) rules those out using only local conditions and correlation, whose requirement increases by four when the total flips drop by two. There is no transfer of an opposite-mean test.

For full affine rank at size eight, odd counts start at seven. The seven-count correlation exclusion transfers to the stronger threshold. At count eleven there can be no collapsed pair. The five? No: at count eleven, the two possible minimum peak counts are two and four. The all-four peak local replay has no signed pins and transfers without an opposite test. At count nine, test both minimum peak counts and all occupied-pair counts zero through two. The opposite side has 21 occupied sites, centered weight 62−3p, and 11−p−k corrections. The new correlation requirement is 2k+4p. The exact opposite replay gives:

| Corrections | New groups | Scalar | Rank six | Signed pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|9|6|284,894|239,140|3,226|405|
|11|1|704,463|593,679|33,489|120|

With all sides through eight excluded, the [exact affine-code calculation](RANK-EIGHT-D160-THIRTEEN-FLIP-SHORT-DIRECTIONS.md) applies to length 29. It gives at least 22 directions with smaller side of size nine, ten, or eleven. If there is no nine-site direction, there are at least 38 of size ten or eleven; if neither size nine nor size ten occurs, there are at least 48 of size eleven. The total pair budget is 55, over all directions. The first bound gives at least four of the short directions with at most two collapsed pairs. In the no-nine case there are at least eleven with at most one, and in the no-nine-or-ten case there are at least twenty-one with at most one.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w11-size8-r7-phase.cpp -o /tmp/rm9-eleven
for j in {0..2}; do for n in 1 3; do /tmp/rm9-eleven 9 "$j" "$n"; done; done
/tmp/rm9-eleven 11 0 2
g++ -O3 -std=c++20 rank-eight-d160-short-shelf-counts.cpp -o /tmp/rm9-short
/tmp/rm9-short 29 9 11
/tmp/rm9-short 29 10 11
/tmp/rm9-short 29 11 11
```
