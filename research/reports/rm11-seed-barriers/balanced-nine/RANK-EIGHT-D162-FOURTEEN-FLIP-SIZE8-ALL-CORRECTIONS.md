# An eight-site side cannot carry all fourteen corrections at distance 162

This is an exact reduction of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
not a solution or Lean verification. In the fourteen-flip
case at half-distance 162, no eight-site side can carry all
fourteen corrections. Seven-site sides and eight-site sides
carrying fewer corrections are not all excluded.

Full-rank eight-site sides are already
[excluded](RANK-EIGHT-D162-FOURTEEN-FLIP-FULL-S8-EXCLUSION.md).
Since k=14 there is no collapsed pair. The opposite
side has 15 spectral sites, no corrections, and centered
weight 142−w for small centered weight w.

For nonzero correction XOR, the spectral hull must be the
occupied affine half and has dimension six. Its scalar forms
give w=58,82,94. The respective opposite weights are
84,60,48, of which only 84 has an admissible quadratic phase.

For zero correction XOR, q0 is the quadratic phase
fixed off the spectral hull by the palette. In rank at most
five the phase either equals q0 or, in rank five, may be
flipped on the hull. The
[flipped rank-five branch](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-FLIPPED-EXCLUSION.md)
was excluded separately. For unchanged phase the signed
moment bounds every |A| by 24; the exact normalized scalar
scan leaves weights 16,40,64 in ranks three, four, five.
Their opposite weights are 126,102,78, with only 78 passing.

At rank six with zero XOR the phase difference from q0
is supported on a hyperplane. A quadratic Boolean function
supported there restricts to an affine function on that
hyperplane. Normalize the seven basis signs to positive,
and enumerate that affine flag for the single signed
extra point, up to coordinate permutations. The only
possibilities are a negative extra point of Hamming
weight 2,3,4,5,6, respectively giving spatial weights
88,88,76,76,112. The opposite weights 54 and 66 have no
admissible phase in the size-15 check. Weight 30 is
excluded by Parseval: for m'=15 the uncorrected palette
already requires at least 36(128−15)+4·15 > 128·30
total Walsh square.

## The opposite zero sets

For the unpaired split, an opposite zero can occur only
at an unflipped position where the small centered row is
nonzero. Thus the opposite zero set must be contained
in the small centered support.

* Small w=58 and rank six: its support occupies 29 cosets
  of a 1-dimensional period. Every one of the 211
  opposite weight-84 rank-six rows needs at least 33
  cosets, minimizing over all 127 nonzero directions.
* Small w=64 and rank five: its support occupies 16 cosets
  of a 2-dimensional period. Every one of the 460
  opposite weight-78 rank-six rows needs at least 22
  cosets, minimizing over all 2,667 2-dimensional periods.

This excludes both surviving targets.

```sh
python3 rank-eight-d162-w14-deficient-s8-shapes.py
python3 rank-eight-d162-w14-rank6-zero-xor-forms.py
c++ -O3 -std=c++20 rank-eight-d162-fourteen-def-s8-opp15.cpp -o /tmp/s8-opp
c++ -O3 -std=c++20 rank-eight-d162-w14-opp-zero-geometry.cpp -o /tmp/s8-zero
/tmp/s8-opp 7 0 | /tmp/s8-zero
```
