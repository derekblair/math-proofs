# A 33-point support realizes the six-dimensional zero-digit case

An explicit **unsigned** support realizes the geometry that survives the
[polar-rank exclusions](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SIX-POLAR-ZERO.md).
This is one branch of the weight-136, half-distance-158 reduction for
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
It is not a signing or a solution of the original problem.

Represent binary eight-vectors by integers with their usual bit order.
The support is

```
4 5 7 8 10 11 12 13 14 23 31 40 44 55 59 82 90 98 102 115 127 145 153 160 164 178 190 208 216 226 230 242 254
```

It omits zero, consists of 33 distinct points and has XOR zero.
For nonzero directions the exact Walsh histogram is:

| Walsh value | -7 | -3 | 1 | 5 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number of directions | 66 | 48 | 63 | 48 | 30 |

All nonconstant ambient affine forms are nonconstant on this set, since
no nonzero Walsh coefficient has magnitude 33. The least cut is
`(33-9)/2=12`, attained in 30 directions. These directions span the mask
subspace `y & 12 = 0`: every minimizing direction lies there, and
`1,17,18,34,64,128` are minima whose XOR combinations give all 64
members. The quadratic digit `((33-W(y))/4) mod 2` is zero throughout
this subspace, since `33-W(y)` is always divisible by eight on it.
Therefore these unsigned restrictions alone cannot exclude this case.

The [Lean certificate](RankSixPolarZeroWitness.lean) checks the exact
spectrum, support, span and digit assertions using kernel-checked
`decide` in Lean 4.35.0 (compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). Both theorems report
only `propext`, `Classical.choice` and `Quot.sound`. The
[direct Python replay](rank-six-polar-zero-witness.py) checks the
same data independently of discovery. No priority claim is made.
