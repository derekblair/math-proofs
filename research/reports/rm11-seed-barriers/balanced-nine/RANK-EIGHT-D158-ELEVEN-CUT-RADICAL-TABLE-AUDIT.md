# Exhaustive check of the seven-dimensional radical lookup

All 2,097,152 alternating binary 7-by-7 matrices passed an independent
test of the rank, the rank-six radical vector, and the homogeneous
quadratic phase on that vector. This audits the lookup's inner
matrix-to-entry computation, not the palette reconstruction, the
end-to-end enumerator, or the published problem.

The reference turns the enumeration around. Fix a nonzero kernel
candidate z and choose a coordinate p with z_p=1. Choose all fifteen
edges not incident to p freely. Equations (Az)_i=0 for i other than p
force edge ip independently. The remaining equation follows from
z^T A z=0 for every alternating A, because z_p=1. This enumerates each
matrix having z in its kernel exactly once per z. Kernel counts are
then independent input to the forward-elimination comparison.

| Rank | Matrices |
|---:|---:|
| 0 | 1 |
| 2 | 2,667 |
| 4 | 330,708 |
| 6 | 1,763,776 |

An exact Gaussian-binomial/quotient-form count also reproduces these
four totals. This is an external implementation differential, not a
Lean theorem.

```sh
g++ -O3 -std=c++20 audit-all-radicals.cpp -o audit-all-radicals
./audit-all-radicals > audit-all-radicals.txt
python3 audit-radical-count-formula.py
```
