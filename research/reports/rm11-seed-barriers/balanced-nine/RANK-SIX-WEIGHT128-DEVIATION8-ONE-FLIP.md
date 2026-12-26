# The one-flip deviation-eight root cannot fit three V rows

This excludes the one-flip, six-deletion branch of rank-six
weight 128 in the balanced nine-variable nonlinearity 242
problem. It does not address the two-flip branch with 28 lows,
and is not Lean verification.

The [quadratic root bank](RANK-SIX-WEIGHT128-DEVIATION8-EXCLUSION.md)
has 6,384 normalized roots of this kind. All need m=28,
exactly the size of their ternary support Ω. Every direction
in Ω has exactly one low, every other direction has none.
For every possible sector mean the replay records both the
allowed individual projected magnitudes and allowed sorted
triples. It enumerates the literal Y values {-14,-6,2,10}
and divides the integer nonconstant Walsh projections by
four. In particular the unchanged mean -8 requires all
three projected magnitudes to be six.

## Exact signed row recovery

The normalized root span has dimension four. Split a
non-origin ternary V row into four 16-entry spatial
slices. All four slice spectra modulo three are supported
on the same seven quotient positions; enumerate their
centered inverses and complete signed integer spectra.
The absolute projection atlas filters multisets of four
slice magnitude vectors without losing signed possibilities.

Before lifting signs, require the sum of squared slice
coefficients to be a multiple of 32. Parseval for the
full row gives its support size as that sum divided by
16, and each row has even support. Set the lexicographically
smallest slice magnitude vector at spatial slice zero:
translating the two slice-address bits permutes the four
slices and only modulates the full spectrum. Its signed
lift can be chosen lexicographically smallest in its orbit
under global sign and a common translation within all four
slices. These operations again preserve all full-spectrum
magnitudes. Enumerate every remaining ordering and sign
lift. Rebuild the signed four-entry fiber transform and
retain the full magnitude vectors that fit the ordered
sector means.

This leaves 6,552 distinct per-root magnitude vectors
across 1,848 roots. A valid root needs not one but three
such rows. Their support sizes sum to 96: the half has
154 occupied sites and its distinguished row has 58
after six deletions. For each root check every unordered
triple, allowing repetition, with this support sum and
with the correct local sorted magnitude triple at all
64 directions. No triple passes.

C++20 replay:
```sh
c++ -O3 -std=c++20 rank-six-t8-tight-root.cpp -o /tmp/t8-roots
c++ -O3 -std=c++20 rank-six-t8-w1-row-join.cpp -o /tmp/t8-w1
/tmp/t8-roots 1 4 | /tmp/t8-w1
```
