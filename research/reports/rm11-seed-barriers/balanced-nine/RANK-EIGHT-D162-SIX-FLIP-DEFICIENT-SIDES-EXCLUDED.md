# Six flips: no deficient unpaired short side at distance 162

For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
six flips force an unpaired direction with smaller spectral size s between
9 and 12. This excludes deficient affine rank on that side. The full-rank
case at size 12 still requires a separate replay. This is not Lean-verified.

At most four corrections force full affine rank; odd correction counts
do too. Hence a deficient side must carry all six unpaired corrections.
Size nine is covered by the
[earlier local deficient-rank calculation](RANK-EIGHT-D164-NINE-FLIPS-EXCLUDED.md).
It uses only the correction count and palette, not the size of the opposite side.

For any larger deficient side, a nonzero correction XOR forces a
rank-six spectral hull: the parities of the six negative counts vary
by a nonzero affine character, and the integer Walsh row must be nonzero
on a full affine half. In the zero-XOR case the six distinct sites form
an affine circuit. The
[six-circuit calculation](RANK-EIGHT-D166-SIX-FLIP-CIRCUIT-EXCLUSION.md)
gives a reference polar-rank-four phase agreeing with the actual rank-six
phase off the hull, so the hull has rank at least five. On a rank-five hull
the phase difference is its indicator; on a rank-six hull it is its
indicator times an affine Boolean function. The normalizer checks all
these affine functions, together with the nonzero-XOR half case.

The generator fixes an affine basis and its signs and uses genuine
basis exchanges to retain a representative of the global minimum in
each unsigned orbit. It enumerates all remaining signs and necessary
phase modes. The verifier projects the six-site multiplicities along
the hull period; the projected correction XOR is zero since the XOR
of the repeated spatial support is zero in the quotient. It enumerates
all spatial lifts with the centered inverse sign, checks the integer
palette at all 128 frequencies, and tests the rank-six inverse sign pins.
Every enumerated input row was matched to its output key.

| Affine hull rank | s | Prefiltered rows | Scalar correction lifts | Rank-six phases | Pin passes |
|--:|--:|--:|--:|--:|--:|
| 5 | 10 | 143 | 258 | 15 | 0 |
| 5 | 11 | 1,095 | 0 | 0 | 0 |
| 5 | 12 | 7,622 | 1,200 | 0 | 0 |
| 6 | 10 | 181 | 11,458 | 5,698 | 0 |
| 6 | 11 | 1,660 | 13,440 | 12,108 | 0 |
| 6 | 12 | 23,569 | 105,264 | 87,027 | 0 |

```sh
c++ -O3 -std=c++20 rank-eight-d162-w6-deficient-shapes.cpp -o /tmp/shapes
c++ -O3 -std=c++20 rank-eight-d162-w6-deficient-means.cpp -o /tmp/cuts
for r in 5 6; do
  for s in 10 11 12; do
    /tmp/shapes "$r" "$s" > "/tmp/shape-$r-$s.rows"
    while read -r row; do printf '%s ' "$row"; /tmp/cuts "$s" $row; done < "/tmp/shape-$r-$s.rows"
  done
done
```
