# Deficient nine-site sides must have zero correction XOR

This is a local reduction of the nine-flip case at half-distance 164
in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It is an exact computer-assisted reduction, not Lean verification.

For a nine-site side whose spectral support is in a proper affine
hull, the correction count must be even (the palette at A=0
requires even T); at most four corrections force full rank by the
earlier low-rank lemma. Thus the count is six or eight. For nonzero
correction XOR the negative-term parity is nonconstant. At A=0 it
is fixed: even for six terms and odd for eight terms. A proper
spectral hull consequently contains the entire complementary
affine half, and must equal that half. Its affine rank is six.

Within the hull write A=2B. Normalize the signed affine basis
of seven sites to positive, and test every choice and sign of
the two extra sites. On the occupied half evaluate every T with
the required parity of the number n of negative terms. The scalar
equation forces the phase of σ minus bit1(n) to one value at each
frequency, independently of the particular compatible T. The
resulting function on the half is always affine for all surviving
rows. Counts including affine basis redundancy:

| Corrections | Spatial weight | Constant factor rows | Nonconstant affine factor rows |
| ---: | ---: | ---: | ---: |
| 6 | 78 | 210 | 315 |
| 8 | 66 | 0 | 161 |
| 8 | 78 | 210 | 840 |
| 8 | 90 | 0 | 1,365 |

On the absent half the phase is bit1(n) for either correction
count. For eight terms the [existing free-phase replay](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-FOUR-SIX-EXCLUSION.md)
already rules out all affine corrections to that phase on the
occupied half: in every normalized spatial correction geometry,
zero rank-six phases satisfy the necessary Walsh sign pins.

For six terms apply the same enumeration with the parity of
the occupied half reversed. Spatial affine rank is at most
five. Of the signed normalizations with nonzero projected XOR,
none produces rank six in spatial ranks three or four. Rank
five gives 192 rank-six phases, with no sign-pin survivor.
These replays impose only the sign when W is nonzero at a
correction site. Therefore they are necessary tests for both
paired and unpaired corrections, and failure excludes both.

The nine-flip branch still permits full-rank nine-site sides and
deficient sides with zero correction XOR. Separately, by the
[31-direction bound](RANK-EIGHT-D164-NINE-FLIP-SIZE-EIGHT-EXCLUSION.md),
at least thirteen of the required nine-site directions have
at most one collapsed pair: nine flips have only 36 unordered
pair differences, so at most eighteen directions contain two
or more collapsed pairs.

```sh
python3 rank-eight-d164-nine-s9-r6-phase.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-nine-s9-six-free-phase.cpp -o /tmp/six-phase
/tmp/six-phase
```
