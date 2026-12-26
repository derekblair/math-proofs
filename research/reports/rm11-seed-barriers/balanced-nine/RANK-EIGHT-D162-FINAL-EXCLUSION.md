# Both remaining rank-eight profiles require half-distance at most 160

The [previous bound of 162](RANK-EIGHT-D164-FINAL-EXCLUSION.md) for the
two remaining residue profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4)
can be reduced to **160**. Half-distance is even. This eliminates 162
in both profiles; it does not resolve the open problem or claim a
Lean verification.

At 162 the even flip counts above ten are excluded by the
[twelve](RANK-EIGHT-D162-TWELVE-FLIPS-EXCLUDED.md),
[fourteen](RANK-EIGHT-D162-FOURTEEN-FLIPS-EXCLUDED.md),
[sixteen](RANK-EIGHT-D162-SIXTEEN-FLIPS-EXCLUDED.md),
[eighteen](RANK-EIGHT-D162-EIGHTEEN-FLIPS-EXCLUDED.md), and
[twenty and twenty-two](RANK-EIGHT-D162-TWENTY-TWENTYTWO-FLIPS-EXCLUDED.md)
checks. The lower counts are excluded by the
[zero](RANK-EIGHT-D162-ZERO-FLIPS-EXCLUDED.md),
[two](RANK-EIGHT-D162-TWO-FLIPS-EXCLUDED.md),
[four](RANK-EIGHT-D162-FOUR-FLIPS-EXCLUDED.md),
[six](RANK-EIGHT-D162-SIX-FLIPS-EXCLUDED.md), and
[eight](RANK-EIGHT-D162-EIGHT-FLIPS-EXCLUDED.md) checks.
For ten flips the [affine code census](RANK-EIGHT-D162-TEN-FLIP-UNPAIRED-DIRECTIONS.md)
forces an unpaired direction whose smaller spectral side has nine or ten
sites. We exclude both sizes.

## Nine sites

With full affine rank write the signed affine basis positive. The extra
point is equivalent to one of Hamming sizes 2 through 7 with either
sign. The integer Walsh peak requires at least six corrections. The
palette modulo four determines the spatial correction XOR. For each
frequency, test the two possible constant terms in the resulting
negative-term parity. This gives the following scalar shelves; all
unlisted forms fail, and the remaining forms fail the exact local
phase, pin, correlation or opposite-radical-mean check.

| Corrections | Extra signs and Hamming sizes | Terminal obstruction |
|--:|:--|:--|
| 6 | negative, 2 and 3 | local sign pins, as in the eight-flip check |
| 7 | positive, 4 and 5 | all pin passes have opposite upper bound 12 |
| 8 | negative, 2 through 5 | no opposite correlation-budget passes |
| 9 | positive, 2 through 5 | 2,880, 2,880, 22,680, 22,680 budget passes, zero means |
| 10 | negative, 2 and 3 | 2,016 and 1,728 budget orbits, zero means |
| 10 | negative, 4 and 5 | upper bound at most 18 |
| 10 | negative, 6 and 7 | no scalar correction sets |

The ten-correction size-2/3 cases use coordinate permutations within
the equal extra-point and peak groups to check one representative of
each positive-site orbit, keeping all negative choices unrestricted.
The opposite support has 18 ternary spectral sites throughout.

For deficient rank, at most four and odd corrections are impossible.
Nonzero correction XOR permits only rank six. With XOR zero, a change
from the correction reference phase requires rank at least five;
the reference phase alone at smaller rank is excluded by the earlier
[six-circuit](RANK-EIGHT-D166-SIX-FLIP-CIRCUIT-EXCLUSION.md),
[eight-circuit](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-CIRCUIT-EXCLUSION.md)
and [ten-correction phase pins](RANK-EIGHT-D166-TEN-FLIP-COMPLETE-EXCLUSION.md).
These phase-pin restrictions precede the small-side size bound in
those checks. The rank-five signed shelf has no pins in the local
eight- and ten-correction tests (the replay also covers the
six-correction case). For rank six, the six-correction local screen
already excludes size nine; the 56 k=8 and 74 k=10 normalized phase
rows have zero means. Two rows at each count reached the budget,
with 13,608 and 54,432 correction sets per row respectively.

## Ten sites

The full-rank scalar generator finds 996 signed representatives
before the affine basis-exchange and axis sieve. The sieve keeps
108. Its unsigned basis-exchange descent cannot discard a global
minimum, all signs on extra points are retained, and signed axis
normalization preserves the necessary conditions. Of these 108,
104 were directly replayed and four matched explicit signed-affine
maps to replayed cases. All have zero opposite mean matches.

On deficient ranks five and six use the same reference-phase rules
and local correction restrictions as above. The independent signed
normalizer gives 224 rows per count k=6,8,10 in rank five and
172, 272, 325 in rank six. Each input key matched a terminal output,
and all 1,441 outputs give zero means. The opposite support size is
17. Thus the required unpaired size-nine or size-ten direction
cannot exist.

## Reproducing the exact checks

Compile the C++ sources with C++20 and optimization enabled.
For full-rank nine sites, `rank-eight-d162-w10-full-s9-unpaired-means.cpp`
takes `k e sign`; run every row of the table, including the six-site
control if desired. For k=10, e=2,3 the faster equivalent
`rank-eight-d162-w10-full-s9-positive-orbits.cpp` uses the same arguments.
For the deficient nine-site rank-five check, pipe
`python3 rank-eight-d162-w12-s9-r5-forms.py` through
`awk '$1 <= 10 && $2 == 0'` and pass each line as arguments to
`rank-eight-d162-w12-s9-r5-flipped.cpp`. For rank six, use
`rank-eight-d162-w12-s9-r6-forms.py` with
`awk '$1 >= 8 && $1 <= 10 && $2 == 0'` and
`rank-eight-d162-w10-s9-r6-unpaired-means.cpp`.

```sh
python3 rank-eight-d162-w10-full-s10-shapes.py \
  | sed -nE 's/^full \(\(([0-9]+), ([0-9]+)\), \((-?[0-9]+), (-?[0-9]+)\), ([0-9]+),.*/\1 \2 \3 \4 \5/p' \
  | python3 rank-eight-d162-w10-full-s10-basis-sieve.py > /tmp/full10.rows
c++ -O3 -std=c++20 rank-eight-d162-w10-full-s10-means.cpp -o /tmp/full10
/tmp/full10 < /tmp/full10.rows

python3 rank-eight-d162-w10-s10-deficient-forms.py \
  | python3 rank-eight-d162-w10-s10-deficient-basis-sieve.py > /tmp/def10.rows
c++ -O3 -std=c++20 rank-eight-d162-w10-s10-deficient-means.cpp -o /tmp/def10
while read -r row; do printf '%s ' "$row"; /tmp/def10 $row; done < /tmp/def10.rows
```

For acceleration, the signed-affine helper in the six-flip check applies
with a two-dimensional relation code. The polar-anchor kernel computes
the rank-six radical from the XOR of the point outer products, by
polarizing (A-3T) modulo eight. It rejects insufficient correlation
before inverse pin testing. Its prefix orbit rule is safe because
any group map fixing earlier selected sites and decreasing the next
site would make the complete correction set lexicographically smaller.
The ordinary direct replay does not require this acceleration.
