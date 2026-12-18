# Twelve flips at distance 162 force at least 31 nine-site directions

This excludes eight-site sides in the twelve-flip case of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
not the whole case. The replays are exact, not Lean-verified.

The [short-side reduction](RANK-EIGHT-D162-TWELVE-FLIP-SHORT-REDUCTION.md)
excludes every smaller side, and also excludes rank-five
flipped sides and rank-six zero-XOR sides at k=12. The
remaining branches are as follows.

## Deficient sides

For rank-six zero XOR at k=10, the two weight-88 forms,
two weight-76 forms and one weight-112 form have no sign
pins with zero or one occupied pair, by the previous local
checks. The relevant two-paired-site replays have no
projected correction rows.

For [rank-six nonzero XOR](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-NONZERO-XOR.md),
at k=10 the weight-58 and weight-94 forms have no projected
rows with zero, one or two occupied pairs. The two weight-82
forms have no pins with zero or two occupied pairs. The
one-occupied-pair cases give 3,456 pins each, all with
opposite correlation at most 14. With total collapsed pair
count p=1 or 2 and the one pair already occupied on the small
side, no opposite occupied pair is possible. The required
correlation is 18+4p, which excludes both forms.

At k=12 there are no collapsed pairs. Weight 58 already
fails the local projection test, and the two forms of weight
94 also have no projected rows. The two weight-82
forms yield 249,594 and 250,824 rank-six sign-pin matches.
Both have correlation at most 18, below the required
opposite correlation 22 for m'=17,w'=58,k'=0.

## Full-rank sides

Normalize the eight signed affine-basis points to positive.
The small centered spatial weight is 85. Only k=7, 9 or 11
are possible, and k=7 requires at least three occupied paired
sites by the [earlier peak and pin checks](RANK-EIGHT-D164-NINE-FLIP-SIZE-EIGHT-EXCLUSION.md).
At the eight peak frequencies the number of negative terms
is either (k−7)/2 or (k−3)/2. Normalize the negative positions
by sorting their axis-column patterns. For positive positions
the same peak tests bound each coordinate degree, and XOR
forces the displacement of the final pair or the last singleton.

Writing p for all collapsed pairs and j' for opposite
occupied pairs, the opposite side has m'=17, weight
55−3p, and count 12−p−k. The effective squared weight
has an additional 3(12−p−k)+6j'. Hence the correlation
required there is 2k+4(p−j'). Before adjustments the upper
correlation U is the number of small centered zeros in the
opposite Walsh support minus the number of small unpaired
corrections there. An opposite occupied pair changes the
baseline contribution from +1 to −3, an unoccupied collapsed
site in that support changes +1 to 0, and the other possible
losses are by two. In particular U≥2k+4p is necessary.
For equality or slack, enumerate the corresponding changes
and test every opposite radical mean with the corrected row.

At k=7 the three-occupied-pair rows have upper correlation 14
or less, below the necessary 26. Four or five occupied
pairs yield no pins. At k=11 the zero-occupied-pair upper
correlation is at most 18, and the one-occupied-pair upper
correlation is at most 20, both below the required minimum 22.
At k=9, the only correlation passes come from 135 rows with
no occupied small pair, all with U=26. For p=0,1,2 each
of those rows fails the full opposite radical mean test.
The p=3 case needs U≥30 and has no rows.

The 25-point affine code therefore has smaller weights in
{9,10,11,12}. The [same length-25 moment calculation](RANK-EIGHT-D164-NINE-FLIP-SIZE-EIGHT-EXCLUSION.md)
leaves eleven possible weight enumerators, each with at least
31 directions of smaller weight nine.

```sh
c++ -O3 -std=c++20 rank-eight-d162-w12-full-s8-paired-means-fast.cpp -o /tmp/w12-eight
for row in '7 3' '7 4' '7 5' '9 0' '9 1' '9 2' '9 3' '11 0' '11 1'; do
  /tmp/w12-eight $row || exit
done
c++ -O3 -std=c++20 rank-eight-d162-w14-size8-r6-zero-xor.cpp -o /tmp/w12-r6-zero
for row in '2 88 1 60' '3 88 0 7' '4 76 0 48' '5 76 1 31' '6 112 1 0'; do
  /tmp/w12-r6-zero 10 2 $row || exit
done
c++ -O3 -std=c++20 rank-eight-d162-w14-r6-nonzero-xor-projected.cpp -o /tmp/w12-r6-nonzero
for row in '2 82 1' '3 82 1' '4 94 1' '5 94 1'; do
  /tmp/w12-r6-nonzero 10 2 $row || exit
done
c++ -O3 -std=c++20 rank-eight-d162-w12-r6-nonzero-w82-paired-means.cpp -o /tmp/w12-r6-paired
/tmp/w12-r6-paired 10 1 2 82 1
/tmp/w12-r6-paired 10 1 3 82 1
c++ -O3 -std=c++20 rank-eight-d162-w12-r6-nonzero-k12-budget.cpp -o /tmp/w12-r6-k12
for row in '2 82 1' '3 82 1' '4 94 1' '5 94 1'; do
  /tmp/w12-r6-k12 12 0 $row || exit
done
```
