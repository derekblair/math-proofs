# The burning number of the ternary Hamming graph H(12,3) is 10

This gives a computer-assisted resolution of the **n=12 finite case**
of the ternary burning-number problem, not the all-dimensions
conjecture. [HB13 of the Ideosphere preprint](https://ideosphere.ai/papers/hamming-burn)
explicitly leaves n=12 open after its three-ball calculation. We found
no prior proof of this value in the sources checked. The current
result has exact portable replay; a Lean verification is not yet
available.

We use Tokushige's definition of a burning sequence: ordered centres
whose Hamming balls of radii b−1,…,0 cover the graph. For length
ten, take the three constant words 0, 1 and 2 in the first three
positions. A word outside their balls of radii 9, 8 and 7 would
contain at most 2 zeroes, 3 ones and 4 twos, impossible since
its counts sum to 12. The other seven centres may be arbitrary.
This matches the general upper bound in [Tokushige, Theorem 2](https://arxiv.org/html/2406.19945v3).
It remains to rule out nine centres (a shorter cover could be
extended to nine, enlarging the previous radii).

## Reduction of the first three balls

Independent permutations of the three symbols in each coordinate
preserve Hamming distance, as do permutations of coordinates.
Normalize the first three coordinates' centre labels in each column
to one of the five equality types
`000,001,010,011,012`. Permute the twelve columns to put each type
in a block. Thus there are exactly binom(16,4)=1820 type-count
vectors to consider. This is exhaustive for ordered, even repeated,
centres. The normalization changes no cover cardinality.

The radius-8, radius-7 and radius-6 balls leave precisely the words
whose counts of matches against the three centres are at most
3,4,5 respectively. Count these by a dynamic program starting
at a mass of one in (0,0,0); each column and each of its three
possible symbols add the appropriate three match bits. Discard
any state that has already exceeded a cap. The independent Python
check `three_match.py` uses this match formulation. The C++ check
instead counts saturated distances and checks the retained rows
by enumerating individual words.

A ternary Hamming ball of radius r has
`sum_{j=0}^r binom(12,j) 2^j` words. The six balls left after
the first three have total nominal volume 47,646. Every type row
leaving more than this is impossible, regardless of overlaps.
Only these nine rows remain:

| Types (000,001,010,011,012) | Uncovered after 3 |
| --- | ---: |
| (0,0,0,0,12) | 27720 |
| (0,0,0,1,11) | 34650 |
| (0,0,0,2,10) | 41370 |
| (0,0,0,3,9) | 46914 |
| (0,0,1,0,11) | 36960 |
| (0,0,1,1,10) | 43890 |
| (0,0,2,0,10) | 45150 |
| (0,1,0,0,11) | 39270 |
| (0,1,0,1,10) | 46200 |

The five balls left after the fourth have radii 4,…,0 and total
volume just 12,333. We prove that every fourth centre leaves
more than 12,333 words in each surviving row, in two independent
ways.

## Exact fourth-ball check

For each row, retain the normalized three centres and explicitly
list all words they miss. Coordinates inside any type block
can be permuted without affecting those centres. For the fourth
centre it thus suffices to choose the counts of its three letters
in each block. Inside type 000 the other two symbols can also be
exchanged individually in any coordinate; one representative
for both suffices there. The nine surviving rows have no type
000 anyway.

The resulting exact scan covers 3323 representatives. The minima
of the uncovered counts after the fourth ball, in the order of
the table, are 24710, 28434, 32095, 34790, 30856, 34622,
35882, 33355 and 37205. Each exceeds 12,333. The check does not
use a SAT or floating-point solver.

## Smaller analytic fourth-ball check

Each surviving row has n≥9 all-distinct columns and at most
three other columns. Fix a candidate fourth centre's letters
on the other columns. For each word assignment on those columns
and each histogram m=(m_0,m_1,m_2) on the all-distinct block,
either every permutation of that histogram misses the first
three balls, or none do. The condition is exactly that each
m_i plus the corresponding number of matches in the other
columns is at most 3,4,5. Such a slice has n!/prod m_i! words.

Let M be the number of matches to the fourth centre in the
all-distinct block, with uniform word in the slice. Put
p_i=m_i/n, and let l_i count the fourth centre's occurrences
of symbol i in that block. Then mu=E[M]=sum l_i p_i≤max m_i.
For distinct positions, their match indicator covariance is
p_i p_j/(n−1) if their fourth-centre symbols i,j differ, and
−p_i(1−p_i)/(n−1) if they agree. This gives the exact formula

    Var(M) = n/(n−1) sum_i l_i p_i(1−p_i)
             + (mu² − sum_i l_i² p_i)/(n−1)
           ≤ n²/(4(n−1)) = V.

The second term is nonpositive by weighted Cauchy–Schwarz,
since sum p_i=1. The first bound uses p_i(1−p_i)≤1/4.

Let s be the fourth centre's matches on the other columns.
Its radius-five ball requires M≥7−s. If
g=7−s−max m_i>0, the one-sided variance inequality gives a
fraction at least g²/(V+g²) outside that ball. For example,
apply Markov to (M−mu+V/g)^2 on the event M−mu≥g to obtain
the stated bound, using Var(M)≤V. If g≤0 we use zero.
Summing the multinomial sizes times these rational lower fractions
over all allowed slices bounds the number still uncovered. We only
enumerate the fourth centre's at most 27 choices on the other
columns; its labels on the all-distinct block do not enter the bound.

The exact rational check `small_analytic.py` finds a lower
bound exceeding 14,477 in every row, uniformly over the fourth
centre. This again exceeds 12,333, ruling out a nine-ball cover.
Together with the published upper bound, the burning number is 10.

## Replay

Run `python three_match.py` and `python small_analytic.py`
with Python 3.10+; both use the standard library and exact numbers.
The independent full fourth-ball replay uses
`g++ -std=c++17 -O3 solve.cpp -o solve && ./solve`.
The saved logs give the exact counts (the analytic log also prints
decimal mnemonics following its rational calculation). These replays
are not substitutes for the presently outstanding Lean formalization.
