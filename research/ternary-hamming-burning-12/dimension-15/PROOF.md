# The burning number of the ternary Hamming graph H(15,3) is 12

This is an exact computer-assisted resolution of the **n=15 finite case**,
not the all-dimensions conjecture. [The previous HB13 frontier](https://ideosphere.ai/papers/hamming-burn)
explicitly lists n=15 as unresolved; we found no prior proof in the
sources checked. This proof has exhaustive certificate replays but is not
yet formalized in Lean.

In the [Tokushige coverage convention](https://arxiv.org/html/2406.19945v3)
a length-b burning sequence is an ordered list whose Hamming balls of
radii b−1,…,0 cover the graph. Twelve centres suffice: put the constant
words 0, 1 and 2 in the first three positions at radii 11, 10 and 9.
A word missed by all three would have at most 3, 4 and 5 occurrences
of their respective symbols, whose sum is less than 15. We rule out
eleven centres, which also rules out shorter sequences by extension.

## Triple profiles

Apply independent symbol permutations in each column and a coordinate
permutation. For the first three centres each column becomes one of
the equality types 000, 001, 010, 011, 012, and the columns of each
type are grouped. The complete roster of length-15 count vectors is
binom(19,4)=3,876. This normalization preserves all Hamming distances,
including to the later centres.

The radius-10, radius-9 and radius-8 balls leave precisely the words
with at most 4, 5 and 6 matches to the three respective centres. A
match-count dynamic program uses three coordinates with these caps,
starts with count one at (0,0,0), and at each column takes each of
three word symbols and adds its match bits. Overflowing states can
be discarded forever. Each radius-r ball has
sum_{i=0}^r binom(15,i)2^i words. The radii 7 through 0 have total
nominal volume 1,860,906. Only 159 of the 3,876 profiles leave at
most that many words after the initial three balls.

## Exact largest intersections of the fourth and fifth balls

For each of the 159 profiles we compute, **separately**, the largest
possible intersection of the three-ball residue with a radius-7 ball
and with a radius-6 ball. Taking their separate maxima gives an upper
bound on their union even if the centers attaining the two maxima
are incompatible. The remaining radii 5,…,0 have total volume 152,532.

Let d be the number of type-012 columns; there are between 6 and
15 in a surviving profile. For any proposed fourth or fifth centre,
group its symbols in the other four types into histograms. This
is exhaustive under coordinate permutations within a type.
For type 000, all nonzero centre labels are equivalent under
independent 1↔2 permutations in those columns. In the type-012
block the new centre is similarly classified by its **one common**
three-symbol histogram h, whose total is d. It is important not to
maximize this histogram separately for different word slices.

For each histogram choice on the four other types, a fourth match
counter in the dynamic program counts the matches to the proposed
centre in those columns. For a resulting state (i,j,k,l), the
labels of a word on the d type-012 columns must have histogram m
coordinatewise at most (4−i,5−j,6−k). To lie within radius 7 (or 6)
of the new centre, the word must have at least 8−l (or 9−l) further
matches there.

For fixed h and m, the assignments in the d columns are counted
by a 3×3 table whose rows are the proposed centre's symbols
and whose columns are the word's symbols. Its row sums are h
and its column sums are m. The number of matches is the diagonal
sum, and the number of assignments for a table is the product
of its three row multinomial coefficients. Thus a small exact
contingency-table sum gives the number needed for every threshold.
The implementation tabulates the cumulative sum over all admissible
m using three prefix sums, then sums the special-column states and
maximizes over h shared by all those states. This counts literal
intersections rather than using a heuristic or a numerical solver.

The check examines 13,725 special-centre histogram choices across
the 159 rows. In every row the residue after subtracting both
maximum intersection sizes is **at least 519,750**. This is
strictly more than 152,532, so no eleven-ball cover exists. The
elementary twelve-ball cover above finishes the proof.

## Independent controls and replay

* `g++ -std=c++17 -O3 prove15.cpp -o prove15 && ./prove15` reproduces
  the complete exact table `REPLAY.log` and checks every threshold.
* `python audit15.py` checks the two independent reference logs:
  all 159 first-three residues agree and all 53 profiles that
  resisted the looser check agree on the exact largest fourth- and
  fifth-ball intersections. The other 106 already pass the
  reference bound that allows a separately chosen centre histogram
  within each all-distinct slice.
* To regenerate the reference logs in order, run
  `python h15_three.py`, then `python h15_hybrid.py > H15-HYBRID.log`,
  then `python h15_exact_individual.py > H15-EXACT-INDIV.log`.
  The first two use the Python standard library; the last uses
  NumPy for bounded integer array arithmetic. It does not use a
  numerical optimizer. The exact C++ proof replay needs no Python
  dependencies or reference files.

This does not assert a value for n=18 or any other still-open
dimension in the cited frontier. A Lean proof of the finite
enumeration and the graph statement is future work.
