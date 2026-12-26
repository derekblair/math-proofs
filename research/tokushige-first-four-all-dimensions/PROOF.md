# The first four centers in Tokushige's Problem 12, for every k

**Theorem.** For every k≥1, if four centers u₁,u₂,u₃,u₄ are given in
the ternary Hamming graph of dimension 3k+1, there is one word w
satisfying the Problem 12 inequality at each of ranks 1,2,3,4.
Consequently, the full ordered-list conclusion holds for any list
with at most four distinct center classes modulo global letter shifts.

This is an exact computer-assisted theorem for arbitrary dimension
with four ranked constraints, not a verification only up to a
particular dimension. It does not solve
[Tokushige's full Problem 12](https://arxiv.org/html/2406.19945v3#S3.SS2)
with unrestricted ordered centers; it is not Lean-verified and makes
no historical priority claim.

## Translation and dimension-independent reduction

For a center u and test word w, count each of the three possible
coordinate residues of w-u. If the counts are a₀,a₁,a₂ and n=3k+1,
the condition at rank i is exactly
`k+1-i ≤ a_c ≤ k+i` for all c. Indeed the Hamming distance to a
global shift of the center is n-a_c and Problem 12 maximizes the
absolute deviation from 2n/3 over these three shifts.

Subtract the first center coordinatewise from all centers and w.
A coordinate is then described by the three remaining relative
center letters, a type in F₃³. Thus there are 27 types. Deleting any
three occurrences of the same type is safe: on restoration assign
the letters 0,1,2 there. The three coordinates contribute one of
each residue in every rank, and increasing k by one exactly
increases both ends of each allowed interval by one.

More generally a balanced block of 3b coordinates can be removed
whenever the block admits a labeling with b occurrences of each
residue in every row. Restoring it increases k by b and preserves
all inequalities. Use this for distinct balanced triples and for
distinct balanced sextuples. Repeat permitted deletions until none
apply. The order remains positive and congruent to one modulo
three, and the four rows of a residual normalized instance retain
their ranks. The order-one base case is interpreted with k=0.

## The finite residue problem

For three distinct types, a removable triple is exactly an affine
line with direction, up to overall sign, supported on the nonzero
vectors of {0,1}³. To see this, the first row assigns a permutation
of 0,1,2; summing residue labels in each other row forces the type
sum to be zero. A distinct triple of zero sum is an affine line.
Order its points u+zd. Its assignments are a permutation of z and
therefore affine with slope e in {1,2}. In row j they give equal
counts exactly when e−d_j is nonzero. Such a slope exists just when
the nonzero direction coordinates do not mix the two signs. There
are seven such directions with nine lines apiece, giving 63 triples.

For six distinct types, check the 90 assignments containing each
letter exactly twice. Exclude from this sextuple roster any set
already containing a balanced triple, which is pruned separately.
There are 6,858 remaining balanced sextuples. A support can remain
only if it contains none of the 63 triples or 6,858 sextuples.
Enumeration yields the following numbers, by support size 0 through 9:
1, 27, 351, 2,862, 16,038, 63,909, 175,176, 271,836,
154,062, 12,582. No larger support survives.

Every surviving type has multiplicity one or two. Together with
the order congruence this bounds the residual dimension by 16.
There are 31,406,589 residual multiplicity profiles before
symmetry. Translating the type space and simultaneously reversing
the signs of types and the test word preserve the ranks and merely
permute the hue counts in each row. Thus one may retain a smallest
support bitmask from each of these 54-element symmetry orbits and
check every admissible multiplicity on that support.

## Exact replay

`Check.cpp` exhaustively computes the block rosters and checks
582,965 multiplicity profiles on 12,985 representative supports.
It enumerates letter multisets within repeated types and requires
only necessary capacity/deficit conditions before branching. A
global hue rotation permits its first nonempty type to contain
hue zero. All checks pass, covering the exact 31,406,589 profiles.

`Cross.cpp` checks independently. Its triples arise directly from
the affine characterization, and its six-block roster is built by
matching three disjoint pairs of prescribed hue against exact
twelve-bin signatures. It enumerates the supports in reverse type
order using the least forbidden bit. It uses translations only
(no reflection), checks 1,164,839 multiplicity profiles, and
assigns one coordinate at a time. Its only hue convention is
that hue two achieves the larger count in the first row, which a
global hue rotation always permits. Both checkers reproduce the
same support roster counts; neither uses a time-limited optimizer,
a random input sample, or a numerical decision.

Run `bash REPLAY.sh` with a C++17 compiler to rebuild the two exact
calculations. The interval obstruction in
[FLOATING.md](FLOATING.md) is independent of the positive theorem.

For the stated consequence about center classes, retain each
class's first occurrence. There are at most four retained centers;
pad to four if needed. Each retained index is no greater than its
original rank, so its verified inequality is strong enough at the
original rank. Later occurrences have weaker tolerances and global
letter shifts do not change the maximum over hues.
