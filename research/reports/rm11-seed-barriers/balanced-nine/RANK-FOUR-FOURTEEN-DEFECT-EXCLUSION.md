# No fourteen-defect candidate in the anisotropic rank-four case

The rank-four, weight-160 profile of Lou–Xu–Wang Open Problem 1
now requires at least **sixteen** defects. This is an exact,
computer-assisted exclusion of m=14, not a solution to rank four
or the broader problem. No Lean or independent review claim.

## Complete normalized enumeration

By the [preceding necessary-condition census](RANK-FOUR-FULL-DEFECT-RANK.md),
the m=14 profile can only have t=1 or 3, with w=0. In particular,
the centered inverse h of the ternary defect spectrum has weight 149.
Its integer inner product with the uncentered inverse H(delta) is
56-3S, where |S| <= 70: the phase table lambda on L is minus
epsilon with t sign flips, so every |H(lambda)/2| <= 2+t <= 5,
and there are fourteen defects. Hence the integer inner product
is in [-154,266].

The defect support has full affine rank eight. Move an affine
basis to (0,e1,...,e8), normalize its signs positive by an affine
character, and enumerate five other distinct columns and their signs.
Permutations of the eight coordinates and of the five columns lose
nothing. Among all joint row/column permutations take a smallest
row-major bit string. Its rows are sorted. Its columns are sorted
lexicographically down their rows, since swapping two columns
that first differ out of order reduces the row-major bit string.
The generator enumerates sorted rows and also enforces this
column rule on each tied prefix. It does not assume these
encodings are unique representatives. Among 166,102,528
enumeration leaves, 713,426 meet the weight and energy tests.

## An unsigned residue polynomial and phase restoration

As in the [twelve-defect exclusion](RANK-FOUR-TWELVE-DEFECT-EXCLUSION.md),
G=Hh is constant modulo eight on every coset of the radical
frequency direction in the original coordinates. An affine
frequency change can permute those cosets and multiply their
values by an affine character.

Here G is odd everywhere. Its bit 1 modulo eight is an
affine Boolean function: in the integer multilinear Walsh
expansion, degrees two and above have coefficients divisible by
four. Negating an odd residue toggles both bit 1 and bit 2.
Thus their XOR C is invariant under all signs, and a single
linear character can restore bit 1 to a constant. Also C is
quadratic: in the integer Walsh expansion, only degrees up to
two matter modulo 8; the next bit carries from summing linear
terms are at most quadratic. The checker reconstructs C by its
first and mixed second differences and verifies that
reconstruction at every point for every table.

The period space of C is the kernel of its polar form intersected
with the directions having zero derivative at zero. The checker
enumerates each four-space in this period space by binary
reduced row echelon form. After the bit-1 restoration, G modulo
eight is constant on its cosets. Any other valid phase differs from
this one by a character constant on each coset, so allowing
arbitrary whole-coset signs is safe for this exclusion.

## Exact coset means and bins

For any possible L from an annihilator direction, the absolute
coset means are the absolute Walsh values of h restricted to L.
The intended restriction is epsilon with exactly one or three
sign flips, so all sixteen means are 2 modulo 4. The checker
allows every such flip set and first matches the absolute
mean multiset. For each remaining pair it tries all matches of
observed cosets to target active frequencies, with either choice
of sign on each coset. For a target coordinate a the mean
must equal H4(h|L)(a) and every centered inverse Walsh
coefficient in that coset must belong to
```
sigma(a)*{-12,-4,4,12} - 3 H4(lambda)(a)/2 .
```
This follows directly from G=sigma(Y+2)-3H(lambda)/2,
with lambda=-h on L for w=0. A perfect bipartite matching
is a necessary condition, even without checking that the
matching is affine.

Of 39,669,883 direction tests, 10,880 pass both the mean
congruence and absolute mean multiset. **Zero** pass the
coset-bin matching. As controls the checker accepts a
constructed histogram matching and rejects a changed mean,
and it compares the quadratic period calculation to direct
translation checks on a deterministic sample.

The published rank-four census therefore leaves only
m in {16,20,24} and t in {0,2,4}. The half-distances
144, 146, and 148 remain necessary possibilities.

## Replay

```sh
g++ -O3 -std=c++20 rank-four-fourteen-defect-generator.cpp -o /tmp/rank4-m14-gen
g++ -O3 -std=c++20 rank-four-fourteen-defect-exclusion.cpp -o /tmp/rank4-m14-check
/tmp/rank4-m14-gen 14 8 | /tmp/rank4-m14-check
```
