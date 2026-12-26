# An exact search for a balanced 9-bit optimum

[Open Problem 1 of Lou–Xu–Wang](https://arxiv.org/abs/2610.17897) asks
whether a balanced 9-variable Boolean function can attain nonlinearity
242. The unrestricted optimum is 242, but the five published
Kavut–Yücel witnesses have no zero Walsh coefficient. This report
tests two ways to construct a balanced optimum from them. It does not
settle the open problem.

A zero Walsh coefficient is equivalent to balance after adding its
linear character to the output. Thus exact tests below look for a
Walsh zero **at any frequency**, while requiring every magnitude to
stay at most 28. This is stronger than testing balance only at zero.

## Small truth-table modifications

For every seed, scan every two-position flip. At each seed peak let
a bit's sign-normalized contribution be its sign times the character
times the peak sign. With 2, 4, or 6 flips, respectively, the sum
cannot be negative at a peak: more than 1, 2, or 3 negative
contributions would increase the peak beyond 28. For four flips this
is exactly the condition that no triple is simultaneously negative
at any peak. For six it is the corresponding condition on every
quadruple. Packed bit masks and increasing-index prefix checks test
these conditions exhaustively, followed by direct Walsh updates on
every surviving set at all 512 frequencies. Odd numbers of flips
make truth weight odd; adding an affine function preserves that
parity, so such modifications cannot yield balance.

| Seed indicator | Legal 2-flips | Legal 4-flips | Legal 6-flips | Any Walsh zero |
|---:|---:|---:|---:|---:|
| 40 | 0 | 45 | 120 | no |
| 32 | 0 | 45 | 120 | no |
| 56 | 0 | 45 | 120 | no |
| 48 | 0 | 0 | 0 | no |
| 64 | 0 | 0 | 0 | no |

Here “legal” means all Walsh magnitudes remain at most 28. In all
495 legal cases the xor of all flipped inputs is zero, so the
mod-8 Walsh residue remains constant. No candidate from this
five-seed family and its extended-affine orbit can reach a balanced
242 function in fewer than eight truth flips.

## Recombining eight-variable affine restrictions

Extract both 8-bit restrictions for each of the 511 nonzero linear
input forms on each of the five seeds. Parameterize each restriction
by omitting the highest pivot coordinate and recomputing it from the
linear form and the affine offset. The 5,110 tables have distinct
absolute Walsh spectra. Compute all magnitudes by standard
integer Hadamard butterflies.

For a concatenation of two 8-bit restrictions with spectra (A,B),
modulating the second input by a linear output character shifts its
Walsh index by (u). This produces two scalars
(A(a)+B(a+u)) and (A(a)-B(a+u)) for each (a).
Their maximum magnitude is (|A(a)|+|B(a+u)|), and one is zero
exactly when the two component magnitudes are equal. Thus signs do
not matter for this first test. Independent input translations and
constant output complements are also harmless. Arbitrary relative
linear coordinate changes inside the two restrictions are **not**
included.

All 13,058,605 unordered choices of two magnitude spectra,
allowing pairs with repetition, were screened. For each pair,
all translations are checked except those failing the cap at the
first chosen peak. The remaining 611,430,898 translations produce
2,564 candidates with maximum 28: the 2,555 original pairings
plus nine nonzero relative modulations of pairs from the
indicator-64 witness. Not one has equal magnitude in any matched
position; the smallest gap is four.

This is an exact finite search, not a Lean proof, a new nonlinearity
record, or an exhaustive search of all 8-bit functions or all
relative affine coordinate changes.

## Repairing a near-feasible recombination with one flip per half

Flipping one truth sign in a slice changes each Walsh coefficient by
2, and its magnitude by exactly 2 here since the unflipped
coefficients are divisible by 4. So a pair can be repaired by one
flip in each half only if each unflipped magnitude sum is at most
32. At a sum of 32 both magnitudes must decrease; intersect the two
sets of possible truth positions independently over all such
frequencies. At a sum of 28 they may not both increase, so fixing
the flip in one half produces an intersection of permitted flips
in the other. Sums of at most 24 need no further test. We evaluate
all full Walsh coefficients again on any surviving pair of flips.

Out of 1,252,149,549 frequency translations passing the first
cap-32 test, 1,314,148 branches die specifically at the requirement
that both magnitudes decrease. Only the 2,564 original cap-28
pairings reach the final test, and none of those can be flipped once
in each half while retaining the cap. This is an exhaustive check
of the one-flip-per-half repair within the translated-slice model;
it does not rule out larger edits or a different slice family.

We also tested putting **both flips in the same half**, in each
possible half. At a raw sum of 32 the chosen half's magnitude
must decrease by 4, so both selected truth signs must contribute
in the same direction as its raw Walsh coefficient. At a raw sum
of 28, two flips cannot both increase a nonzero magnitude. When
that half's coefficient is zero, their signed contributions must
cancel. As above, sums at most 24 are safe. Among the same
1,252,149,549 translations, 481,938 branches die early because
neither half can supply the two required corrections. Only the
same 2,564 original cap-28 pairings reach the final test, and
none permits two flips in one half. Taken together, the two
searches rule out repairing these specific recombinations by
any two distinct truth flips. Single flips make the full truth
weight odd and cannot yield a balanced function.
