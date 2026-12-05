# Two barriers around the RM(1,11) construction

**Scope.** The published lower bound 996 for maximum 11-variable Boolean nonlinearity is unchanged. These are exact obstructions for two construction routes, not an upper bound on RM(1,11), a cryptographic security claim, or a Lean verification.

The starting function is the Kavut–Yücel nine-variable nonlinearity-242 witness ([original paper](https://doi.org/10.1016/j.ic.2009.12.002), truth table reprinted in [Hou–Sabo–Slaughter, §6](https://arxiv.org/abs/2611.00070)). Its four signed copies in direct sum with the two-variable bent function give the documented nonlinearity-996 witness. The replay recomputes all 512 Walsh coefficients by direct integer character sums. It finds 210 frequencies P with absolute Walsh coefficient 28.

## 1. Two shifted copies already block an improvement

Write any 11-variable Boolean function as four 9-variable slices. At each nine-bit frequency their Walsh values v form a vector, whose four Hadamard sums are the full Walsh coefficients at that frequency. For any two different slice indices i,j,

    |v_i| + |v_j| ≤ ||H₂ v||∞.

Indeed choose the signs in the inverse transform to realize the left side. The sum of the two signed columns of H₂ has two zeros and two entries of magnitude two. The inverse factor 1/4 gives the inequality.

Changing a slice by input translation, adding a linear form, or flipping its output changes only signs and a frequency translation of the peak set. The exact overlap of P and P translated by d is at least 64 for all 512 choices of d. Hence **any two slices from this family force full Walsh maximum at least 56**, even when the other two slices are completely arbitrary. Arbitrary independent linear changes of input coordinates are not included in this claim.

## 2. Fewer than 19 truth-bit changes cannot beat 996 near the direct sum

Start from the direct sum f(x)+b(y), where b is the two-variable bent function with sign vector (+,+,+,−). Let S_i be the flips in slice i. At a peak a define

    t_i(a) = Σ_(x in S_i) sign(W_f(a)) (−1)^(f(x)+a·x).

The Walsh magnitudes can drop below 56 only if the four corresponding signed flip adjustments are each at least 1. Conjugating H₂ by the bent sign diagonal gives a matrix of signs with exactly one minus sign in each row and each column. Its score rows are Σ_i t_i−2t_j, one for each j. Adding the two rows whose negative positions lie outside a given pair yields t_i(a)+t_j(a)≥1 for every pair and every peak.

The replay gives a nonnegative integer dual vector u on the 210 peak constraints, with total mass 5D and maximum column score D. This implies that every pair of slices needs at least five flips in total; if their flip counts have the same parity, the constraint sum is even and at least two, requiring ten flips. Moreover, equality at five requires every used column tight and every supported peak to have exactly two negative contributions among the five. A 2+3 meet-in-the-middle over the 86 tight columns checks all such candidates with multiplicity at most two. There are six candidates; all fail at least one of the full 210 peak constraints, each with signed sum −5 somewhere. Thus opposite-parity pairs require at least seven flips.

To exclude total size at most 18: if all four slice parities agree, or split two and two, disjoint same-parity pairs already require 20. If three are even and one odd, the even triple has total at least 16; total at most 18 forces triple size 16 and odd size 1. An even layer then has size at most four, violating the seven-flip opposite-parity pair bound. If three are odd and one even, the only remaining size pattern is (5,5,5,2) in that order: the odd triple requires at least 15, and with an unchanged even slice it would require at least 21. For pattern (5,5,5,2), every pair in the odd triple is tight in the dual. Solving the three pair equalities makes each of its layers attain supported peak sum 1, using only tight columns. Each layer therefore belongs to the six five-flip candidates above. At its −5 peak, a second five-flip layer can supply at most +5, violating the pair inequality. This excludes the pattern.

The [standalone replay](check-rm11-seed-barriers.py) checks the Walsh table, all translations, the exact dual, and the six candidate multisets with no scipy or sympy dependency. The dual search used an LP only to propose the certificate. The lower bound on edit distance applies to this seed, not to all 11-variable functions. Whether any more distant construction improves 996 is open.
