# A consecutive two-thirds obstruction in an actual poset with tied majority classes

This example has three **consecutive** elements x,z,y in a weak majority order,
with Pr(x<z)=Pr(z<y)>2/3 and 1/2<Pr(x<y)<2/3. Every other element is either
strictly majority-before all three or strictly majority-after all three. The
strict majority relation is a total order on 13 tie classes. All of its ties
are between cloned leaves within the same class, not across the triple.

Consequently, simply choosing consecutive endpoints in an order compatible
with strict majority does not make two-thirds preference transitive.
This is **not** a counterexample for a strictly transitive majority tournament
on all elements, or to the adjacent balanced pair property: the twin groups
already give balanced adjacent pairs. It is not a counterexample to the
1/3–2/3 conjecture. Without the consecutive condition, nontransitivity at
this threshold follows from [Fishburn (1986)](https://doi.org/10.1016/0095-8956(86)90027-4).

## The poset and exact result

Take roots L,x,z,y,R, with just L<x and y<R between roots. Attach the listed
numbers of lower and upper leaves to each root, with no other relations except
transitive closure.

| root | lower leaves | upper leaves |
|---|---:|---:|
| L | 604 | 851 |
| x | 0 | 6 |
| z | 1399 | 1399 |
| y | 6 | 0 |
| R | 851 | 604 |

There are 5,725 vertices. The two short probabilities are
0.6667636656400249... and the outer one is 0.6666274626332394...
The two short probabilities agree by reversal swapping x with y, L with R,
and the two sides of z. The strict order on classes, with minus/plus denoting
lower/upper leaves, is

    L− < z− < y− < R− < L < x < z < y < R < L+ < x+ < z+ < R+.

For each distinct class pair a single comparison of labeled representatives
suffices by permuting leaves of each type. Different leaves of one type
tie exactly by exchanging those two labeled vertices.

## Counting

Uniform coordinates on the order polytope induce a uniform linear extension
by sorting: all valid permutation simplices have equal volume. Conditional on
the distinguished-root coordinates, a lower leaf contributes a factor t from
its root's lower interval and an upper leaf contributes 1−t. To count the
comparison to a specified leaf, remove that one leaf from the independent
factor and insert it as a new distinguished vertex with its defining arrow.
Then add the tested arrow and integrate.

Integrate roots in their allowed orders. For a subset of roots already
integrated, the polynomial degree D is their count plus the total of their
attached leaf counts. Use the basis t^j(1−t)^(D−j)/(j!(D−j)!). A root with a
lower and b upper leaves multiplies by t^a(1−t)^b/(a!b!), which shifts
basis index j to j+a with multiplier choose(j+a,a) choose(D−j+b,b).
Integrating a basis term of degree d from 0 to T gives the sum of the
degree d+1 basis terms at T with indices j+1 through d+1: differentiate
this sum and the intermediate terms telescope, leaving the integrand,
and the sum vanishes at 0. Thus integration on the shifted row is a running
prefix sum. Sum allowed transitions over subsets; the full subset evaluated
at T=1 is its last coefficient. It equals the labeled extension count
divided by the product of factorials of the leaf multiplicities. Pulling
a representative out of a group of size g divides that factorial product
by g, so multiply the normalized denominator by g for that comparison.

For a second, independent computation of the two threshold margins, use
the disjoint components. In the left component L has fixed rank 605,
and ranks of x have integer weights choose(1463−k,6) for
606<=k<=1457. This counts the ways to choose the seven slots for x and
its six successors after L when the first chosen slot is k. The y-rank
distribution is its reversal, and z has fixed rank 1400 in its own
component. Conditioned on the internal rank, its time coordinate is the
corresponding order statistic of as many independent uniform coordinates
as there are vertices in the component. The components are independent.
Multiply the binomial cumulative polynomial of the first coordinate by
the beta density polynomial of the second, and integrate each monomial
with the exact factorial beta integral. The two reduced fractions agree
exactly with the first method.

## Replay and scope

Run `bash verify-isolated-majority.sh` (C++17, GMP and Python 3).
The C++ check tests all 78 cross-class comparisons and the two margins;
Python independently checks the margins with exact rank-mixture convolution.
[Lean](IsolatedMajority.lean) defines the poset, proves its three targets
incomparable and kernel-checks the integer margins with no axioms.
The independent packed rank replay in the same file uses `native_decide`
and thus trusts Lean's compiled evaluator for that replay. The counting
bijections and all 78 majority comparisons are not end-to-end formalized.
