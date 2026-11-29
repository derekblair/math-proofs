# Counting linear extensions in FPT time by modular width

**Written theorem.** Let P be an explicit finite poset. Compute its
canonical modular decomposition. For each prime quotient, take the vertex
cover number of its undirected Hasse graph, and let h be the maximum
over all prime quotients (zero if there are none). The exact number of
linear extensions can be computed deterministically in f(h) n^O(1)
bit time by the coefficient algorithm in [the companion report](README.md).
In particular this is FPT in modular width, the largest size of a prime
quotient, rather than only polynomial time for each fixed modular width.
The equal-parameter variants for exact rank, unrank and uniform sampling
follow by first-element conditioning. The oracle here is the actual
multivariate coefficient evaluator, not an unweighted counter on a
vertex-expanded quotient.

## Context and scope

[Dien and Peschanski, SYNASC 2023](https://doi.org/10.1109/SYNASC61333.2023.00015)
give an O(n^(k+1)) algorithm for modular width k and introduce a finer
BIT-width. No improvement for BIT-width is asserted. [Egas Santander,
Santoro and Smith](https://arxiv.org/abs/2601.14482), Lemma 4.2, give
the modular factorization and special structured quotient formulas.
The factorization itself is not new and goes back at least to
[Habib and Möhring, Proposition 3.4](https://doi.org/10.1016/0012-365X(87)90006-9). [Koehler](https://arxiv.org/abs/1710.04333)
establishes that the strong modules of the strict order and of its
undirected comparability graph coincide; standard polynomial modular
decomposition therefore provides the needed canonical tree.
No priority claim is made.

## Factorization into a weighted quotient

A module is a set of labels all having the same relation to every
fixed external label. Each internal tree node is a poset substitution:
in its quotient Q, letter i denotes the corresponding child module,
and if i<j then every label in child i must precede every label in
child j. Write m_i for the size of child i.

Every extension cuts uniquely into its word of child indices, of
multiplicities m_i, and its ordered extension inside each child. The
valid words have every i before every j for i<j in Q. Conversely, using
the next label of each child when reading its letter reconstructs the
extension. Thus the parent count is the product of the child counts
and the number of those words. A series node uses the unique quotient
word; a parallel node uses the single multinomial coefficient. It
remains to count weighted words on a prime quotient, where child sizes
need not be equal and may be as large as n.

## Mark the two extremes of each cover type

Let C be a Hasse vertex cover of Q, of size c. Using endpoints of a
maximal matching suffices, with c≤2h. For each i in C designate the
first and last letter i as distinguished markers, collapsed to one
marker when m_i=1. Enumerate the at most (2c)! possible orders of the
markers. A marker order is rejected if a first marker is after its
last, or if i<j for core types but the last i does not precede the
first j. A remaining letter of core type i is allowed exactly in
the gaps strictly between its two markers. A letter of a noncore
type v must occur after the latest last marker of a predecessor in
C and before the earliest first marker of a successor in C; use the
unrestricted endpoints if there are no such core constraints.
Reject an empty interval for any type with positive residual count.

These separate interval conditions enforce all comparisons. For two
comparable noncore types u<v, a saturated Hasse chain from u to v
has a core type strictly between them: its first edge touches a
core vertex which cannot equal v. All letters u are then before
that type's first marker, and all letters v after its last marker,
including when the core type has just one copy. Core-to-core and
mixed comparisons were enforced when defining the markers and gaps.
In the other direction, any valid word supplies its actual first
and last markers and a uniquely recovered list of ordinary letters in
each gap. Hence the enumerated cases are disjoint and exhaustive.

There are at most 2c+1 gaps. Types with the same nonempty interval
can be merged into a single interval type: all their constraints
are already captured by the intervals, so after counting the merged
words multiply by the multinomial that assigns original letters to
their occurrences. This is distinct from permuting labelled elements
inside the original children, which was covered by modular
factorization. Zero residual types can be discarded. If no type
remains there is exactly one word for the marker order.
The remaining number of interval types is at most (2c+1)(2c+2)/2.

Let D be the 0/1 matrix indicating allowable interval types per gap
and N their residual multiplicities. The merged count is exactly

    [z^N] ∏_gap (1 − ∑_type D_gap,type z_type)^(-1).

Both matrix dimensions are bounded in c, and the sum of N is at
most n. The companion coefficient algorithm therefore has parameter-
bounded polynomial bit time even when the original child sizes and
prime quotients are large. Summing over marker orders and processing
the O(n) module nodes preserves the same form of running time.
Neither the decomposition nor the cover computations require guessing
a partition with n^{h} effort. With a supplied decomposition, the same
algorithm immediately applies to any valid substitution tree whose
non-series/non-parallel quotients meet the stated cover bound.

## Ranking and sampling

At any feasible labelled prefix, remove it and retain the restriction
of the original decomposition tree. At each surviving node, its
exhausted children are an ideal of its original quotient: if a child
is exhausted, every label in any predecessor child had to appear
before one of its labels. The surviving quotient is therefore an
upper set. Its Hasse arcs are original arcs on surviving vertices and
the original cover restricts. Counts used in each next-label branch
can therefore be obtained by the same algorithm on that fixed
restricted tree. Lexicographic ranking and unranking follow by sums
of branch counts; an unbiased integer rank gives exact uniform
sampling.

## Checks and claims not made

The standalone replay exhausts small closure/size combinations and
compares the marker scheme to a direct word-count recursion, with a
separate literal labelled oracle on small substitutions. Some fixtures
also invoke the companion exact CoMoM/interpolation oracle itself,
rather than only a direct series product. Lean verifies marker comparison preservation, recovery of endpoint
markers, the quotient-prefix ideal property and the local run exchange.
The reduction, modular tree
computation and full machine bound are not completely verified in
Lean. This does not cover arbitrary treewidth, arbitrary numeric
encoding of exponentially large multiplicities, or the modular-width
jump histogram. Indexed primary sources were checked, but direct
Google was not accessible, so priority has not been established.

## Minimum jump score: exact reduced Hasse-cover algorithm

A related optimization result does not require CoMoM. The minimum
jump count and an optimal linear extension can be found in
2^{O(h²)} n^O(1) time for the same maximum Hasse-cover parameter
of prime quotients. Earlier work of
[Habib and Möhring (1987)](https://doi.org/10.1016/0012-365X(87)90006-9)
already gives the lexicographic replacement method and tractability for
bounded decomposition diameter; [Jung and Lee (2003)](https://dml.cz/handle/10338.dmlcz/127804)
describe the replacement and study sharper formulas for special
quotients. Here the contribution is the Hasse-cover running bound
for the reduced optimization and an explicit reconstruction argument,
not the original replacement idea.

At a substitution node, a run is a maximal contiguous block of one
child type in a linear extension. If some type occurs in three or
more runs, take its second run and move it immediately after its
first run. Every label moved past is from a type incomparable with
the moved type: a comparable type cannot have a letter between two
copies of this type. This move preserves internal child orders and
all comparisons. It removes only the two boundaries of the second
run and the insertion boundary after the first run. All three old
boundaries are incomparable; this uses that the second run is not
the last. Therefore no existing bump is lost. Repeating reduces
the total number of runs until every type has at most two.

If the labels in a child form a chain, its two runs can also be
coalesced by the same move. Now at most one old bump can be lost,
on the boundary immediately after the last run. The new internal
seam is a chain bump, so the score does not decrease. New moves
cannot increase the number of runs of any other type. An optimum
therefore exists with chains contiguous and nonchains in one or
two runs.

For child i, let b_i be its own maximum bump count. A nonchain has
b_i < m_i−1: otherwise a total extension with all comparable
adjacencies would make the child a chain. An optimal internal
extension thus has at least one incomparable adjacent pair.
Whenever two runs are requested, split at that nonbump and preserve
all b_i internal bumps. A one-run child always preserves them.
In any global extension the number of actual internal bumps on
child i is at most b_i, since deleting other types can only reveal
additional internal adjacencies.

Now form Q' from the quotient Q by replacing a chain child with one
vertex, and a nonchain child with an antichain of two vertices.
There are no internal bumps in Q'. Every extension in the normal
form projects to an extension of Q' with exactly the same external
bumps: if a nonchain is contiguous, use its two copies side by side;
if split, use one copy at each run. Conversely, any extension of Q'
lifts to the original children by the optimal internal extensions
and the nonbump split just described. It follows that the optimal
number of bumps is exactly b(Q')+sum_i b_i.

Because every projected comparison not covering in Q has an
intermediate type, any Hasse edge in Q' projects to a Hasse edge
of Q. Taking all copies of the original cover therefore gives a
cover of size at most 2c. To maximize bumps in Q', enumerate
the 2^{O(c²)} abstract forced-edge patterns from the
[jump-profile report](JUMP-PROFILE.md), evaluate just feasibility by
path contraction and acyclicity, and maximize the size of a feasible
pattern. The largest size equals the number of actual bumps in an
optimum, since every actual bump set occurs in the enumeration.
A topological order of the selected quotient yields the witness.
This uses no counting oracle. Series and parallel nodes are handled
directly by concatenating child optima (parallel children have no
cross bumps, and every boundary in a series concatenation is a
bump). The finite replay checks the replacement against literal
labelled optima and includes strict examples where forcing every
nonchain module to be contiguous gives a worse answer. It does not
count optimal orders for this larger modular parameter.
