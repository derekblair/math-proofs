# Exact pure-state thresholds with matroid-constrained survivor sets

Let the receiver and the independent uniform pure binary side states
be as in the [heterogeneous threshold](README.md), except that
the allowed sets of bits left unrevealed are the bases of a
rank-k matroid on the n coordinates. Equivalently one may constrain
the queried sets to be bases of the dual matroid. Write r for the
survivor rank function and s_i=−log₂((1+c_i)/2). Perfect guessing
is possible exactly when

```text
s(A) + r([n]∖A) ≥ k   for every A⊆[n].
```

The same result holds for fully interleaved choices with those
allowed terminal sets, by the exact sequential equivalence:
an allowed base can always be queried after its complement
has been selected, with no answer-dependent scheduling needed.

## Necessity and the capacity point

In the support-function test take f to be the indicator that all
bits in A are zero. For a survivor set C its exact maximized
expectation is 2^(−|A∩C|), by making every unrestricted bit zero.
The smallest |A∩C| over bases equals k−r([n]∖A), because an
independent set of maximum size in the complement extends to a base.
The product law has expectation 2^(−s(A)), proving necessity.

Under the displayed condition there exists a point x of the matroid
base polytope with x_i≤s_i coordinatewise. For a short proof,
maximize x([n]) over 0≤x≤s and x(A)≤r(A) for every A.
At a maximizer each coordinate below its capacity must belong to
a tight rank set, otherwise it could be increased slightly.
Tight rank sets are closed under union by submodularity of
r and modularity of x. Let T be their union (the empty set is
tight). Every coordinate outside T is at its capacity; hence
x([n])=r(T)+s([n]∖T)≥k. Also x([n])≤k, so equality holds.
By the [matroid rank description of its polytope](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Edmonds1971.pdf)
this is a point in the convex hull of the bases.

## Rounding along the base polytope

The same coordinate-sorting dual reduction as before applies to
each allowed survivor set, not just an unrestricted family.
It is therefore enough to bound expectations of coordinatewise
decreasing test functions. Replacing s by x increases all
zero probabilities, so can only increase such an expectation.

If x is not already a vertex, choose an edge direction of its
minimal face, which is a positive-dimensional polytope. Every
matroid base edge is parallel to e_i−e_j by
[Gel'fand–Goresky–MacPherson–Serganova](https://www.math.ias.edu/~goresky/pdf/combinatorial.jour.pdf).
Because x is in the relative interior of its minimal face, the
line in that direction meets both sides of its boundary at
positive distances. Randomly move to those endpoints with mean x.
Their face dimensions are strictly smaller. Only coordinates i,j
change, with x_i+x_j fixed in each branch.

For the corresponding zero probabilities 2^(−x_i),2^(−x_j),
the product is fixed and both coordinate means can only increase
by convexity of exponentiation. Exactly the same four downset
inequalities for the two bits then show that no decreasing
function loses expectation. Iterate on each resulting face.
The terminal vectors are indicators of **allowed** bases, with
fair bits on those bases and deterministic zeros elsewhere.
The original expectation is bounded by the mixture's and hence
by the maximum over these bases. Dual separation establishes
feasibility. Capacities need hold only for the starting point,
not for each individual rounded vertex.

## Arbitrary set systems need not satisfy this criterion

On four coordinates allow only survivor sets {1,2} and {3,4},
which are not the bases of a matroid. Set all zero probabilities
to 7/10. All the analogous subset inequalities hold:
if a=|A∩{1,2}| and b=|A∩{3,4}|, then (7/10)^(a+b)≤2^(−min(a,b)),
since (7/10)²<1/2. Nevertheless use the decreasing event that
neither pair is 11. Each admissible uniform survivor law has
expectation at most 3/4; the product law has
`(91/100)^2=8281/10000>3/4`. Thus perfect guessing is impossible.
The matroid exchange structure is material to sufficiency.

Exact finite controls check capacity points, exchange directions,
termination at bases and the rational separating example.
The combinatorial and quantum equivalence are written proofs.
