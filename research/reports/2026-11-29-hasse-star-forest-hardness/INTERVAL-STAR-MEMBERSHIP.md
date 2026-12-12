# Matching membership on the promised interval-star normal form

The hardness reduction yields a restricted query family. This note
gives the reverse FPT Turing reduction for that family, parameterized
by the number K of the *supplied* anchors. Specifically, the input
includes its normal-form description: a chain of K anchors, optional
private padding predecessors below each anchor, and roots with free
private predecessors, one prescribed lower anchor and one prescribed
upper anchor (or the virtual cap 1). The item weights d are the
positive integer sizes of the corresponding star gadgets and are
part of an explicitly represented n-element poset. This is not a
membership claim for unrestricted star-modulator posets or Hasse
treewidth.

For each interval (i,j), with j possibly K+1, multiply its factors
into the one-variable polynomial

    F_(i,j)(z) = product_(items on the interval) (1−z^d).

Write c_(i,j)(h) for its coefficient at h, and β_t for the total
size of items with end at most t as in [the main proof](README.md).
The univariate polynomials have degrees at most n and can be
multiplied by exact coefficient arrays in polynomial time. By
regrouping the exact expansion from the main proof, the volume
times the item-size product is

    sum_h  [ product_(i,j) c_(i,j)(h_(i,j)) ]
           [ product_t 1/(a_t + L_t(h)) ],

where a_t=t+β_t+sum_{i≤t}D_i and
L_t(h)=sum_{i≤t<j}h_(i,j). Every coordinate h ranges from zero
to its own polynomial degree. Since an interval either ends
at or before t, crosses t, or begins later, the denominator
a_t+L_t(h) is a positive integer at most n.

Fix a prime p>n. Work modulo p with all reciprocal terms
well-defined; only these explicit integral denominators
are inverted. Construct a finite factor problem:
- A variable h_(i,j) has domain from zero to the degree of
  F_(i,j), and has unary weight c_(i,j)(h_(i,j)) modulo p.
- Rather than summing the same interval again at every cut,
  recover each ordinary-coordinate exponent E_t. An interval
  of total size D contributes h to its start exponent and
  D−h to its end exponent, if that end is a real anchor.
  Initialize the exponent with the corresponding padding count,
  and sum the incident contributions using ternary relations
  prev + h = next or prev + (D−h) = next. Each interval is
  used at most twice across the entire system.
- Set Q_0=0 and impose Q_t=Q_(t−1)+1+E_t by a ternary relation.
  Give Q_t the unary weight Q_t^(-1) modulo p. All exponents and
  running sums take values in [0,n].

All auxiliaries are determined by the h values, and there are
only O(K²) factors of arity at most three.
Replace every weight
by its integer residue in [0,p−1], and take a graph with one color
per factor. A vertex of that color is a satisfying local tuple
and one of as many distinguishable copies as that tuple's weight.
No vertex is made for weight zero. Two vertices of different
colors are adjacent exactly when their local assignments agree
on all shared variables. Selecting one vertex of each color is
then equivalent to a globally consistent assignment together with
independent choices of the weight copies. Thus the literal
multicolored clique count modulo p equals the displayed normalized
volume residue. Multiply by n! and divide by the item-size product
in the field to recover e(P) modulo p. Since p>n, these scalars
also are units.

There are polynomially many suitable primes with product >n!;
for example use the prime product bound in
[Eiben et al., Fact 1](https://doi.org/10.4230/LIPIcs.ESA.2016.39)
for n≥4, and check smaller n directly. All those primes are
polynomially bounded, so the copies give only a fixed polynomial
factor in graph size. Use a standard polynomial-time Chinese
remainder algorithm to recover e(P) between zero and n!.
Each clique query has O(K²) colors and size f(K)·poly(n).
The normal form is therefore #W[1]-complete under FPT Turing
reductions, using the exact hardness result for the same
promised family. This is Turing completeness, not parsimonious
completeness or direct machine-definition membership. The
membership proof is written mathematics with an exact replay;
it is not a new complete Lean theorem.


The Turing qualification is essential for a direct parsimonious
comparison with ordinary bounded-parameter #Clique. For K=1
and n−1 padding labels, the count is (n−1)!, but a bounded-color
clique query of polynomial size has only polynomially many
colorful cliques. That observation does not rule out metric
reductions with arithmetic postprocessing.
