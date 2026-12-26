# Polynomial-time exact decision for matroid-constrained perfect guessing

The [rank criterion](../pq-heterogeneous-matroid-threshold/MATROID.md)
decides perfect guessing in the ideal pure-state model. With rational
zero probabilities 1/2≤p_i≤1 and a matroid rank oracle, it can be
decided in time polynomial in n and the input bit length. The test
does not enumerate quantum states, survivor bases, or all subsets.
A rejection yields a subset certificate verifiable by one exact
rational product and one rank query. This is a decision algorithm,
not a construction or implementation of the optimal measurement.

For the survivor matroid of rank k, put s_i=−log₂ p_i and write

```text
h(B) = r(B) + Σ_{i∉B} s_i − k.
```

This is submodular because rank is submodular and the rest is modular.
Perfect feasibility is equivalent to min_B h(B)≥0, by the prior
proof. The B=[n] test has value exactly zero. While the true
s_i can be irrational, a polynomial number of bits suffices to
solve the decision exactly.

## Certified one-sided precision

Suppose each input denominator is at most 2^b. If h(B)<0, the
rational number

```text
R = 2^(k−r(B)) · ∏_{i∉B} p_i
```

is greater than one and has denominator at most 2^(nb).
Therefore R≥1+2^(−nb), hence h(B)=−log₂ R≤−2^(−nb−1).
For u=2^(−nb) use ln(1+u)≥u/2 (0≤u≤1) and ln 2≤1;
larger R only increases the gap. Exact equality is not
mistaken for a strict violation.

Compute dyadic upper bounds ŝ_i with
0≤ŝ_i−s_i≤2^(−nb−3)/n. Use the exact geometric tail bound
on the series for ln(1/p), with x=(1−p)/(1+p):

```text
ln(1/p) = 2 Σ_{j≥0} x^(2j+1)/(2j+1),  0≤x≤1/3.
```

Use the same series for ln 2 with x=1/3. Its first term is
already a positive lower bound. Interval division yields
certified bounds on s_i; round the upper endpoint upward on
a common dyadic grid. O(nb+log(n+2)) terms and precision
bits suffice because the tails decay geometrically. All
intermediate rational bit sizes are polynomial.

Now minimize `ĥ(B)=r(B)+Σ_{i∉B}ŝ_i−k`. This is an exact
rational submodular minimization (scale by the common power
of two to use an integer oracle). The
[Iwata–Fleischer–Fujishige algorithm](https://arxiv.org/abs/math/0004089)
is polynomial in the value-oracle model. A value query uses
one rank query and polynomial arithmetic. If every h(B)≥0,
every approximation is still nonnegative. If some h(B)<0,
its gap is larger than the cumulative upward error and
ĥ(B) remains negative. Thus the sign test on the exact
integer optimum gives the exact answer. A returned negative
set can also be checked by computing R exactly.

The finite replay verifies directed dyadic intervals and
the exact sign rule on small uniform, partition and binary
linear matroids. Its exhaustive subset minimizer is only
a test harness, not the complexity claim or a substitute
for the cited submodular minimization algorithm. No claim
about mixed states, a deployed system, or first publication.

Lean verifies the bounded-denominator gap and one-sided sign
lemmas. The exact replays pass 22,680 rank/product comparisons
and 38,416 independent small partition-matroid tests; they do not
formalize the logarithm series or full oracle algorithm.
