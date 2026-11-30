# Polylogarithmic loss really occurs in minimum NFA ambiguity

The [rational polynomial classification](../bounded-word-polynomial-classification/)
bounds a minimum of degree α between n^α divided by a polylogarithm
and O(n^α). The lower polylogarithmic factor cannot in general be
removed, even for one fixed ordinary binary automaton with no ε
moves or parallel transitions.

**Explicit integer-degree family.** For each integer b≥2 there is
a binary NFA whose least positive accepting-run count at exact
length n satisfies, with L=log₂ n,

```text
m_b(n) = n^b/(bL)^(b−1) *
         [1 + (b−1)log₂(L)/L + O_b(1/L)] .
```

**Arbitrary large log loss.** For each rational α>1 and rational
γ≥α−1, there is a fixed ordinary binary NFA with minimum count
asymptotic to a positive constant times n^α/(log₂ n)^γ
at every sufficiently large exact bit length. This is a lower
realization statement, not a classification of all logarithmic
corrections or a proof that every minimum has a log-power equivalent.

## Direct binary score

The accepted words are 0^(s₁)1 ··· 0^(s_K)1, with s_i≥1.
Choose one disjoint branch on first input:
* the baseline branch validates this syntax and doubles at each
  delimiter, giving 2^K runs;
* the selector branch chooses one block and puts each of b labeled
  slots on one of its zero positions. Repeats are allowed. On each
  zero choose a subset of the still unassigned slots, stored in a
  finite mask; require all assigned before that block's delimiter.

No ε moves are needed: the first zero of each block is recognizable
from the initial or prior delimiter state, and simultaneously dispatches
and stores its chosen mask. Choices give distinct target states.
The baseline doubles into two copies of its after-delimiter state;
a subsequent deterministic merge preserves distinct runs.
The total count is exactly 2^K+Σ s_i^b. For each fixed K, by strict
convexity it is minimized at sizes differing by at most one.

Let n be the total bit length. If K~bL, the balanced power sum is
`(n−K)^b/K^(b−1) (1+O_b((K/n)^2))`, by Taylor expansion and
cancellation of the sum of the rounding deviations. Choose
K=⌊bL−b log₂ L⌋ to make 2^K a lower-order term and give the
leading upper bound. For an exact minimizer, this upper bound
and 2^K imply K≤(b+o(1))L. The balanced power lower bound then
proves the matching leading term, and also K~bL: a fixed smaller
ratio would violate the established upper bound.

For the displayed logarithmic correction, let g(K) be the exact
balanced power sum. Uniformly for K~bL,
`g(K)−g(K+1) = (b−1)n^b/K^b (1+O_b(1/K+K/n))`: subtract
the continuous expressions (or apply the mean-value theorem)
and use that their rounding errors are smaller than this difference.
At a minimizing integer K, the two neighboring comparisons give
g(K)−g(K+1)≤2^K≤2[g(K−1)−g(K)].
Thus K=bL−b log₂ L+O_b(1). Substitute into the balanced
power sum; the exponential contribution is O_b(1/L) relative
to the leading term. This proves the stated correction.
No choice of a constant times n^b can approximate it from below.

## Tagged control for rational degrees and log powers

Take an ordinary binary child automaton whose exact-length minimum
is g(s)∼C s^α/(log₂ s)^γ₀ with α>1, γ₀≥0. For γ₀=0 every rational
α>1 is supplied by the [polynomial spectrum](../bounded-word-polynomial-spectrum/).
Take a control automaton whose length-K minimum is
`2^(K^δ(1+o(1)))` for a rational δ∈(0,1], from the
[stretched spectrum](../bounded-word-rational/). Both languages
have accepted words at every sufficiently large length.

Write an outer word as K nonempty child words, each ended by a
delimiter tagged by a control input bit. The four tokens are the two
child bits and two tagged delimiters. A deterministic verifier,
obtained by subset construction for the child and control supports,
checks that every block is accepted by the child and that the
delimiter tags form an accepted control word. It contributes no
multiplicity. One disjoint NFA branch simulates the control only on
delimiters (ignoring child bits); another selects exactly one
child block and simulates its NFA, ignoring other block contents.
These choices dispatch on actual letters with no ε moves. The
count is the control count plus the sum of the child counts.
This is independent minimization of block lengths and tag values
at fixed K. A fixed two-bit code and one optional terminal zero
yield all large bit lengths, with exact token length m=⌊n/2⌋.
An intermediate half-token state is not accepting, so the padding
does not introduce a second parse.

Set L=log₂ m. For any fixed 0<ε<1 choose
K=⌊((1−ε)α L)^(1/δ)⌋, a control word minimizing at that K,
and almost equal child lengths summing to m−K. The control
term is negligible against m^α divided by any fixed log power,
and g(s) has the claimed asymptotic uniformly on these two
large child sizes. Letting ε decrease to zero gives the upper
leading constant.

For a minimizing word, the control count and the polynomial
upper bound force K≤((1+o(1))α L)^(1/δ).
Discard child blocks shorter than any fixed s₀, losing at most
s₀K=o(m) symbols. On the remaining blocks g(s) is at least
(C−ε)s^α/L^γ₀, because log₂ s≤L and s₀ can be made sufficiently
large. Jensen, with no more than K terms, bounds their sum from
below by (C−ε)(m−O(K))^α/[K^(α−1)L^γ₀]. Substitute the K bound
and let ε decrease to zero. This proves the exact token asymptotic

```text
C α^(-(α−1)/δ) m^α / (log₂ m)^(γ₀+(α−1)/δ).
```

The bit-length constant has an additional factor 2^(−α).
In particular take γ₀=0 and δ=(α−1)/γ to realize each asserted
γ; for each fixed α the log loss exponent can be arbitrarily
large across the family. The automata can have exponentially
ambiguous words even though their minimum is polynomial.

## What was checked

The independent replay adds 32,764 literal comparisons and exact short
balanced and tagged-control composition checks. The direct binary transition relation and the balanced
composition optimum were replayed on exact counts.
Lean checks the square-case exchange and Cauchy inequalities,
not the general asymptotic theorem. Prior exact results concern
the minimum, unlike the classical [maximum ambiguity theory](https://www2.in.tum.de/bib/files/Weber91Degree.pdf).
The tagged construction and graded asymptotic are written proofs.
No priority or full Lean claim; direct Google was unavailable.
