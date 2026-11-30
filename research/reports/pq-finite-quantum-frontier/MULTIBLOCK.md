# Exact perfect-guessing frontier for independent pure binary side information

This is an ideal information-theory statement, not a protocol,
implementation, or claim about an existing encryption system.
There are n independent uniform classical bits, recorded by pure
side-information pairs with overlaps c_i∈[0,1]. One may jointly
process the side registers, choose exactly t indices to learn
classically (one subset chosen before any of these bits is learned),
then guess every other bit. Assume every size-t subset is allowed
and set k=n−t, p_i=(1+c_i)/2. The following thresholds concern
success exactly one.

* **Identical overlaps, any budget.** If c_i=c, perfect guessing is
  possible exactly when `c ≤ 2^(t/n)−1`, equivalently
  `p^n ≤ 2^(−k)`.
* **Unequal overlaps, all but one revealed.** For k=1, perfect guessing
  is possible exactly when `∏_i p_i ≤ 1/2`.
* **Unequal overlaps, one reveal.** For t=1, perfect guessing is possible
  exactly when `∏_i (1+c_i) ≤ 2`.
* For unequal overlaps with 1<k<n and 1<t, the finite feasibility formulation
  below is exact; no single numerical cutoff is asserted here.

The total subsets may be selected adaptively from joint quantum side
information, but there is no additional interleaved reveal schedule
in this theorem. The case t=0 reduces to the usual perfect
discriminability requirement; t=n is trivial. The two-block case
and the exact nonperfect success curve for equal overlap are in
[PURE-BINARY.md](PURE-BINARY.md).

## Exact finite feasibility

Choose the phase basis `sqrt(p_i)|0> + (−1)^x sqrt(1−p_i)|1>`.
Independently flip each phase to twirl the coarse measurement effects
M_I: uniform prior and relabeling of all bit values guarantee no loss
of success. The effects become diagonal, (m_I(z)) on basis string
z. Define the product basis probability (P(z)) and (w_I(z)=P(z)m_I(z)).
Then (w_I) are nonnegative and sum pointwise to P.

For a fixed chosen I and revealed bit values, two distinct unexposed
strings have a post-filter cross inner product equal to the nontrivial
binary character of their difference averaged against the marginal of
w_I on the unexposed basis coordinates. The phases on revealed
coordinates cancel. Perfect discrimination is equivalent to all these
cross products vanishing, including branches of zero probability.
Necessity follows because a perfect set of post-reveal effects
annihilates all wrong input vectors; their sum is M_I. Sufficiency
uses a Lüders filter and orthogonal discrimination. By Fourier
inversion over the binary cube this is equivalent to a uniform
unexposed marginal on its k coordinates, with mass `Σ_z w_I(z)`.
Subject to sum_I w_I=P, these are finite linear feasibility conditions.
Their converse realizes the coarse effects by (m_I(z)=w_I(z)/P(z))
on nonzero basis weights; zero-weight coordinates can be filled
arbitrarily with a legal resolution of identity.

Every atom z contributes at most (2^{-k}) times total mass in each
subdistribution, so (P(z)≤2^{-k}) is always necessary. The heaviest
atom has mass `∏ p_i`.

## Identical overlaps: the atom bound is sufficient

Let q=1−p, and let H∼Bin(n,q) be the Hamming weight of the required
product basis string. By coordinate-permutation symmetry it suffices
to take I uniform among size-t sets. Given I, a uniform marginal on
the k unexposed coordinates has weight K∼Bin(k,1/2). Any valid joint
sample then requires (K≤H≤K+t).

Conversely suppose we have a coupling of the two weight variables
satisfying those inequalities. Draw I uniformly independent of the
coupled weights, then a uniform K-subset of its complement to hold
ones and a uniform (H−K)-subset of I to hold the other ones. The joint
string is permutation invariant and its Hamming weight has exactly
the product law, hence its full marginal is P. Conditional on any I,
its unexposed bits are uniform, as required.

Both inequalities can be satisfied simultaneously by inverse-CDF
coupling if (K≤_{st}H≤_{st}K+t). The right dominance is automatic:
compare n independent Bernoulli(q) bits with n fair bits, then bound
the sum of the last t fair bits by t. For the left, on h=0,…,k
the ratio (P(H=h)/P(K=h)) starts at (2^k p^n≤1), and each
successive ratio quotient is ((q/p)(n-h)/(k-h)), a nondecreasing
function of h. Hence the ratio crosses 1 upwards at most once.
Beyond k only H can have mass. Summing gives (F_H≤F_K):
before the crossing all differences of point masses are nonpositive,
and after it all remaining differences are nonnegative with total
difference zero. This proves the needed stochastic ordering. For
q=0 the stated condition only permits k=0; that trivial boundary
avoids a zero ratio quotient. The case t=0 also follows directly.

## Unequal overlaps: one unexposed bit

If the largest atom of the basis distribution has mass at most 1/2,
lay out all atoms as consecutive disjoint arcs of these lengths on
a circle of circumference one. Pair each point with its antipode.
Arcs have length at most 1/2, so except for boundary points a pair
always belongs to two different atoms. Assign the pair to the
smallest coordinate where the two atom labels differ; this rule is
invariant under swapping antipodes. Collect the pieces assigned to
each coordinate as its w_I, with I the complement of that coordinate.
The two bit values have equal mass there because antipodes swap
them and preserve length. The pieces of each atom sum back to its
mass. This is the desired feasible decomposition for an arbitrary
basis probability distribution, not just a product. The atom
necessity above completes the proof.

## Unequal overlaps: one revealed bit

In the Fourier expansion
`P(z)=2^(−n) ∏_i (1+c_i χ_i(z))`, all coefficients of nonconstant
binary characters χ_D are nonnegative. Their sum is
`∏_i(1+c_i)−1`, at most one under the atom bound for t=1.
Assign each nonempty D to any coordinate j∈D and write a_j for
the sum of coefficients assigned to j. Choose nonnegative λ_j≥a_j
summing to one. For I={j}, let

```text
w_{I}(z)=2^(−n) [λ_j + Σ_{D assigned to j} (∏_{i∈D} c_i) χ_D(z)].
```

These tables are nonnegative by the triangle inequality, and sum to
P. Each nonconstant term in table j cancels when summing over z_j,
so the remaining marginal is uniform. This proves sufficiency for
arbitrary unequal overlaps when one reveal is allowed. A useful
sufficient condition for intermediate t is a partition into t
nonempty coordinate groups with product `∏(1+c_i)≤2` in every
group; apply the one-reveal strategy independently in each group.
Such a partition is not necessary, as the identical-overlap result
already shows.

## Verification and limits

The exact replay uses rational binomial masses, exact common-quantile
couplings, and explicit unequal-weight arc pairings. The finite
inequalities in Lean do not formalize the full operational quantum
to classical equivalence or Fourier calculation. This research
does not evaluate or undermine any particular deployed KEM. True
interleaved reveal choices and unequal overlaps at intermediate
budgets are distinct questions. No priority claim.
