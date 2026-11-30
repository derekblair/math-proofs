# Exact pure-phase disclosure: interleaving reveals does not help

This is an ideal information-theory model. It does not implement or
evaluate any deployed encryption scheme. Uniform X∈{0,1}^n is recorded
by a side-information ensemble

```text
|ψ_x> = Σ_z √P(z) (−1)^(x·z) |z>.
```

Here P is any probability distribution on computational basis labels z;
in particular independent pure binary pairs of overlaps c_i have
P(z)=∏_i p_i^(1−z_i)(1−p_i)^z_i, p_i=(1+c_i)/2. The receiver may perform
arbitrary joint quantum operations, query exactly t distinct
coordinates of X one at a time and choose each using all prior results,
and then guess the rest. We compare this with committing to all t
indices before any values arrive; the choice in either model can use
the quantum side registers.

**Theorem.** The optimal success probabilities are exactly equal.
More generally, if an input-independent family of allowed terminal
sets is imposed and every set in that family can be queried by a fixed
schedule, there is no additional gain from interleaving. For a size-t
budget, the common optimum is the following finite maximization.
Split P into nonnegative tables w_I indexed by allowed t-sets I,
with Σ_I w_I(z)=P(z). Put J=[n]∖I, L=2^|J|, and let q_I be the marginal
of w_I on J (subnormalized). The objective is

```text
Σ_I C(q_I),       C(q) = (Σ_z √q(z))²/L.
```

This improves the earlier zero-error feasibility formulation: it
gives the full success value, even for answer-dependent query ordering.

## A reference system and a classical mass accounting

Start in the pure coherent state
`2^(−n/2) Σ_x |x>_X |ψ_x>_E` with untouched mathematical reference X.
Its reference marginal has Walsh-basis diagonal P. Implement a
classical reveal by measuring the selected reference coordinate
computationally and handing the bit outcome to the receiver. This
virtual process has exactly the original success statistics: the
diagonal in the reference basis starts as the actual cq ensemble,
and side-only operations and controlled computational readouts
update those diagonal blocks in the same way.

At each classical history h remove coordinates whose computational
values were already learned; they are fixed on that reference branch.
Let q_h be the Walsh diagonal of the subnormalized reference operator
on the remaining coordinates J_h. A side-only instrument divides
q_h into nonnegative child tables, summing to q_h pointwise. To
query coordinate i, project its reference qubit onto 0 or 1. The
sum of the two children's Walsh diagonals on J_h∖{i} is the marginal
of the parent's q_h on those coordinates: the partial trace over
i is the same in the computational and Walsh bases.

Consequently one can keep classical bookkeeping of the **original**
Walsh label z. Assign it first with law P; when a side action splits
q_h, route the label to its children in the ratios of the split masses
at its active substring. When a query drops a coordinate, route by
the post-answer split ratios at the new substring. A zero-mass
substring is never sampled. Induction gives the correct classical
Walsh marginal for every history. Retain the original z even after
dropping coordinates from its active substring. At the end aggregate
original label masses over all histories with the same set I, obtaining
nonnegative w_I summing pointwise to P and reproducing the final
Walsh marginals. This is a mathematical coupling, not a measurement
of the actual reference in the Walsh basis during the protocol.

For a fixed terminal history with live size L, any final guess outcome
g induces a subnormalized reference operator A_g. Its success
contribution is <g|A_g|g>. If q_g is its Walsh diagonal, expand the
computational basis vector |g> in the Walsh basis and use the norm
triangle inequality on A_g^(1/2)|g>. Since every coefficient has
modulus 1/√L, the contribution is at most C(q_g).
The function C is concave and positively homogeneous: expand the
square, and each cross term is a geometric mean. Thus
Σ_g C(q_g)≤C(Σ_g q_g); the same inequality combines histories with
the same I. This proves the displayed finite objective as an
upper bound for the fully sequential model.

Conversely, use a one-batch diagonal filter with coarse effect
m_I(z)=w_I(z)/P(z) where P(z)>0 (choose any resolution of identity
on unused coordinates). Its Lüders branch, conditioned on the
known bits, is the uniform phase ensemble on the unexposed bits:
grouping the ancillary amplitudes by unexposed basis labels gives
orthogonal vectors with squared norms q_I(z). For normalized weights
v on that branch, the optimal conditional success is
`(Σ√v(z))²/L`. To see this, twirl the POVM by the phase group. The
seed effect has diagonal 1/L and all PSD off-diagonals have modulus
at most 1/L; the rank-one all-ones seed attains that bound on the
amplitude vector. This is the [square-root measurement for a
geometrically uniform ensemble](https://arxiv.org/abs/quant-ph/0005132).
The branch mass times its conditional value is C(q_I).
This proves equality and attainability.

## Consequences and scope

Perfect success occurs exactly when the objective permits uniform
unexposed marginals in all nonzero branches. Thus the earlier
identical-overlap threshold and the unequal-overlap endpoint
thresholds hold even for sequential answer-dependent reveals.
No result is asserted here for mixed-state side information: the matching
lower strategy uses purity and a common phase representation.
Nonuniform secrets, side channels outside the specified ensemble,
untrusted active modifications and deployed protocols are not
covered. For identical independent overlaps the next file gives
an exact linear-arithmetic-time evaluation of the finite optimum.

Local arithmetic and exact finite optimizer replays accompany this
written proof; the quantum/reference and operational equivalence
are not formalized end to end. Related prior work discusses
[post-measurement basis information](https://arxiv.org/abs/quant-ph/0608014)
and [quantum hedging in a different game](https://arxiv.org/abs/1104.1140).
Direct live Google result pages were unavailable; no priority claim.

## Independent pinching bound

There is also a direct converse avoiding the transport optimizer.
A binary computational read has unconditional reference action
`D_i(A)=(A+Z_i A Z_i)/2 ≽ A/2` on any positive branch.
A side-only operation preserves the sum of reference branches, and
the inequality holds for whichever coordinate each branch chooses.
Thus after t reads the reference marginal satisfies
`ρ_t ≽ 2^(−t) ρ_0`, even with answer-dependent choices.
At perfect success the final guess decomposes ρ_t into computational
singleton-supported operators, and its diagonal stayed uniform;
so ρ_t=I/2^n. This gives the largest-atom necessity a≤2^(−k),
where a=max P and k=n−t.

For a quantitative form, take a unit Walsh eigenvector for a. At
each final history and guess, the reference support lies in the
subcube of L=2^k strings consistent with that history. If q is the
mass of the correct string and r the rest, expanding in computational
coordinates and applying the triangle/Cauchy inequalities bounds
the Walsh probability on that summand by
`(√q+√((L−1)r))²/2^n`. Sum, use Cauchy again over histories
and guesses, and combine with pinching to get
`L a ≤ (√G + √((L−1)(1−G)))²`.
If a>1/L, this implies
`G ≤ (√a + √((L−1)(1−a)))²/L`.
For L=2 the bound is exact by [the explicit heavy-atom](IDENTICAL-OPTIMUM.md)
construction. For larger L it is a bound, not asserted tight;
the exact objective above or identical-block majorant handles the
actual optimum. The exact transport replay covers positive
reference branch splitting with nondiagonal Walsh components,
not only diagonal effects or independent P.
