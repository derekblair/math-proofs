# An exact separation between classical and quantum adaptive disclosure

This is a defensive information-theoretic model, not a deployment,
an attack on any system, or an encryption/KEM construction.
There are two independent uniform binary secrets X and Y.
The side information for each secret is a pure state; the two side
registers are independent conditional on X,Y. The player can process both
registers jointly, select exactly one secret to receive classically,
and then guess the other. Write c₁,c₂∈[0,1] for the pure-state overlaps.

**Perfect-guessing threshold.** The optimum is 1 if and only if

```text
(1+c₁)(1+c₂) ≤ 2.
```

**Identical-pair optimum.** If c₁=c₂=c, the optimum, even allowing
arbitrary quantum instruments, is

```text
G(c) = 1/2 + sqrt(1/4 − h(c)^2),
h(c) = max(0,(c²+2c−1)/4).
```

In particular with c=1/3 each block alone has binary guessing probability
g=(1+sqrt(8/9))/2<1. The optimal classical side observations with the
same two blockwise guessing probabilities can reach only
1−2(1−g)^2<1, by the [finite classical frontier](finite-frontier.md).
The joint quantum instrument reaches exactly 1. A finite-alphabet
classical extremizer cannot be substituted for general quantum side
information, even for two equally likely bits and one classical reveal.
For r independent copies with a policy of exactly one reveal from each
disjoint pair, the same marginal constraints give classical optimum
`[1−2(1−g)^2]^r`, while the quantum protocol succeeds with probability
one on all 2r bits. The factorization is exact: classical pointwise
maximization separates over pairs, and the side observations are
independent. This amplification uses the per-pair cap, not a pool
allowing arbitrary reallocations.

## Exact optimization interface and symmetries

For each reveal choice i and revealed value x, represent the final guess
g by a positive effect F_{i,x,g} on the original two side registers. Its
sum over g is the coarse effect M_i, independent of x, and M₁+M₂=I.
These constraints are also sufficient: measure the coarse effects using
the Lüders operators sqrt(M_i), and on each support use the conditional
effects M_i^(−1/2) F_{i,x,g} M_i^(−1/2). Inverses are on the support.
Thus the optimization over F is an exact semidefinite formulation, and
averaging legal strategies at fixed success preserves legality.

Each pure pair admits a basis and choice of phases in which
`|ψ_x> = sqrt(p)|0> + (−1)^x sqrt(q)|1>`, with
p=(1+c)/2 and q=1−p. Flipping the second basis coordinate by Z
interchanges the two states; the priors are uniform. Independently
average these symmetries on each register, also relabeling the known
and guessed bits. The averaged coarse effects are diagonal in the
joint computational basis. Unequal overlaps do not preclude this phase
symmetrization. For identical pairs the additional operation swapping
registers and reveal choices preserves success and yields
M₁=diag(1/2,b,1−b,1/2) and complementary M₂, for b∈[0,1].
These restrictions preserve the optimum, not only a lower bound.

## Perfect guessing, including unequal pairs

Write p_i and r_j for the squared amplitudes of the first and second
encodings at basis labels i,j∈{0,1}. For a diagonal M₁ with entries m_ij,
set w_ij=p_i r_j m_ij. When the first secret is revealed, the two possible
post-filter vectors for the second secret are orthogonal exactly when
the column sums of w coincide. For choice 2 they are orthogonal exactly
when the row sums of the complementary table p_i r_j−w_ij coincide.
The known phase has no effect on either inner product. Orthogonality is
necessary for any perfect strategy with this M_i, not just a Lüders
strategy: for the two possible pure inputs, zero wrong-guess expectation
forces the corresponding positive F to annihilate that input. Their
cross matrix element against the sum M_i is therefore zero.
Conversely a Lüders instrument followed by orthogonal discrimination
works whenever the cross elements vanish, including zero-probability
branches.

The two equalities are equivalent to
`w₀₁−w₁₀ = w₀₀−w₁₁ = c₁/2`. Given 0≤w_ij≤p_i r_j and r₀≥r₁,
they are feasible iff p₀r₁≥c₁/2. Necessity follows from w₀₁≥c₁/2;
sufficiency sets w₀₀=w₀₁=c₁/2 and the other entries zero. This is
equivalent to (1+c₁)(1+c₂)≤2. The boundary overlap 1 is handled by
embedding a rank-one span in the two-dimensional basis; on a basis
cell of zero capacity set any legal effect entry. All claims depend
only on the span containing the inputs.

For the concrete overlap 1/3 pair, use instead the symmetric choice
M₁=diag(1/2,7/8,1/8,1/2), M₂=I−M₁. The two relevant basis slices for
choice 1 each have squared norm 1/4. Their phases are opposite for the
two hypotheses, giving orthogonal conditional vectors. Swapping
registers gives the same argument for choice 2.

## Optimal error for identical pure pairs

The two coarse outcomes each have probability 1/2 conditional on
every secret pair, because the diagonal probabilities of the inputs
are phase-independent and the swap maps M₁ to M₂. For a fixed revealed
bit, the two unnormalized Lüders output vectors have this squared
norm, and their cross inner product is
`h_b=c/2 + p q (1−2b)`. Their conditional priors remain equal.
Binary pure-state Helstrom discrimination gives success
(1/2 + sqrt(1/4 − h_b²)) in either branch, which is therefore also
the total success. Optimizing b minimizes |h_b| on an interval centered
at c/2 of radius pq=(1−c²)/4. This yields the displayed formula,
including the sharp threshold c≤sqrt(2)−1.

For the two equal-prior pure inputs, the binary discrimination formula
also follows directly by diagonalizing the difference of their two
rank-one projectors on their span and measuring its positive part.
Related primary works study [post-measurement basis information](https://arxiv.org/abs/quant-ph/0608014)
and [hedging in a different quantum test game](https://arxiv.org/abs/1104.1140).
Here the return value is one adaptively chosen original secret, not an
externally selected basis or a pass/fail game. Direct live Google result
pages were not accessible; no priority conclusion follows.
The finite algebra, overlap 1/3 certificate, and endpoint arithmetic
are checked in Lean; the operational quantum reduction, Helstrom
formula and general symmetrization are written proofs, not formalized
end to end. The earlier cq sum bound remains valid and bounds a
different information summary. No priority claim is made.
