# Signed hypercubes and prescribed stars

[Paper](../../preprints/cube-exact-parity-families/paper.pdf) · [Lean source](../MathProofs/CubeParity/) · [Verification](../../VERIFY-164.md) · [Original dossier](../../research/cube-exact-parity-families/)

Import `MathProofs.CubeParity.Main`. All names below are in the `CubeParity` namespace.

## What is optimized

In [Core](../MathProofs/CubeParity/Core.lean), a vertex is a function from directions to bits. A `Signing` gives each incident edge a sign and proves that its two endpoints agree. The counts use just the endpoint with bit zero in the relevant direction.

- `Fully` says that the two length-two paths across each square have opposite products. This is equivalent to negative product around the square.
- `Both` excludes four equal edge signs on any square. It allows alternating squares. Reversing all signs exchanges the two colours.
- [StarSigning](../MathProofs/CubeParity/Star.lean) uses two such cubes and the matching in one extra direction. The leaf layers satisfy `Fully`. The `mixed` equation enforces positive product on each center–leaf square. For the only remaining way to have four positive edges, both matching signs would be positive. The `clean` field requires the lower sign to be negative in that case. There is no period or symmetry constraint.

[Values](../MathProofs/CubeParity/Main.lean) expresses the four extrema by `IsLeast` and `IsGreatest`. This requires both an actual witness and the bound on every competitor. The rational casts allow a direct statement about the mean. [Exact](../MathProofs/CubeParity/Bounds.lean) gives integer equations for the counts and total signed degree.

## Public results

| Theorem | Statement |
| --- | --- |
| `headline` | Write $r=d2^k$ for $k\ge3$, $d\ge1$. Choose $1\le a\le3\cdot2^{k-3}$ or $a=2^k-1$. For either sign $\varepsilon$, let $n=r^2+1+2\varepsilon da$ and $\mu=r+\varepsilon da/r$. Then $F_n=(n-\mu)2^{n-2}$, $B_n=(n+\mu)2^{n-2}$, the maximum fully frustrated mean is $\mu$, and $S_{n+1}=2B_n$. |
| `dimension_51`, `dimension_63`, `dimension_67`, `dimension_79` | All four columns of the table of extrema on page 1, with the last written as twice the positive count. |
| `star_even` | For every odd $N$, there exists a minimum $F_N$ and $S_{N+1}=2(N2^{N-1}-F_N)$. This identity does not evaluate $F_N$ in all dimensions. |
| `exact_two`, `star_of_mean` | For $r\ge5$ a fully frustrated leaf with degrees in $\{r-1,r+1\}$ gives all four extrema. Equivalently, for opposite parity, attainment of the moment bound suffices. Every maximizing star in this case has zero positive center edges. |
| `star_square_plus_one` | $S_{r^2+2}=(r^2+r+1)2^{r^2}$ for every integer $r\ge5$. |
| `star_power_four` | $S_{4^k+1}=(4^k+2^k)2^{4^k-1}$ for $k\ge1$. |

## Proof route

1. [Moment](../MathProofs/CubeParity/Moment.lean) derives the signed adjacency square and the exact deficit for the two-colour degree moment. Each alternating square supplies eight flags. `Fully.score_eq_iff` characterizes equality in the parity bound.
2. [Axis](../MathProofs/CubeParity/Axis.lean) describes commuting involutions with anticommuting signed products. [Block](../MathProofs/CubeParity/Block.lean) realizes a pair refinement on two extra bits. [Lift](../MathProofs/CubeParity/Lift.lean) preserves a predicate on every field value. [Pullback](../MathProofs/CubeParity/Pullback.lean) produces the ordinary unit-weight cube by applying the steps indexed by the set bits of a vertex.
3. [Refines](../MathProofs/CubeParity/Refines.lean) and [Weights](../MathProofs/CubeParity/Weights.lean) prove that squared weight sum is invariant and that excluding a common odd divisor greater than one suffices for reduction to units. This is the direction of [Wang’s lifting theorem](https://arxiv.org/abs/2611.14906v1) needed here. No preservation of the entire distribution is assumed or required.
4. [Hamming](../MathProofs/CubeParity/Hamming.lean) constructs a perfect code by syndromes and checks the two-layer spin. [Seeds](../MathProofs/CubeParity/Seeds.lean) combines that case with dyadic synthesis. [Perturb](../MathProofs/CubeParity/Perturb.lean) changes one weight after scaling. The surviving weight $d$ and the changed weight $da+\varepsilon$ force primitivity, including the case of a zero weight.
5. [Star](../MathProofs/CubeParity/Star.lean) removes positive center edges one at a time when $N$ is odd. The separate inequalities `StarSigning.two_field_loss` and `StarSigning.constant_loss` allow adjacent positive center edges. [Maxima](../MathProofs/CubeParity/Maxima.lean), [Bounds](../MathProofs/CubeParity/Bounds.lean) and [Families](../MathProofs/CubeParity/Families.lean) combine these estimates with the constructed witnesses.

The small weighted field frequencies in Section 5 supplement the proofs. No numerical control or dossier program enters the Lean import closure. The unrestricted value of $\operatorname{ex}(Q_n,C_4)$ remains outside the scope.
