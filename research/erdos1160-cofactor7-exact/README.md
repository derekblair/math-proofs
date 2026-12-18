# Exact near-dyadic comparison for the odd cofactor 7

**Theorem.** If $g(n)$ counts isomorphism classes of finite groups of order $n$, then for every integer $a \ge 0$, $g(7\cdot 2^a)<g(2^{a+3})$. This is one complete family of cases of Erdős #1160, not the general conjecture and not a Lean result. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already give the sufficiently-large comparison in broader generality.

The 2-core quotient is cyclic of order 7 or dihedral of order 14. The order-seven action has two dual three-dimensional irreducible moving modules over $\mathbb F_2$. The fixed part of degree-two cohomology on head `1^s W^t U^u` has dimension $s(s+1)/2+3tu$. Inversion in the dihedral branch balances the two moving types and gives a joint bound on the lift and the transposition square.

The $r \le 1$ branches inject together into [the already handled cofactor-3 family](../erdos1160-exact-near-dyadic-complete/README.md), then into target groups with a direct $C_2$ factor. They use strictly fewer than those targets. All remaining reservoirs exclude such a direct factor: the polar-contraction rank condition forbids a nonzero head vector from coming from a split central $C_2$. These two pools are disjoint. See [low and middle proof](tail/proof.md) for the reductions, with exact cofactor-3 [finite BNV presentation words](../erdos1160-exact-finite-bridge-80-383/proof.md) and [rank-correlated bounds](../erdos1160-finite-stripe-256-383/proof.md) used only as group-count lemmas, not as whole comparison claims.

| Exponents or population | Proof and replay |
|:--|:--|
| $0 \le a \le 40$, all remaining $r \ge 2$ groups | [Root exact order-word controller](root-finite-control.js); $a \le 5$ has no such movers. All rows $5 \le a \le 40$ pass; the output beyond 40 is only a diagnostic. |
| $41 \le a \le 255$, non-high remainder | [Finite mixed proof](finite/proof.md), with exact per-rank BNV and choice of three valid bounds. |
| $a \ge 256$, non-high remainder | [Low and relative middle proof](tail/proof.md), with signed Sylow normalization, exact rational covariance and monotone interval bounds. |
| High remainder, all required exponents | [Tower and analytic high proof](tower/proof.md); [root high controller](root-high-control.js) covers $5 \le a \le 67$; retain the extra quadratic in the clean lower for cutoff 68. |

The analytic middle proof uses centralizer exponent at least 194; [the exact small-centralizer allowance](tail/small-c.md) verifies the same quadratic coefficient throughout that range.

For the last row, the high upper is $(7819/125000)a^3+(5/6)a^2+9a+5$. The clean lower is at least $(2/27)a^3+(2/9)a^2-(2/3)a-3$. After reserving $a+3$ log bits, their difference is positive at $a=68$ and increases after dividing by $a^2$. Exact finite high and analytic high cover all exponents needed. The same named replay also covers the finite mixed and analytic endpoints; minimum finite mixed slack is 652 log bits. No isotype-by-isotype enumeration is claimed.

Run `sh replay.sh` to check manifests and recompute the receipts (Node.js and Python 3). This does not re-prove imported group theory or make a Lean claim.
