# Critical categorical KL: exact growth exponents in every fixed dimension

Written proof, not Lean-verified or independently reviewed; no priority claim. For d fixed and D_t=Σ_i K_(t,i) log(K_(t,i)/A_(t,i)), with realized cumulative predictable reference A, take suprema over adapted d-simplex observations. At unit tilt the unrestricted answers are now:
```
d       terminal exp(D_n)            hindsight exp(max D_t)
2       Θ(n^(5/4))                   Θ(n^(7/4))
3       Θ(n^(5/2))                   Θ(n³ log(en))
4       Θ(n^(15/4))                  n^(9/2) up to polylogs
5       Θ(n⁵ log(en))                n⁶ up to polylogs
≥6      n^((3d−5)/2) up to polylogs   n^(3(d−1)/2) up to polylogs
```
The new result is the unrestricted mixed-budget upper: all the matching lower powers, and the matching logarithmic factors for the exact entries, come from [near-vertex policies](RANDOM-BUDGET-CRITICAL-POLYA-LOWER.md). The earlier mixed upper [lost half a power of n](RANDOM-BUDGET-CRITICAL-MIXED.md). A single jointly normalized count potential now absorbs the probabilities of both regular and tiny-budget labels; there is no regular tilt grid.

## Mixed-budget estimate

Fix c≥2 designated regular labels with A_i≥1 at evaluation, and r=d−c remaining labels. At any genuine bounded stopping time τ≤n,
```
E[exp(D_τ) 1_{designated budgets ≥1}]
    ≤ C_d n^(r+(d−1)/2) (log(en))^(c−1).
```
There is no upper bound assumption on the other r budgets. For the hindsight maximum restricted to this same budget sector, summing over deterministic times gives the corresponding bound with one extra factor n. Only those two mixed-sector claims are needed below; no sharp unrestricted stopped order is asserted for d≥3.

### The active-label potential

First work with categorical draws. For labels that have appeared by t≥1 choose offsets rho_i=0 on nondesignated labels, rho_i=min(1/2,1/log(en)) on designated labels. Write J={i:k_i>0}, u=t−Σ_(i∈J) rho_i and
```
W_t = exp(t) sqrt(u) ∏_(i∈J) G_(1−rho_i)(k_i−1)/a_i^(k_i−rho_i),
G_b(m)=∏_(h=0)^(m−1)(b+h).
```
Budgets for observed labels are positive almost surely and u≥t/2. Given next probabilities p_i, put x_i=p_i/(a_i+p_i) where defined and zero otherwise, P=∏_(i∈J)(1−x_i)^(k_i−rho_i), and z=Σ_(i∈J)(k_i−rho_i)x_i. Summing all branches on which a previously seen label occurs gives conditional W-ratio mass
```
e sqrt((u+1)/u) P z ≤ e sqrt((u+1)/u) (1−z/u)^u z ≤ 1.
```
The first inequality is weighted AM–GM; the second is the exact scalar normalization of the [binary energy proof](RANDOM-BUDGET-REGULAR-ENERGY-UPPER.md), valid for all u>0. Indeed the scalar maximum is at z=u/(u+1) and e(u/(u+1))^(u+1/2)≤1 by log(1+1/u)≥1/(u+1/2). Branches of zero probability are assigned zero mass.

On a specified new-label branch i the conditional W-ratio mass is exactly
```
e sqrt((u+1−rho_i)/u) P p_i/(a_i+p_i)^(1−rho_i).
```
The prefactor is bounded by e sqrt(3). Thus the new-label charge, apart from an absolute multiplier, is p_i/(a_i+p_i) for a nondesignated label, at most one per step. For a designated label it is p_i (a_i+p_i)^(rho_i−1), at most the integral of x^(rho_i−1) from a_i to a_i+p_i. Total charge until horizon n is at most n on the former label, and at most n^rho_i/rho_i=O(log(en)) on the latter.

### Charging first appearances without choosing their times

Condition on a fixed ordered list of the labels seen by the evaluated time; the number of possible lists depends only on d. Its first label appears at t=1, with expected W_1 mass at most e, since its conditional probability p times W_1 is e sqrt(1−rho_i) p^rho_i. For each subsequent label, stop a stage on its first prescribed appearance and kill every stage branch in which another new label occurs first. Prior to the prescribed appearance the ordinary total W mass is at most one. The total W jump mass across all candidate times in that stage is at most C n or C log(en) according to its type: multiply the weighted ordinary paths by the remaining time charge or remaining integral charge and telescope, using the predictability of the budget increment. More explicitly at an ordinary continuation the remaining charge has decreased by a predictable d_t, so its expected W-weighted decrease is at least W_t d_t; the permitted new exit costs at most C W_t d_t. Starting this argument conditionally at an arbitrary previous introduction and applying it successively bounds the product of the costs. After the last introduction, ordinary weights stay a nonnegative supermartingale until any bounded stop; all other appearance orders are already covered. Extra filtration observations do not affect the conditional one-step bounds.

If the first label was designated, the product costs at most n^r (C log(en))^(c−1). If the first was nondesignated, necessarily r≥1, and it costs at most n^(r−1)(C log(en))^c, which is bounded by the preceding order. These estimates are still upper bounds when some labels never appear.

Finally the uniform [shifted factorial comparison](RANDOM-BUDGET-CRITICAL-ELEMENTARY-POTENTIAL.md) gives
```
exp(D_t)/W_t ≤ C_d (∏_(i∈J) sqrt(k_i))/sqrt(t)
                    · ∏_(i∈J) (k_i/a_i)^rho_i.
```
Each nontrivial shift factor is at most n^rho_i≤e at evaluation; all others equal one. The square-root factor is at most n^((|J|−1)/2)≤n^((d−1)/2). This proves the mixed estimate. Use [conditional vertex rounding](RANDOM-BUDGET-VERTEX-ROUNDING.md) with the original path's budget and time indicators fixed, so both the untruncated exponential at any original stop and the budget-restricted maximal exponential are convex payoffs of the original count vector or count path.

## Assemble the unrestricted laws

For n>d, at least one terminal budget is≥1. At all evaluation times with at least two budgets≥1 sum the mixed estimate over the finitely many label sets; the largest power is at r=d−2, c=2. Thus the mixed powers are n^((3d−5)/2) log(en) at terminal time and n^(3(d−1)/2) log(en) in hindsight. Smaller r lose at least a power of n and their extra logarithms are bounded by that loss. At times with exactly one budget≥1, use the [near-vertex terminal and maximal bounds](RANDOM-BUDGET-CRITICAL-POLYA-LOWER.md) and their matching lower policies up to the indicated logs. There are only d possible baselines. Times with no budget≥1 have t<d and contribute at most a dimension-dependent constant: conditional vertex rounding and the finite-horizon categorical Bellman reduction suffice, or the active-label weighting above with all offsets zero and horizon d bounds this directly. It follows that in d=3,4 the terminal mixed upper is lower-order than the exact near-vertex upper, and in d=5 it has exactly the near-vertex order n⁵ log(en). In d=3 the mixed maximal upper matches the exact near-vertex n³ log(en). For d≥6 terminal, h=d−1 gives lower n^((3d−5)/2)/O_d((log(en))^(h/2−2)); for d≥4 maximal the lower is n^(3(d−1)/2)/O_d((log(en))^(h/2−1)). The binary orders are already exact by the earlier binary results.

## Exact branch check

A reproducible BigInt replay checked 123,964 independent rational branch ratios: 99,578 old-label branches and 24,386 first appearances. To replay, omit the common exp(t)sqrt(u) factor, choose offset rho_i=s_i/D with s_i∈{0,1} and D∈{2,…,6}, and raise all denominator and rising-product ratios to D. This makes every compared quantity rational. The analytic AM–GM, integral charge and optional sampling arguments above are not numerical claims.
