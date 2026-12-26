# Critical categorical KL when all budgets are bounded below

Written sector bound, not Lean-verified or independently reviewed. For n adapted categorical draws and d fixed labels, with realized predictable budgets A_i and empirical counts K_i as before, for 0<a≤1:
```
E[exp(D) 1_{min_i A_i≥a}] = O_d((sqrt(n) (1+log(n/a)))^(d−1)).
```
In particular, for fixed a, this is lower order than the known full-class lower bound n^(5(d−1)/4). The remaining cases have at least one small budget. Only the sector with all but one small is covered by the [other critical bound](RANDOM-BUDGET-CATEGORICAL-CRITICAL-SPARSE.md); intermediate mixed sectors remain open.

For any fixed vector λ the predictable likelihood ratio has mean 1 and controls exp(F(λ)) in expectation, where
```
F(λ)=λ·K−n log(∑ (A_i/n) exp(λ_i)).
```
This follows by conditioning one step at a time and Jensen, as in the [subcritical report](RANDOM-BUDGET-CATEGORICAL-UPPER.md).

On the specified sector choose a pivot p of maximal observed count k_p≥n/d. Put ρ=k_p/A_p and set ideal logits λ_i=log(k_i/A_i)−logρ for positive counts (zero at the pivot). For every positive count k_i, the absolute original log ratio is at most log(n/a), so the relative ideal logits lie in [−2log(n/a),2log(n/a)]. Use a predetermined uniform grid including both endpoints of that interval, with mesh at most 1/sqrt(n), independently for each nonpivot coordinate. Round each finite logit downward, giving errors δ_i∈[−1/sqrt(n),0]. For a zero count take the grid's bottom point for that coordinate. Since ρ≤n/a, the additional normalizer term in the log-loss identity costs at most
```
nρ exp(−2log(n/a)) ≤ a ≤ 1.
```
For positive counts the loss is at most ∑ k_i (exp(δ_i)−1−δ_i)≤∑ k_i δ_i²/2≤1/2. Thus the pathwise dual score satisfies F(rounded)≥D−3/2. There are d pivot choices and O((sqrt(n)(1+log(n/a)))^(d−1)) predetermined grid vectors per pivot. On the sector bound exp(D) by exp(3/2) times the sum of their exp(F), then take expectations.

Diagnostic only: 3,840 floating instances for a=1, d up to 9 and n up to 8,192 checked the loss formula and its domination using mesh 1/sqrt(n) and a slightly longer negative cutoff. The analytic proof above does not depend on the diagnostic. No claim that the polylog factor is necessary in this sector.
