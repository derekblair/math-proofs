# Identical pure-state overlaps: exact optimum by a concave envelope

Use the [sequential equivalence](SEQUENTIAL.md).
Let p=(1+c)/2 and q=1−p for n independent identical pure pairs,
k=n−t, H∼Bin(n,q), and π_h=binom(k,h)2^(−k). For any feasible
split of the full computational basis probability into reveal
subsets, average over coordinate permutations. Concavity of the
objective ensures no loss. All subsets become equally likely,
with an exchangeable survivor string whose Hamming weight has
law u=(u_0,…,u_k).

Feasibility is precisely a coupling K∼u with K≤H≤K+t. Necessity
counts the at most t removed ones. Conversely select an I uniformly,
independent of the coupled H,K, place K ones uniformly on the
complement and H−K uniformly in I. The full string is exchangeable
with the right Hamming weight law, hence has the desired product
distribution and the right survivor marginal. The same-uniform
quantile coupling proves this is equivalent to the cumulative
constraints F_H(h)≤F_u(h)≤F_H(h+t) for 0≤h<k, plus total one.

The objective is
`G(u) = (Σ_{h=0}^k √(π_h u_h))²`.
The maximum is attained at the slopes of the **least concave
majorant** of the lower cumulative points
`(F_π(h), F_H(h))` for h<k, including endpoints (0,0),(1,1).
If the segment for coordinate h has slope λ_h, use u_h=π_h λ_h.

To check all constraints, the upper points
`(F_π(h), F_H(h+t))` including both endpoints form a concave
polygon: after the first segment, consecutive slope ratios
are `(q/p)(h+1)/(h+t+1)≤1`, computed from the ratios of binomial
point masses starting at h+t. The first slope is only increased
by pooling lower H values down to zero. This upper concave polygon
already majorizes all lower points. The least concave majorant lies
between them and gives a feasible u. Positive π_h and p<1 ensure
the first through last slopes are positive: in particular every
interior lower cumulative point is strictly below one, so the
last majorant segment has positive slope. At p=1 feasibility
forces u_0=1; the value is 2^(−k). The case k=0 is trivial.

For optimality, maximize affinity A=Σ_h√(π_h u_h), which is
concave. Its gradient at the displayed u is g_h=1/(2√λ_h), a
nondecreasing sequence. A strict increase can occur only at a
majorant vertex which lies on the lower obstacle F_H. For any
other feasible law v, the tangent upper bound on A(v)−A(u) is

```text
Σ_h g_h(v_h−u_h)
= −Σ_{h<k} (g_{h+1}−g_h)(F_v(h)−F_u(h)) ≤ 0.
```

The equality uses total mass one for both u and v. At every
positive gradient jump the lower obstacle is active, forcing
the sign; zero jumps contribute nothing. Squaring nonnegative
affinity proves the exact optimum. The majorant is computable
by the standard adjacent-slope stack, with each segment pushed
and popped at most once. The binomial masses likewise require
O(n) arithmetic operations via recurrence. For rational p this
produces rational u and an exact radical expression for G.

When only one bit remains, there is an even simpler formula for
**unequal** pure overlaps. Let a=max_z P(z)=∏_i p_i. If a≤1/2,
the antipodal pairing gives success one, as in the prior report.
If a>1/2, choose a heavy label z_0 and assign every other label
to any coordinate at which it differs from z_0. For each group
give that reveal branch a share of heavy mass in the common
proportion a:(1−a) relative to its other mass. The surviving
bit distribution in every branch has that normalized imbalance.
The objective value is `1/2 + sqrt(a(1−a))`. Optimality is
also immediate from the finite objective: in each branch the
coordinate value of z_0 inherits at least its assigned heavy mass.
Therefore the sum of these preferred masses over all branches is
at least a; Cauchy bounds the summed cross terms by the product
of the square roots of total preferred and other masses. Above
1/2 this product decreases as preferred mass grows, proving
optimality. If a=1 the value is 1/2 by guessing. The formula
includes the earlier two-block result as a special case.

The exact rational replay checks the majorant constraints and first
order certificates. The numerical radical examples are diagnostic;
the optimum is a written exact result. Lean verifies the local
functional inequalities, not the full quantum argument.
