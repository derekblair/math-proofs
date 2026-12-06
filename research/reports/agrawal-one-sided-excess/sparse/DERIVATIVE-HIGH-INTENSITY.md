# The sharp derivative cap at high intensity and moderate tilt

**Status:** written proof with exact rational scalar checks; not Lean-verified. This is a range of the proposed sharp derivative strengthening, not a new resolution of [Agrawal IV.2](https://arxiv.org/abs/1904.02291).

Let X ~ Bin(n,p), 0 < p < 1, and D(x) = n KL(x/n || p) with the usual endpoint conventions. For either sign, let M(s) be the moment generating function of D(X) restricted to the corresponding side of np (assign zero off that side). Write q = n min(p,1-p). For q ≥ 10000 and 1/169 ≤ a ≤ 1,

    2 a^(3/2) M'(1-a) < 0.716 < 2/e.

There is no restriction on the ordering of p and 1/2. Reflection proves the lower side, so it suffices to treat x ≥ np. A strict or non-strict cutoff at np makes no difference to the derivative.

## A clipped integral and a lattice correction

Set r(t) = logistic(logit(p)+t), x(t) = nr(t), and V(t)=nr(t)(1-r(t)). Then x'=V, D'=tV as functions of t, and |(log V)'| ≤ 1. Set L=D(x(1)). On 0 ≤ t ≤ 1, V(t) ≥ q/(2e), since V(0)≥q/2. Integrating the log-Lipschitz lower bound on V against t gives L ≥ (q/2)(1-2/e). Also

    D(x(t))/V(t) ≤ ∫₀ᵗ s exp(t-s) ds = exp(t)-1-t
                   ≤ (e-2) t².

The last step follows from the exponential series and t^j ≤ t² for j≥2. The self-mode mass P_{x/n}(X=x) at interior integer x is at most 1/sqrt(2πV(t)). This follows from the standard factorial Stirling bounds: the numerator's log correction is at most 1/(12n), and just the k! denominator's log correction exceeds that for k≤n−1 by the lower bound 1/(12k+1). Together with P_p(X=x)=P_{x/n}(X=x) exp(-D(x)), this bounds the derivative summand by F(x)=D(x) exp(-aD(x))/sqrt(2πV(t)). Use this majorant on [np,x(1)) and extend it by zero elsewhere.

Put g=D exp(-aD) and h=1/sqrt(2πV). The positive variation of g inside the clip is at most sup g (it increases then decreases), and that of h is at most sup h (it decreases then increases, or is monotone). For nonnegative bounded factors, (g₂h₂−g₁h₁)₊ ≤ sup(h)(g₂−g₁)₊+sup(g)(h₂−h₁)₊. The left boundary adds no jump, since g(np)=0. The right jump is downward. Thus the positive variation of the extension is at most 2 sup g sup h, in particular at most 3 sup g sup h. Integrate F(k)-F(x) over each [k−1,k] and bound it by this variation to obtain sum F(k) ≤ ∫F(x)dx + 3 sup g sup h. The scaled error is at most 6/sqrt(π e q), using sup g ≤ 1/(ea) and sqrt(a)≤1.

Change variables x→t→D in the integral. The factor dx/[sqrt(2πV)dD] is at most sqrt(2(e−2))/(2 sqrt(πD)). Extending the resulting D integral to infinity and using Γ(3/2)=sqrt(π)/2 gives 2 a^(3/2)∫F ≤ sqrt(2(e−2))/2 < 0.6.

## Far side and exact budget

For y≥0 the signed tail satisfies P(D≥y, X≥np) ≤ exp(-y), by the usual binomial Chernoff estimate, including the all-success endpoint by continuity. Integrating the increasing function y exp((1-a)y) against this tail on [L,∞) gives a derivative tail bound exp(-aL)(L/a+1/a²). Its scaled value is 2(1+z)exp(-z)/sqrt(a), z=aL. Here z≥39/5 by e>2718/1000, and (1+z)exp(-z) decreases. The tail is therefore less than 0.094. The lattice error is less than 0.022, by π>3, e>2718/1000, q≥10000. For an exact scalar replay in Python:

```python
from fractions import Fraction as Q
from math import factorial

e_lo, e_hi = Q(2718,1000), Q(272,100)
assert sum(Q(1,factorial(j)) for j in range(8)) > e_lo
assert sum(Q(1,factorial(j)) for j in range(8)) + Q(9,8*factorial(8)) < e_hi
assert 2*(e_hi-2) <= (2*Q(3,5))**2
assert Q(36,1)/(3*e_lo*10000) < Q(22,1000)**2
z = Q(39,5)
assert Q(5000,169)*(1-2/e_lo) > z
exp_lo = sum(z**j/factorial(j) for j in range(25))
assert exp_lo > 2435
assert 26*(1+z)/2435 < Q(94,1000)
assert Q(3,5) + Q(22,1000) + Q(94,1000) < 2/e_hi
```

No conclusion here for q < 10000 or a < 1/169. The proof is separate from the small-count integer covers. Next: determine if a sharper tail-integral comparison handles a·q small, and formalize the lattice correction as a reusable Lean lemma.
