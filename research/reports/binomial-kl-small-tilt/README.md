# Agrawal's binomial moment bound near zero

Let $K\sim\operatorname{Bin}(n,p)$, with $n\ge1$ and $0\le p\le1$, and let $X=nD(K/n\Vert p)$, where $D$ is the Bernoulli relative entropy. At a degenerate parameter set $X=0$ on the probability-one outcome. Then
$$
\mathbb E X\le 3/4,\qquad
\mathbb E e^{xX}\le \frac{2}{\sqrt{1-x}}-1
\quad(0\le x\le 33/125).
$$
This is a uniform small-tilt interval of [Agrawal's Conjecture IV.2](https://arxiv.org/pdf/1904.02291), with the original tilt rescaled by $n$, disjoint from the large-tilt interval in the adjacent reports. When $p=1/2$, reflection and exact partition of the two branches give both one-sided conjectural bounds on this interval. Iterating the ordinary conditional split gives the proposed multinomial bound $(2/\sqrt{1-x}-1)^{s-1}$ for $s$ supported categories on the same interval: after conditioning on the first count, the residual sample size is an integer, the same normalized tilt $x$ applies, and a zero residual size contributes one.

## Signed variance and the first moment

Write $q=1-p$ and first let $0<p\le1/2$. If $Y$ is a centered Bernoulli variable, then for every real $t$,
$$\mathbb E(Y-t)_+^2\ge\mathbb E(-Y-t)_+^2.$$
For $t\ge0$ the two terms are $p(q-t)_+^2$ and $q(p-t)_+^2$. When $t\ge p$ the second is zero. Otherwise their difference equals $(q-p)(pq-t^2)\ge0$. For $t<0$ use $u_+^2+(-u)_+^2=u^2$; the difference at $-t$ equals that at $t$ because $Y$ and $-Y$ have equal first and second moments. To pass to a sum of independent centered Bernoulli variables, condition on all other variables and replace one summand by its reflection at a time. Each replacement compares exactly the same expression at a real shifted threshold. With $d=K-np$ and $V=npq$ this gives $\mathbb E d_+^2\ge V/2$.

Set $\mu=np$, $\nu=nq$ and $g(y,m)=y\log(y/m)-y+m$, with the usual value at zero. Exactly $X=g(K,\mu)+g(n-K,\nu)$. For $y\ge m>0$, integration of $g''(y)=1/y$ gives $g(y,m)\le (y-m)^2/(2m)$. When $0\le y\le m$, the inequality $\log z\le z-1$ gives $g(y,m)\le (y-m)^2/m$, with equality at zero. The resulting pointwise coefficients in units of $d^2/V$ are $(1+p)/2$ for $d\ge0$ and $1-p/2$ for $d<0$. The first is smaller. Their mean under any signed variance split with at least half above zero is therefore at most their arithmetic average $3/4$. Reflect $p>1/2$ by replacing $K$ with $n-K$.

## Single-crossing comparator and rigorous cutoff

Let $A(u)=\Pr[X>u]$ for $u\ge0$. The two monotone binomial Chernoff tails give $A(u)\le2e^{-u}$; at $u=0$ the same upper bound is automatic. Put $c=1203/5000$, $T=\log(2/c)$, and compare with $A_*(u)=\min(c,2e^{-u})$. Its integral is $c(T+1)>3/4$. The difference $A-A_*$ is nonincreasing below $T$ and nonpositive from $T$ onwards. If its positive part is nonempty, choose its crossing point in $[0,T]$. Multiplying by the increasing weight $e^{xu}$ cannot raise the integral above the weight at the crossing times the original nonpositive integral: on the positive side the actual weight is no larger, and on the negative side it is no smaller. If there is no positive part the conclusion is immediate. Integrability for $x<1$ follows from the common exponential tail bound.

The elementary tail integration formula $\mathbb E e^{xX}=1+x\int_0^\infty e^{xu}A(u)\,du$ now gives
$$
\mathbb E e^{xX}\le 1-c+\frac{c\,e^{xT}}{1-x}.
$$
For $x\in[0,1)$ this is at most the claimed bound precisely when
$$H(x)=2\sqrt{1-x}-(2-c)(1-x)-ce^{xT}\ge0.$$
The function $H$ is concave and $H(0)=0$. Exact rational enclosures give $2.1175<T<2.1178$, $e^{(33/125)2.1178}<1.7492$, and $\sqrt{92/125}>0.8579$. Substitution makes the lower bound on $H(33/125)$ equal to $150500/6250000000=0.00002408>0$. Concavity proves the full closed interval. The exp enclosure sums through degree 32 with upward and downward integer rounding on scale $10^{15}$. For each positive input used here, $z<2.118$ and the omitted tail is at most $2.118^{33}/[33!(1-2.118/34)]<10^{-15}$. This explicit bound justifies the extra final upper unit in the replay.

## One tilted endpoint at every tilt

If $np\le1$, the only strictly lower-tail binomial atom that can be tilted is $K=0$. If $n(1-p)\le1$, the same holds above the mean for $K=n$. A possible atom exactly at the mean is untilted by definition. If the relevant endpoint has probability $b$ and $a=1-x$, the one-sided moment is $1-b+b^a$, because its divergence is $-\log b$. With $0<a<1$, the unconstrained maximum of $b^a-b$ on $[0,1]$ is $(1-a)a^{a/(1-a)}$. Dividing by $a^{-1/2}-1$ gives
$$
(1+\sqrt a)\,a^{(1+a)/(2(1-a))}\le 2/e<1,
$$
using $-\log a\ge2(1-a)/(1+a)$. For example, differentiate the difference on $(0,1]$ and use its zero value at one. The degenerate atoms and $x=0$ satisfy the bound directly. This proves the one-sided conjecture for every $0\le x<1$ in those endpoint-only regimes, but not the overlapping or intermediate regime for a general binomial.

## Verification and limits

The small-tilt finite-binomial probability and integration arguments are written proofs. [ActualSingleEndpoint.lean](../binomial-angular-kl-half-power/ActualSingleEndpoint.lean) checks both all-tilt endpoint regimes end to end from the literal binomial sums. An independent review rederived the signed comparison, convolution, and cutoff. \`node replay.js\` checks 20,560 one-trial shifts, 31,108 shifted convolution cases, 11,520 variance/mean cases, and the outward-rounded scalar enclosures. \`SignedBernoulli.lean\` checks the exact real one-trial shifted comparison; the assembly from binomial laws and the numerical enclosure are not end-to-end in Lean. The general intermediate tilt interval is open in this draft. Targeted supplemental source searches found no exact match; direct Google results could not be opened, so priority is not claimed.
