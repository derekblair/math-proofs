# Exceptional-prime cuts for consecutive 3-full numbers (Erdős #366 variant)

For an integer $N>0$, write
$$
\mathcal E_3(N)=\{p\text{ prime}:v_p(N)\not\equiv0\pmod3\}.
$$
This is precisely the prime support of the canonically noncubic coefficient $b^4c^5$ in $N=a^3b^4c^5$, with $b,c$ coprime squarefree (exponents of $a$ need not be prime-to-$bc$).

**Proposition.** Let $x$ be an integer with $x>1$, $k,\ell\ge 0$, and $e=2^k3^\ell$.

1. If $N=x^e-1$ is 3-full, for every
   $d=2^i3^j, 0\le i\le k, 1\le j\le\ell$, there is a prime $p\in\mathcal E_3(N)$ with $\operatorname{ord}_p(x)=d$. The same holds for every $d=2^i, 2\le i\le k$. In particular
   $$
     |\mathcal E_3(N)|\ge (k+1)\ell+\max(k-1,0).
   $$
2. If $N=x^e+1$ is 3-full, for every $d=2^{k+1}3^j, 1\le j\le\ell$, there is a prime $p\in\mathcal E_3(N)$ with $\operatorname{ord}_p(x)=d$. If $k\ge1$, the same holds for $d=2^{k+1}$. In particular
   $$
     |\mathcal E_3(N)|\ge \ell+\mathbf1_{k\ge1}.
   $$
   Also $k\ge1$ forces $x$ even.

This is unbounded in $x$ and in the size of the pair. It does **not** resolve the variant; applications require a prescribed perfect-power side. It implies, for example, that a 3-full neighbor of a cube must have an exceptional prime $1\pmod3$, and that the two neighbors of a sixth power, if 3-full, each need at least two distinct exceptional primes. For the smaller neighbor their orders are 3 and 6; for the larger one they are 4 and 12 (so the power's base must be even). A neighbor with canonical coefficient $p^4$ or $p^5$ is therefore ruled out on both sides of all sixth powers, indefinitely.

**Proof.** For the minus sign use the factorization into $\Phi_d(x)$ for $d\mid e$; for the plus sign use those $d\mid 2e$ not dividing $e$. The factors advertised above have one of the forms
$$
\begin{aligned}
\Phi_{3^j}(x)&=t^2+t+1,&t&=x^{3^{j-1}},\\
\Phi_{2^i3^j}(x)&=t^2-t+1,&t&=x^{2^{i-1}3^{j-1}},\quad i\ge1,\\
\Phi_{2^i}(x)&=t^2+1,& t&=x^{2^{i-2}},\quad i\ge2.
\end{aligned}
$$
For either first-kind quadratic $Q=t^2\pm t+1$, $Q$ is odd, and $v_3(Q)\in\{0,1\}$: divisibility by 3 occurs exactly for $t=3h\pm1$ with the sign matching $Q$, when $Q=3(3h^2\pm3h+1)$. Every prime $p\notin\{2,3\}$ dividing such a $\Phi_d(x)$ has exact order $d$ mod $p$. In the plus quadratic $t^2+t+1$, $t$ has order 3; in $t^2-t+1$ it has order 6. Taking the defining power of $x$ back to $x$ gives the displayed exact orders. For $t^2+1$ every odd prime divisor has exact order $2^i$, hence is not 3. More uniformly for any of these primes, since the only prime divisors of $2e$ are 2 and 3, $X^{2e}-1$ is squarefree over $\mathbb F_p[X]$ (its derivative has no common root). Therefore $p$ divides at most one cyclotomic factor at $X=x$. Its full valuation in $N$ is the valuation in that factor.

If a first-kind quadratic has no prime $p\notin\{2,3\}$ with exponent nonzero modulo 3, it is a cube or three times a cube. The classical complete solutions for $u^2+u+1=y^3$ or $3y^3$ show that the only exceptional possibilities for $t>1$ are listed below. For the minus quadratic use $u=t-1$, so that $u^2+u+1=t^2-t+1$. This uses the positive representative (the quadratic is invariant under $u\mapsto-1-u$). The $t=1$ boundary cannot occur because $x>1$; at $x=1$ the plus neighbor is 2 anyway.
- $Q=t^2+t+1$: $t=18$ for the cube case; no three-times-cube case.
- $Q=t^2-t+1$: $t=19$ for the cube case; $t=2$ for the three-times-cube case.

None of 18, 19, 2 is a proper power, so $t=x$ in any exception. In the $t=18$ case $d=3$, only the minus sign applies, and $17\mid x-1$ with valuation 1; it cannot be supplied by another factor by the squarefreeness argument. In the $t=19$ case $d=6$, $5^1\parallel x+1$, again a contradiction for either sign. In the $t=2$ case $d=6$, the minus sign is ruled out by $7^1\parallel x^3-1$. The plus sign forces $k=0$; for $\ell=1$ it gives $N=9$, and for $\ell\ge2$ it contains the factor $x^9+1=513=3^3\cdot19$ with valuation 1 at 19, again preserved. This disposes of every exceptional quadratic.

In the $t^2+1$ factors, all odd exponents divisible by 3 imply $t^2+1=y^3$ for even $t$, or $t^2+1=2y^3$ for odd $t$, since the latter has 2-adic valuation exactly 1. The first is excluded for $t>1$ by Catalan–Mihăilescu (or the classical equation before it); the second is excluded by Størmer. Finally all selected orders are distinct, and if $k\ge1$ with odd $x$ then $x^e+1\equiv 2\pmod8$ is not 3-full. ∎

## Regression controls

Run \`python3 check_controls.py\`. The standalone integer-only check verifies 232 factorizations, 354 order/valuation tests, and the rejection arguments for all three classical exceptional quadratics. It does not run another finite pair census and cannot replace the cited unbounded classifications.

## Sources and scope

- P. Erdős, *Problems and results on number theoretic properties of consecutive integers and related questions*, Proc. Fifth Manitoba Conference on Numerical Mathematics, 1976, printed p. 31, [scan](https://www.renyi.hu/~p_erdos/1976-39.pdf#page=7). Explicitly conjectures no consecutive 3-full numbers; the also–open 2-full/3-full existence problem is broader.
- G. Hanrot et al., *Almost perfect powers in consecutive integers*, Lemma 11, [PDF](https://www.impan.pl/shop/en/publication/transaction/download/product/83615#page=7). Gives the classical quadratic-cube classifications attributed to Nagell and Ljunggren.
- N. Terai, *On exponential Diophantine equations containing the Euler quotient*, Lemmas 2.4 and 2.6(i), [PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D1E5C0B43924214121712B2027CA3740/S0004972714000719a.pdf/div-class-title-on-exponential-diophantine-equations-containing-the-euler-quotient-div.pdf#page=4). Records Catalan–Mihăilescu and the Størmer clause used above.
- Richard K. Guy, *Unsolved Problems in Number Theory*, 3rd edition (2004), §B16, “Powerful numbers,” p. 69, [publisher](https://link.springer.com/book/10.1007/978-0-387-26677-0). Erdős Problems #366 points to B16; the available table of contents confirms the locator, while the chapter text was not accessible.
- [FormalConjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/366.lean) names the open consecutive 3-full target `erdos_366.variants.weaker` by its existential formulation; the Erdős conjecture is its negation. The structural implication above is not Lean-verified and does not assert the existential or universal target.
