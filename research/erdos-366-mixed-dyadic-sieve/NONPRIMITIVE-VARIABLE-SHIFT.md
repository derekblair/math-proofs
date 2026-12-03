# Input-ordinate cubefull search without the coprimality restriction

Given binary \(D\ge1,X\ge1\), the least positive \(t\) with \(t^2+D^2\le X\) cubefull, or absence of any, can be found deterministically in \(X^{3/14+o(1)}\) bit time. This extends the [uniform primitive search](VARIABLE-PRIMITIVE-SHIFT.md) to all gcds. An elementary-input-preprocessing version uses \(\widetilde O(X^{1/4})\) bit time and polylogarithmic workspace; it is the implemented reference. The \(3/14+o(1)\) variant instead uses published public-integer arithmetic for preprocessing, with no polylogarithmic workspace claim for that preprocessing. Scope: a finite search with a supplied ordinate, not the unrestricted consecutive-powerful problem and not an unbounded conclusion.

## Enumerate actual common divisors, then bound exceptional factors

If \(D^2\ge X\) the answer is none. For every divisor \(g\mid D\), search for primitive coordinates \(t_0,D_0=D/g\) with cutoff \(Y=\lfloor X/g^2\rfloor\). This branch represents exactly the pairs with \(\gcd(t,D)=g\), by \(t=gt_0\). The original value is \(g^2(t_0^2+D_0^2)\). Away from primes dividing \(g\), cubefullness requires the usual valuation for the inner norm.

In \(t_0+iD_0\), the coprimality argument still applies to its Gaussian prime factors outside the prime above 2: each odd prime dividing the primitive norm is split, and its valuation lies entirely on one side. A primitive norm is either odd or has 2-adic valuation exactly one. Thus:

* If \(2\mid g\), use an offset of 1 or \(1+i\) at 2. If \(2\nmid g\), try no offset at 2: an odd valuation of one there is unacceptable.
* For each odd split prime \(p\mid g\), try either the unit offset or an offset of exponent 1 or 2 on either conjugate Gaussian prime above \(p\). These represent exponents below three; the unit case also represents any exponent at least three by the remaining powers.
* Inert primes never divide the primitive norm. If any inert \(p\mid g\) has valuation one in \(g\), that entire branch is impossible. Otherwise no inert offset is needed.

For each product \(C\) of these offsets, search for
\[
 t_0+iD_0=C\varepsilon\alpha^3\beta^4\gamma^5 .
\]
This is the same moving-ordinate intercept solver, with bound \(Y/N(C)\) on the product of power norms and total fixed factor \(K\) including \(C\). Explicitly test \(\gcd(t_0,D_0)=1\) and all the exceptional valuations \(2v_p(g)+v_p(t_0^2+D_0^2)\) at \(p\mid g\). A generated candidate may have further contributions from these primes, and passing the direct valuation test is necessary. Outside the exceptional set, the product-of-powers representation already guarantees cubefullness. Conversely, every valid pair is covered by taking exactly the low exponents in the offset, and the cubic, quartic, and quintic representation of the rest. No primality heuristic or complete factorization of the candidate output is required.

## Uniform complexity

A positive input \(D<\sqrt X\) has \(D^{o(1)}\) divisors and \(5^{\omega(D)}=D^{o(1)}\) possible offsets per branch, using standard divisor-count bounds. Each branch costs no more than the primitive intercept bound with \(D,X\): it uses \(D_0\le D\), a smaller factor budget, and \(|K|\) only increases when the offset is included. Thus all search work is \(X^{3/14+o(1)}\). For \(D\le X^{7/24}\) it is \(X^{1/6+o(1)}\).

* The reference obtains the factors of the supplied integer \(D\) by trial division and the split representations of primes by exact square tests, using \(\widetilde O(D^{1/2})\) elementary bit time and polylogarithmic storage. Combined with search, this is always \(\widetilde O(X^{1/4})\). In the smaller range \(D\le X^{7/24}\), preprocessing costs at most \(\widetilde O(X^{7/48})\), and the total is \(X^{1/6+o(1)}\).
* For the faster theorem, factor just the supplied ordinate using the standard published [deterministic factorization bound of Costa and Harvey](https://www.ams.org/mcom/2014-83-285/S0025-5718-2013-02707-X/S0025-5718-2013-02707-X.pdf), costing \(\widetilde O(D^{1/4})\). One can find a square root of \(-1\) modulo each split prime \(p\mid D\) in \(p^{1/4+o(1)}\) time using the [least nonresidue bound of Burgess](https://doi.org/10.1112/S0025579300001157) and modular powering. Given such a root \(x\), the Gaussian Euclidean gcd of \(p,x+i\) has norm \(p\): \(x+i\) is a nonzero zero-divisor modulo \(p\) since \((x+i)(x-i)\equiv0\bmod p\), and is not a multiple of \(p\). That gcd is the sought split prime. Total preprocessing costs \(\widetilde O(D^{1/4+o(1)})\), at most \(X^{1/8+o(1)}\), below the search bound. It also leaves the \(X^{1/6+o(1)}\) small-ordinate rate intact. This variant uses existing number-theory preprocessing as a black box and is not benchmarked here.

In particular the exponent remains below the cube-root endpoint-catalogue baseline even after allowing both \(D\) and the common divisor to vary. The comparison makes no claim to supersede all prior algorithms for this Diophantine search.

## Exact reference

The independent trial-factor scan verifies 16 complete input pairs, including \(D=2,X=200\) where the least answer \(t=2\) is nonprimitive and uses the Gaussian prime above 2. The code handles offsets and direct exceptional valuation checks separately. No Lean proof or new general cutoff is claimed.

~~~sh
python nonprimitive_shift.py
~~~
