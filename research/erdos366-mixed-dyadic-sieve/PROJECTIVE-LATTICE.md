# Fixed-ordinate cubefull search via projective lattices

For positive binary integers $D,X$, find the least positive $t$ with $t^2+D^2\le X$ cubefull, or certify none, in Las Vegas expected $X^{1/6+o(1)}$ bit time. Randomness affects time, never correctness. Scope: the finite search with supplied ordinate, not full Erdős #366 or an unbounded result. Comparison is against the same search's earlier deterministic $X^{3/14+o(1)}$ bound, not a literature-optimality claim. No Lean claim.

The exponent is for the nontrivial range $D^2<X$. Outside it the algorithm rejects after reading and comparing the input; a polynomial in the input bit lengths can be added to cover arbitrary encodings.

## Rows and local congruences

Use the [existing power/offset reduction](NONPRIMITIVE-VARIABLE-SHIFT.md) for each actual common divisor $g\mid D$. It leaves a primitive search with local ordinate $d=D/g$, cutoff $Y=\lfloor X/g^2\rfloor$, three Gaussian factor exponents $3,4,5$, and an optional fixed exceptional factor $C$. After choosing the largest norm factor as the free variable $z$ of exponent $e$, each row is $\operatorname{Im}(Kz^e)=d$ and $|z|\le R=(Y/N(K))^{1/(2e)}$, with $K$ containing the remaining factors, the unit, and $C$. The row explicitly checks positivity, norm, gcd and exceptional valuations before accepting any candidate, just as before.

Every sought $t_0+i d$ has norm coprime to $d$ by $\gcd(t_0,d)=1$. Thus both $N(K)$ and $N(z)$ must be units at every prime dividing $d$. Drop a row immediately if $\gcd(N(K),d)>1$. For a prime power $p^a\parallel d$, normalize either $z=(x+i)q$ when the imaginary coordinate $q$ is a $p$-unit, or $z=(1+ix)u$ when $q$ is not a unit and the real coordinate $u$ is. The latter chart has $x\equiv0\pmod p$ and is disjoint from the first. Retain only $x^2+1$ a $p$-unit. In either chart, let $F(x)$ and $G(x)$ be the imaginary and real parts of $K(x+i)^e$ or $K(1+ix)^e$, respectively. Then
\[
(x^2+1)F'(x)=e(xF(x)-G(x))
\]
in the first chart, and the sign before $G$ is plus in the second. If $F(x)\equiv0\pmod p$, the norm identity $F(x)^2+G(x)^2=N(K)(1+x^2)^e$ makes $G(x)$ a $p$-unit. Consequently $v_p(F'(x))=v_p(e)=v$ exactly.

For $v=0$, find all roots mod $p$ and lift each admissible root uniquely mod $p^a$. The polynomial mod $p$ is not identically zero: with odd $e$ its extreme coefficients include each of the real and imaginary components of $K$ up to signs; with even $e$ either an extreme coefficient or a coefficient of degree $e-1$ is a unit, since $p\nmid e$. To find all its roots over an odd prime field, first compute the squarefree fully split part $\gcd(F,x^p-x)$ by modular powering. A uniformly random polynomial of degree smaller than this part's degree has independent uniform evaluations at its roots by the polynomial Chinese remainder theorem. Split by the gcd with the polynomial and with its $(p-1)/2$ power minus one; any designated pair of distinct roots has an absolute positive probability of being split (e.g. by distinct nonzero quadratic characters, probability at least $2/9$). Repeat until a proper split occurs, then recurse. Completeness is certified by coprime factors of degrees adding to the original degree; this is the root-only Cantor–Zassenhaus algorithm. The $p=2$ scan is constant. This costs expected polynomial time in $\log p$ for the fixed degrees, with no unverified factoring assumption.

For $v>0$, $p$ is from the fixed set of divisors of $e$. If $a\le 2v+1$, enumerate literally modulo $p^a$. Otherwise enumerate the retained chart roots $r$ modulo $p^{2v+1}$. For each such $r$, construct one residue $s$ modulo $p^{a-v}$ with $F(s)\equiv0\pmod{p^a}$: begin with $k=v+1$ and an integer representative divisible in value by $p^{k+v}$, then replace $r$ by $r+b p^k$ using
\[
F(r)/p^{k+v}+bF'(r)/p^v\equiv0\pmod p.
\]
Taylor makes the higher terms vanish since $2k\ge k+v+1$, and the derivative quotient is a unit. Increment $k$ until $a-v$. The final representative can be reduced modulo $p^{a-v}$ without changing the root property. On the ball $y\equiv s\pmod{p^{v+1}}$, Taylor also gives the **equivalence** $F(y)\equiv0\pmod{p^a}$ iff $y\equiv s\pmod{p^{a-v}}$: if $h=v_p(y-s)<a-v$, the linear term has exact valuation $h+v$, strictly below the constant valuation and higher term valuations. Every original root appears in at least one enumerated ball and duplicate residues can be removed. This includes the singular prime 2 at exponent 4.

Thus each local root needs only one primitive-coordinate linear congruence, with modulus $m_p=p^a$ in the ordinary or small-singular case, and $m_p=p^{a-v}$ in the large-singular case. There are $O_e(1)$ local choices per prime, so $d^{o(1)}$ combinations. For a combination drop the chart inequalities (necessary conditions are enough at this step) and intersect the kernels; the resulting rank-two sublattice of $\mathbb Z^2$ has determinant $M=\prod m_p\ge d/e$. To build a basis, start with the standard one. For another local congruence $L(z)=0\pmod m$, at least one of the two basis values is a unit mod $m$ since the previous determinant is prime to $p$ and $L$ is primitive. Swap if necessary; if the first value $u=L(a)$ is a unit, replace $(a,b)$ by $(m a,b-(L(b)u^{-1}\bmod m)a)$. This gives the complete kernel and multiplies the determinant by $m$.

## At most $O(1+R/\sqrt d)$ lines per lattice

Gaussian-reduce the basis $(a,b)$ so $|b|\ge|a|$ and $|\langle a,b\rangle|\le |a|^2/2$. Then $M\ge(\sqrt 3/2)|a|^2$. Each wanted $z=k a+j b$ obeys
\[
|j|=|\det(a,z)|/M\le |a|R/M=O(R/\sqrt d).
\]
For each sampled integer $j$ isolate the roots of the degree-at-most-$e$ polynomial $\operatorname{Im}(K(k a+j b)^e)-d$ in the integer parameter $k$. Here $a,b$ and $k a+j b$ denote Gaussian integers via their real coordinate pairs, not extra multiplications by the imaginary unit. The polynomial is not identically zero: the underlying homogeneous form factors over the reals into $e$ mutually distinct real linear forms; on a line not through the origin at most one is a nonzero constant, while on a line through the origin the restriction is a monomial or zero, and $d>0$. Fixed-degree exact root isolation with integer verification costs polynomial time in the bit length. Exact candidate checking provides soundness even if coarse congruence lattices contain additional points. For $d=1$ no congruences are needed; use $M=1$.

## Complexity

For each row choose the cheaper of this algorithm and the existing continued-fraction intercept algorithm, using their respective arithmetic upper bound estimates. With the $d^{o(1)}$ in the modular bound absorbed into a common $X^{o(1)}$ factor, a row costs
\[
 X^{o(1)}\bigl[1+N(K)^{-1/(2e)}\min\{d^{1/e},Y^{1/(2e)}d^{-1/2}\}\bigr].
\]
If the raw scale $R$ or the norm test makes a row infeasible, reject. Choosing the less expensive row version only requires comparing fixed rational powers, or constant-factor rational approximations thereof.

The usual dyadic-box count of fixed pairs is at most $\widetilde O(Y^{1/6})$ overall, even before counting optional unit choices; with the bonus factor $N(K)^{-1/(2e)}$, the existing box calculation bounds the summed extra density by $\widetilde O(Y^{\eta_e})$ with $\eta_3=1/21$, $\eta_4=5/56$, $\eta_5=13/120$. These follow from the ratios $(1-i/(2e))/(i+e)$, $(1-j/(2e))/(j+e)$ and $(2-(i+j)/(2e))/12$ for the two other exponents $i,j$. The offset $C$ only decreases the bound and can be ignored here. The two functions of $d$ cross at $d=Y^{1/(e+2)}$, so the corresponding extra exponents are $4/35$, $11/84$, and $23/168$, all strictly less than $1/6$. Factor just the supplied ordinate, once, by the [Costa–Harvey Strassen bound](https://arxiv.org/abs/1201.2116) $D^{1/4+o(1)}\le X^{1/8+o(1)}$ after rejecting $D^2\ge X$. For required Gaussian split primes, use a Las Vegas random quadratic nonresidue and modular square root of $-1$, then the Gaussian gcd (the existing deterministic split-prime preprocessing is also sufficient). Total divisors and offset branches are $D^{o(1)}$ by the usual divisor and distinct-prime bounds; all residual cutoffs are at most $X$. The claimed overall time follows. Do not claim deterministic $X^{1/6+o(1)}$ or a memory theorem about the integer factorizer.

Related sources: [Cantor–Zassenhaus (1981)](https://doi.org/10.1090/S0025-5718-1981-0606517-5) for the finite-field root routine; [Costa–Harvey](https://arxiv.org/abs/1201.2116) for input factorization; [Gherga et al., Efficient resolution of Thue–Mahler equations](https://msp.org/ant/2025/19-4/ant-v19-n4-p02-p.pdf) for p-adic lattice sieving as related literature, not a claim that the general technique is new.

## Exact replay

Run `python projective_lattice_control.py` from this directory. The replay
compares 18,684 chart residues with literal modular enumeration (including
singular Hensel precision and both charts), 216 bounded row outputs with
literal Gaussian-coefficient boxes (72 planted), and 32 whole all-gcd
searches with direct factor testing of every candidate. The latter include
the nonprimitive answer 2 for (D=2,X=200) and the two mixed Gaussian
controls at larger ordinates. The replay uses small-prime enumeration and
exact rational polynomial root machinery. It exercises the completeness
and soundness conditions, not the asymptotic cost of the polynomial or
input-factorization routines.
