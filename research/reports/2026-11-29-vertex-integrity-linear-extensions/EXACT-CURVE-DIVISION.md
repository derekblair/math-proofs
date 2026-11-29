# A deterministic exact-division evaluator on the Kronecker curve

The translated Kronecker curve of the main proof already guarantees that each needed leading recurrence polynomial is nonzero as a polynomial in one new indeterminate $z$. There is a second, somewhat simpler evaluator: stay over that indeterminate, clear all output denominators once, and divide **exactly** rather than sampling nonsingular integer points. It gives the same fixed-parameter bit-time bound and handles the same singular target values.

Let $M=\sum_t N_t$, let $D$ be the coordinate degree bound used for the cube series, and let $C\ge1$ clear the coefficients of all fixed rational factors $P_t(y)-1$ and $J(y)$. For all $0\le j\le M$ define
$$
H=M!\ C^{M+1}\ ((D(M+1)+1)!)^s,\qquad
B_j(z)=H A_j(N_1+z^{w_1},\ldots,N_T+z^{w_T}).
$$
Each $B_j$ lies in $\mathbb Z[z]$. In a binomial-expansion summand indexed by $t_1+\cdots+t_T=j$, the denominator of the symbolic binomials divides $\prod_i t_i!$, which divides $j!$ and therefore $M!$. The chosen power of $C$ clears the fixed polynomial factors through degree $M$ and the Jacobian. A cube monomial has individual exponents at most $D(j+1)$; its integral denominator is a product of $s$ integers each at most $D(M+1)+1$ and divides the displayed factorial power. These divisibilities hold coefficientwise on substituting the curve, not just at positive integer $z$.

Take the polynomial recurrence over $\mathbb Z[j,\beta]$ after clearing its fixed rational denominators. Evaluate those polynomial coefficients on the same translated curve. Once past the finite universal exceptional indices, the leading polynomial is nonzero by the base-encoding argument, even if its constant term vanishes. The recurrence is homogeneous, so multiplication of every sequence term by the same $H$ leaves it valid. At each step it has the form
$$
Q_j(z)B_{j+r}(z)=
-\sum_{\ell<r}Q_{j,\ell}(z)B_{j+\ell}(z).
$$
All terms on the right are already computed, and division by $Q_j$ is exact in $\mathbb Z[z]$ because the original coefficient identity proves that the unknown quotient is the displayed integer polynomial. The precomputed first finite segment is obtained from the literal binomial expansion and multiplied by $H$. After the traversal, the specialized integral is $\sum_{j=0}^{M}B_j(0)/H$. In particular one never substitutes $z=0$ into a nonunit divisor.

Here are explicit size bounds. The degree of $B_j$ is at most $j\max_t w_t=O_{k}(n)$, while the degrees of $Q_{j,\ell}$ are parameter-bounded. The coefficient height of every true $B_j$ is $O_k(n\log(n+2))$ bits: use the coefficient $\ell_1$ norm, the bound $N_i+h+1\le2n+1$ for each translated falling-factorial term $N_i+z^{w_i}-h$, parameter-fixed polynomial norms, and at most $(j+1)^T$ expansion tuples; multiply by $H$ of the same bit bound. The recurrence coefficient polynomials have $O_k(\log(n+2))$-bit coefficients, since their coefficient degrees in $j,N$ are parameter-bounded. Fixed-degree multiplication and standard leading-term polynomial division need $O_k(n)$ integer arithmetic operations at each index. Divisions of leading coefficients are always exact. At each division step the remaining numerator is the divisor times the uncomputed lower-degree tail of the **true** quotient, which also bounds intermediate coefficient heights by the same order. The initialization, integer arithmetic and final constants therefore give a fixed polynomial exponent in $n$; naive grade-school arithmetic already suffices.

The reference exact-division replay applies this method to an explicitly known two-parameter recurrence and checks every resulting integer polynomial against independent binomial evaluations. This is a cross-check of singular evaluation, not an implementation of the general diagonal generator. The root-counting and interpolation evaluator in the main proof remains independently valid.
