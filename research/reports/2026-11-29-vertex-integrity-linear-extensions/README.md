# Exact linear-extension counting is FPT by Hasse vertex integrity

**Draft theorem.** One can count, lexicographically rank/unrank, and uniformly sample the linear extensions of an $n$-element poset $P$ in $f(k)n^{O(1)}$ bit time, where $k$ is the vertex integrity of its undirected Hasse graph. A certificate is a set of $s$ anchors whose removal leaves components of size at most $b$, with $s+b\le k$; it need not be supplied.

The algorithm uses bounded-size component volume polynomials and a uniform exact procedure for integrating products of their large powers. The novel ingredients proposed here are the fixed-parameter use of effective diagonal elimination and deterministic handling of singular target exponents. Lean verifies the finite coefficient encoding, the reversed-diagonal index calculation, and that the deterministic guard scan leaves enough samples, not the entire theorem. Direct Google search result pages could not be inspected; no firstness is claimed.

## 1. Find the anchors and derive bounded-degree local polynomials

If a witness is not supplied, try increasing $k$ and all splits $s+b=k$. When the current residual graph has a component larger than $b$, obtain a connected set of $b+1$ vertices by growing inside that component. Any successful further deletion must remove one of this set, so branch on those vertices and spend one of the $s$ deletions. An empty budget fails if an oversized component remains. This takes $k^{O(k)}n^{O(1)}$ time through the first feasible $k$. Only the cover graph is used; if the input gives the full poset, its transitive reduction is polynomial-time.

For independent uniform real coordinates on the vertices, every linear-extension chamber has volume $1/n!$. The event consisting of all true cover inequalities is the disjoint union, up to null hyperplanes, of these chambers. Fix one of at most $s!$ possible increasing orders of the anchors. Write $g_0,\ldots,g_s$ for the consecutive gaps between them and the endpoints 0,1, so the gaps are nonnegative and sum to 1. Passing from the ordered $s$ anchor coordinates to the first $s$ gaps has Jacobian 1. Discard anchor orders that violate a cover on two anchors.

Once the anchor coordinates are fixed, constraints of different residual components are independent: every cover either is internal to a single component, meets an anchor, or connects two anchors. For each component $C$, enumerate the $(s+1)^{|C|}$ assignments of its vertices to gaps. Reject an assignment if a cover is reversed across gaps, or if a cover to an anchor is violated. In each gap, the remaining internal cover inequalities form a poset on $m_i$ vertices. Its chamber count $e_i$ gives volume $e_i g_i^{m_i}/m_i!$. Multiply these factors and sum over feasible assignments. Thus a component contributes an explicit homogeneous rational polynomial $F_C(g)$ of degree $|C|\le b$; the local exact counts can simply enumerate at most $b!$ orders. Internal cover edges that are transitive consequences of edges through anchors are handled by the assignments, with no additional comparabilities imposed.

Only a computable function of $s+b$ many different polynomials can appear: each is determined by a directed graph on at most $b$ component vertices and their finite incidence patterns to the $s$ ordered anchors. Group equal polynomials into the types $F_1,\ldots,F_T$ with integer multiplicities $N_t$. Zero types with positive multiplicity contribute zero; an empty product is permitted. The desired count contribution for this anchor order is
$$
n!\int_{\Delta_s}\prod_{t=1}^T F_t(g)^{N_t}\,dg,
$$
where $\Delta_s$ uses coordinates $g_0,\ldots,g_{s-1}$ and $g_s=1-\sum_{i<s}g_i$. For a zero-dimensional simplex simply evaluate at its single gap 1. The same formula counts indirect incompatibilities of anchors by giving zero volume when needed.

## 2. Generic moment series as an ordinary complete diagonal

Use stick breaking $g_{i-1}=y_i\prod_{h<i}(1-y_h)$ for $1\le i\le s$ and $g_s=\prod_{h=1}^s(1-y_h)$, with $0\le y_i\le1$. Its Jacobian $J(y)=\prod_{i=1}^s(1-y_i)^{s-i}$ is a fixed polynomial. Write $P_t(y)$ for $F_t$ after this substitution. The following evaluation method applies to **any fixed rational polynomials** $P_t,J$ of bounded degrees in a bounded number of variables.

Use symbolic exponents $\beta=(\beta_1,\ldots,\beta_T)$ over $K=\mathbb Q(\beta)$. Introduce a pencil parameter $u$ and define coefficientwise integration
$$
I(u;\beta) = \int_{[0,1]^s}J(y)\prod_{t=1}^T(1+u(P_t(y)-1))^{\beta_t}\,dy
=\sum_{j\ge0} A_j(\beta)u^j.
$$
There is no analytic convergence assumption here: the power factors are binomial series with constant term 1 in $u$, so each coefficient is a polynomial in $y$. The polynomial $A_j(\beta)$ has total degree at most $j$, and any bounded initial set of it is computable by literal polynomial expansion and termwise cube integration. For $\beta=N$, the pencil is a polynomial of degree at most $M=\sum_t N_t\le n$, so the needed value is $\sum_{j=0}^M A_j(N)$.

Let $D\ge1$ bound the degree in each variable of all $P_t$ and $J$, and set
$$
Y=\prod_{i=1}^s y_i^D,\qquad L(y)=\sum_{a\ge0}\frac{y^a}{a+1}.
$$
Construct the formal series
$$
G(v,y)= v^D\,Y\,J(y^{-1})\prod_t\!\left(1+v^D Y(P_t(y^{-1})-1)\right)^{\beta_t}\prod_{i=1}^s L(y_i).
$$
The apparent inverses do not cause negative exponents: $Y$ clears each coefficient factor by the definition of $D$, and the $v$-dependent bases start with 1. The coefficient on the complete diagonal with degree $D(j+1)$ is exactly $A_j(\beta)$. Indeed each monomial $y^\mu$ from the inner $u^j$ coefficient and $y^\nu$ from $J$ has reversed exponent $D(j+1)-\mu_i-\nu_i$. The unique compensating term in $L(y_i)$ has degree $\mu_i+\nu_i$ and weight $1/(\mu_i+\nu_i+1)$, exactly its cube integral. All degrees not divisible by $D$, and degree zero, vanish.

Each symbolic power is hyperexponential over $K$ (each partial logarithmic derivative is rational); $L$ is D-finite, with $L'(y)=1/[y(1-y)]-L(y)/y$. Thus $G$ has an effective finite differential system over $K$. Complete diagonals effectively satisfy a scalar ordinary differential equation; see [Chen, Chyzak, Ma and Zhu, arXiv:2506.22011v2, §2 and Theorem 4.20](https://arxiv.org/abs/2506.22011v2), building on Lipshitz. For this specific series the [self-contained elimination appendix](EFFECTIVE-DIAGONAL-ELIMINATION.md) proves effectiveness directly over the symbolic field by a finite-dimensional rational derivative system and coefficient-residue elimination. No external black-box program is needed for the existence or computability of the parameter-only preprocessing.

A scalar differential equation produces a nonzero polynomial recurrence for the diagonal coefficients by matching powers of its single variable. To obtain a recurrence for $A_j$, choose a nonzero shift in that diagonal recurrence, restrict the coefficient index to the residue class where that shift meets a multiple of $D$, and discard all shifts landing on other residues. Reindex the remaining coefficients; the chosen polynomial remains nonzero upon the affine substitution of the index. After clearing denominators and translating the initial index by a fixed amount, write the result as
$$
p_r(j,\beta)A_{j+r}(\beta)=-\sum_{\ell<r}p_\ell(j,\beta)A_{j+\ell}(\beta),\qquad p_r\ne0.
$$
This is an identity of polynomials in $\beta$. A finite initial range may be treated directly. The largest shift $r$, operator coefficients and polynomial degrees depend only on the input templates, hence on $s+b$, not on $N$.

## 3. Exact deterministic specialization past singularities

The tempting algorithm of setting $\beta=N$ and following this recurrence can fail at singular indices. We avoid **every** exceptional specialization deterministically, without guessing a valid numeric recurrence or requiring unknown derivatives at a generic point.

There are only finitely many integer indices $j$ at which $p_r(j,\beta)$ is identically zero in $\beta$: pick any nonzero coefficient polynomial in $j$ of $p_r$ and bound its integral roots. This finite cutoff depends only on the polynomial family. Directly compute a fixed initial segment of $A_j$ extending through the last such index plus the recurrence order. If $M$ is smaller than the segment, stop there.

Let $B$ bound the individual $\beta_t$ degrees of $p_r$, and take $C=\max(2,B+1)$, $w_t=C^{t-1}$. For a positive integer $z$, evaluate along
$$
\beta_t(z)=N_t+z^{w_t}.
$$
At a remaining recurrence index $j$, the polynomial $p_r(j,\beta)$ is nonzero. Translation by $N$ preserves nonzeroness and degree bounds. Distinct monomials of individual degrees at most $B$ have distinct exponents $\sum_t a_t w_t$ after the translated variables are mapped to powers of $z$; this is ordinary base-$C$ injectivity. Hence $p_r(j,\beta(z))$ is a nonzero univariate polynomial of parameter-bounded degree. Across $O(M)$ indices, at most $f(s+b)M$ positive integer values of $z$ are excluded. Detect bad values by exact evaluation and skip them.

For each good $z$, compute $A_0(\beta(z)),\ldots,A_M(\beta(z))$ in $O_{s+b}(M+1)$ rational operations from the initial segment and recurrence. Their sum
$$
Q(z)=\sum_{j=0}^{M}A_j(\beta(z))
$$
is one ordinary polynomial in $z$ of degree at most $M\max_t w_t$. Take that degree plus one good integer samples, scanning only $O_{s+b}(M+1)$ candidates. Evaluate $Q(0)$ exactly by rational Lagrange interpolation. This is the desired specialized integral, even if **every** useful first recurrence step at $z=0$ is singular. There is no evaluation at poles, no nonuniform choice of parameters, and no division by a zero term. The [exact-division variant](EXACT-CURVE-DIVISION.md) stays over the same curve in an integer polynomial ring and avoids interpolation altogether.

## 4. Bit complexity, ranking, and examples

Templates are drawn from a finite, effectively enumerable repertoire for fixed $s+b$, so the maximum running time of the parameter-only elimination across them is a computable $f(s+b)$. The integer interpolation arguments $z$ have $O_{s+b}(\log(n+2))$ bits, as do all $\beta_t(z)$. The exact coefficients $A_j(\beta(z))$ have $O_{s+b}(n\log(n+2))$ bits: expand their defining products with binomial factors (at most $(1+\max\beta_t)^j$ in magnitude per product), use parameter-fixed coefficient norms/denominators, and note that each integrated cube monomial's denominator divides a denominator bounded by a product of $s$ factorials of arguments $O_{s+b}(n+1)$. The number of coefficient choices adds only a polynomial-factor logarithm to the bound. Rational additions, divisions and reductions at a recurrence step involve a fixed number of terms of that size. Lagrange numerators and denominators are products over $O_{s+b}(n+1)$ bounded integer differences and such coefficients, so polynomially many bits suffice even for naive exact arithmetic. The number of recurrence steps and interpolation arithmetic operations is polynomial with a fixed exponent, and multiplying by $n!$ is polynomial as well. Summing the finitely many anchor orders proves the claimed bit-time bound.

To rank or unrank, branch by the next minimal vertex, using exact counts of all completions of each prefix. Removing an ideal keeps an upper filter, whose new Hasse graph is exactly the induced restriction of the old Hasse graph: if an intermediate vertex in a remaining comparison had been removed, its lower endpoint would have been removed too. Therefore integrity does not increase and the supplied certificate restricts. There are only polynomially many conditional counts. Choosing an exactly uniform integer rank and unranking gives a uniform linear extension.

The theorem is distinct from the treewidth and feedback-vertex-set hardness of [Eiben et al., ESA 2016](https://doi.org/10.4230/LIPIcs.ESA.2016.39) and the companion [star-deletion reduction](https://github.com/derekblair/math-proofs/pull/194): the star leaves there can grow without limit in a retained component. It extends the supplied Hasse-vertex-cover case in [#187](https://github.com/derekblair/math-proofs/pull/187) to residual components of parameter-bounded size. Searches considered vertex integrity, bounded components, gap-integration and cover-graph parameterizations; a public exact matching theorem was not identified in those indexed results. This is not proof of priority.


### Exact pairwise probabilities and balance checks

For any incomparable $x,y$, add the arc $x\to y$ to the original Hasse DAG and take the transitive closure to represent the poset conditioned on $x$ preceding $y$. Every cover in this new order belongs to the old presenting DAG plus that one arc: a shortest witnessing path of length greater than one would exhibit an intermediate element. Consequently its Hasse graph is a subgraph of the old cover graph plus one edge. Add $x$ to the old anchor set if necessary; the residual component bound cannot grow. The modified instance therefore has integrity at most $k+1$. Dividing its extension count by the original count gives the exact probability that $x$ precedes $y$ in a uniform extension. Lean verifies the added-edge cover restriction and the exact orientation-event cardinality identity for extension position maps. Checking all pairs finds an exact balance-maximizing pair and determines whether the given input satisfies the $1/3$–$2/3$ condition in FPT time. This is a per-input test, not a proof of the conjecture. A separate [small-integrity balance result](BALANCE-BY-INTEGRITY.md) explains the exact-half symmetry from repeated components and exhausts integrity at most three.

## Full jump-count histograms

The [jump histogram extension](JUMP-HISTOGRAM.md) counts, ranks, and uniformly samples linear extensions at any given jump count, still FPT by Hasse integrity. Binomial moments contract required bump paths. At most a parameter-bounded number of components meet selected anchor edges; the remaining polynomial factors use the same diagonal argument with an extra formal marker and exact bivariate division. This is distinct from counting optimum orders by Hasse treewidth.

## 5. Verification boundaries

The independent component identity replay compares 907 exact counts against labelled literal linear extensions. A separate polynomial replay compares 147 labelled posets and 217 fixed-anchor integrals against independent Dirichlet expansion and literal counts, including 963 evaluations for an intentionally singular recurrence. The reference singular/diagonal replay verifies translated-interpolation behavior and the exact stretched-diagonal indexing on rational cube polynomials. These are exact arithmetic, not floating-point tests. They do not implement the general rational-matrix operator generator used in the written algorithm. The Lean support verifies base encoding injectivity, coefficient recovery, reversed-diagonal arithmetic, and a sufficient number of good samples from degree bounds on the forbidden polynomials; no end-to-end universality or complexity claim is Lean-verified.

[Weighted optimum counts](WEIGHTED-OPTIMUM.md) extend the positive-reward problem to arbitrary binary cover weights and separate it from exact score counting, which is #P-complete even at integrity two.

[Signed cover-bump optimization](SIGNED-OPTIMIZATION.md) allows arbitrary negative costs as well as rewards and still finds an exact optimum and a witnessing extension in FPT time. Its gap-shuffle proof does not claim signed optimal counting.

[Signed optimal counts and exact sampling](SIGNED-OPTIMAL-COUNTS.md) extend optimization with bounded deviations, exact inclusion–exclusion shuffles, and bounded marker extraction. Arbitrary prescribed scores remain distinct and hard.
