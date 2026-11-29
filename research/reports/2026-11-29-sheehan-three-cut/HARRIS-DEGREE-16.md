# A conditional degree-16 second-cycle theorem

**Theorem.** Let $G$ be a simple 16-regular graph with a specified Hamilton cycle $C$, and $H=G-E(C)$. If every closed neighborhood in $H$ induces at least three red edges of $C$, then $G$ contains a second Hamilton cycle. This does not prove the same conclusion for arbitrary degree-16 graphs, nor does it address the full degree-four conjecture.

We adapt [Liu–Liu–Ning, arXiv:2611.06985v1, Sections 2–3](https://arxiv.org/html/2611.06985v1). The original paper applies the Harris resampling criterion to obtain the unrestricted even-degree threshold 18. The extra condition here gives two forced variables in each resampled neighborhood miss.

## Forced variables and new load bounds

Use the path cut $P=C-\rho$, its alternating sides $A,B$, and the family of distinct green closed neighborhoods, each of size 15. Use the paper's Bernoulli variables on $B$ and red-stable selection rule. For a set $D$ not containing $\rho$ put $Z=D\cap B$, $f=|D\cap A|$, and $\mathcal F=\{N_P(a):a\in D\cap A\}$. The miss events in [their Lemma 3.4](https://arxiv.org/html/2611.06985v1) specify value 0 on $Z$ and 1 on a minimal transversal $R$ of $\mathcal F$ disjoint from $Z$.

Every induced red edge from $a\in A\cap D$ to $z\in Z$ forces the other red neighbor $x$ of $a$ into $R$. If there is no other available neighbor outside $Z$, no miss atom exists. A specified $x$ can be forced by at most two such red edges, one for each of its red neighbors. Since $D$ induces three or more red edges, every nonempty atom family for $D$ has at least two fixed, distinct forced vertices.

Use
$$
\alpha=179/250,\quad \beta=69/200,\quad p=329/1000,\quad q=671/1000,\quad
\theta=\beta/\alpha^2.
$$
The exact inequalities for the path-cover recurrence of their Lemma 3.5 are preserved with these constants:
$2\beta\le\alpha$, $\beta+\beta^2\le\alpha^2$, $\alpha\beta+\beta^2\le\alpha^3$, $\beta\le\alpha^2$, and $\beta\le\alpha$. Deleting a specified $x\in R$ and the constraints it meets maps injectively to minimal covers of the reduced family (their Claim 2), stripping at most two constraints. Thus conditioning on a forced variable improves the basic envelope by $\theta$. Deleting both forced vertices gives total atom weight at most $\alpha^{15}\theta^2$ for this $D$.

For a fixed bit $b\in R$ with incidence $d\in\{1,2\}$ in $\mathcal F$, delete $b$ and then a different mandatory variable $x$ (one of the two fixed ones). Its forcing pair $\{x,z\}$ with $z\in Z$ survives the deletion of $b$. The total weight of such atoms is bounded by
$$
\alpha^{|Z|}\beta^2\alpha^{f-d-2}\le d\beta\alpha^{14}\theta,
$$
using $1\le2\alpha$ when $d=2$. If the second deletion removes only one constraint the displayed estimate is still an upper bound. Hence the two per-variable loads obey
$$
\Lambda_0\le15\alpha^{15}\theta^2,\qquad
\Lambda_1\le30\beta\alpha^{14}\theta.
$$
For the first bound a fixed vertex belongs to at most 15 distinct closed neighborhoods. For the second bound each red neighbor of the fixed bit belongs to at most 15 such sets, and counting occurrences weights by $d$.

## Resampling criterion and terminal assignments

Set $L_0,L_1$ to the displayed upper bounds and $\eta_0=q(1+L_1)/\alpha,\ \eta_1=p(1+L_0)/\beta$. The checked rational inequalities are $p\le q^2$, $\eta_0,\eta_1<1$, and
$$
q^{15}+\max(\eta_0,\eta_1)^8<1.
$$
Any small atom has $|Z|+2|R|\ge15$ and $|Z|+|R|\ge8$. Therefore in the condition of their Corollary 2.6 the self term is at most $q^{15}$ and the normalized correction term is at most $\max(\eta_0,\eta_1)^8$. Thus the resampling algorithm terminates avoiding every neighborhood missing $\rho$, in the same atomic analysis as the source paper.

For each unresampled neighborhood containing $\rho$, use the source's usual terminal correction bounds and unmodified path-cover envelope without forced-variable savings, obtaining failure probability at most $\alpha^{14}$. There are at most 15 such neighborhoods, so $15\alpha^{14}<1$ yields a simultaneous successful terminal assignment with positive probability. The resulting nonempty red-stable green-dominating set gives a second cycle via Thomassen's sufficient condition, cited as Lemma 3.1 in Liu–Liu–Ning.

## Why tuning the original uniform bounds alone is insufficient

For the source's separate uniform envelopes $L_0=k\alpha^k$, $L_1=2k\beta\alpha^{k-1}$, requiring each of the two correction ratios to be at most 1 forces
$$
1\le \frac{\alpha}{1+2k\beta\alpha^{k-1}}+
       \frac{\beta}{1+k\alpha^k}.
$$
A path consisting of a single edge with two singleton vertex covers forces $2\beta\le\alpha$ if the uniform path bound is kept. For fixed $0<\alpha<1$ the right side is convex in $\beta$, so its maximum on $[0,\alpha/2]$ is an endpoint. At 0 it is $\alpha<1$. At $\alpha/2$ it is $3\alpha/[2(1+k\alpha^k)]$, maximized when $\alpha^k=1/[k(k-1)]$, with value $3(k-1)[k(k-1)]^{-1/k}/(2k)$. For $k=16$ this is strictly less than 1 because $45^{16}<240\cdot32^{16}$; for $k=15$ the same holds by $7^{15}<210\cdot5^{15}$. This is a barrier only to those envelope-and-correction inequalities, not to all uses of the Local Lemma.

Lean and the exact rational script verify the numerical inequalities. The conditional graph theorem depends on the cited resampling and second-cycle lemmas and is not fully formalized. No claim of an unrestricted degree-16 result or literature priority.
