# Two long lines that almost cover must lie in one plane at height six

Fix $0\le\delta<1/8$ and take $L^2\ge\max\{400,88/(1-8\delta)\}$. For all sufficiently large $n$ depending on $\delta$ and $L$, suppose two rank-two closed lines of sizes at least $L\sqrt n$ in a normalized height-six Frankl counterexample cover at least $(1-\delta)n$ points. They lie in a unique rank-three closed plane. Here normalized means either a smallest empty-set-free strict-majority counterexample, or one in which all singleton deletions are present. If the lines intersect, this follows from [the intersecting-line result](frankl-height-six-intersecting-long-lines.md). This note handles disjoint lines and does not exclude the resulting common-plane case.

Let the lines be $H_1,H_2$, sizes $k_1,k_2$, let $m=\min(k_1,k_2)$ and $d=n-k_1-k_2$. Write $|G|=2t$, and assume no common rank-three closed plane exists. Then the number $J$ of joint containers is at most $d+1$: if present the joint closure must have rank at least four, so its upper fiber has height at most two and at most $d$ free points. Let $R$ be the complements containing neither line. The half-frequency marginal and the singleton-or-empty proper traces on either line give $g(H_i)\ge(1-1/(k_i-1))t$. The [uniform-cap argument](frankl-height-six-linear-exterior.md) gives
$$
t\le5(B(n-k_i-1)+n)\le(5/2)n^2,
\qquad B(s)=1+s+\binom s2
$$
for $k_i\ge16$: $B(n-k_i-1)+n\le B(n-4)+n\le n^2/2$. Hence
$$
|R|\le t((k_1-1)^{-1}+(k_2-1)^{-1})+J\le 11n^2/m.
$$
Here $1/(k_i-1)\le2/m$ and $J\le n$.

## One direction supports almost all cross pairs

Let $I_2$ be the labels $y\in H_2$ appearing in some member containing $H_1$ but not $H_2$. Define $I_1$ symmetrically. Any pair $(x,y)\in I_1\times I_2$ yields a member of $R$ by intersecting its two corresponding witnesses. Their traces on $H_1,H_2$ are exactly $\{x\},\{y\}$, so choosing any witnesses gives an injection and $|I_1||I_2|\le|R|$.

Use the singleton-closure normalization of the [two-line near-cover bound](frankl-height-six-rank-two-near-cover.md). For defects $e_x\ge0$ with $\sum_x e_x\le n$, any cross pair has at least $n-1-e_x-e_y$ containers. Take $\eta=(1-8\delta)/8$ and call an endpoint good if $e_x\le\eta n$. There are at most $1/\eta$ bad points. A good pair with neither support direction has at least $(1-\delta-2\eta)n-2\ge n/2$ containers in $R$, for large $n$. An $R$-member contains at most one cross pair. The product of the numbers of good nonsupported points on the two sides is therefore at most $22 n/m$.

On one side, good nonsupported points number at most $\sqrt{22n/m}$, so the supported points number at least half of that side for large $n$ (since $m\ge L\sqrt n$). Relabel the lines so that $|I_2|\ge k_2/2$. The reverse support satisfies
$$
|I_1|\le 22n^2/(mk_2),
\qquad |I_1|/k_1\le \frac{44}{1-\delta}\frac n{m^2}<1/4,
$$
using $k_1k_2=m\max(k_1,k_2)\ge m(1-\delta)n/2$ and $L^2\ge400$. Thus at least $k_1/2$ good $x\in H_1$ have no reverse support.

Fix any good $y\in H_2$ and sum its cross-pair container counts over these $x$. The $H_2$-only class contributes zero, the joint class at most $J$ per pair, and the $R$-members at most $|R|$ in total. The number $f(y)$ of $H_1$-only members containing $y$ therefore satisfies
$$
f(y)\ge (1-\delta-2\eta-22/L^2)n-2.
$$
In particular this is at least $7\delta n+((1-8\delta)/2)n-2$ and at least $n/2$ for large $n$. The first follows from $2\eta=(1-8\delta)/4$ and $22/L^2\le(1-8\delta)/4$; for the second the coefficient is at least $1/2+3\delta$, and when $\delta=0$ the independent bound $L^2\ge400$ makes it strictly greater than $1/2$.

For a good $y$, the closure $P_y$ of $H_1+\{y\}$ has rank three. Otherwise the $H_1$-only members counted by $f(y)$ form an intersection-closed height-at-most-two fiber, fixed on the two lines to $H_1+\{y\}$ with at most $d$ other coordinates. This gives $f(y)\le d+1$, a contradiction. Two distinct good $y$ yield distinct planes because two labels of $H_2$ generate that entire line. The classes counted by $f(y)$ are disjoint, as their members contain exactly one label of $H_2$. It follows that $2t\ge\sum_{y\ \mathrm{good}} f(y)=\Omega(mn)$, so $t/n\to\infty$.

## The low labels belong to a single plane

Put $A=\{X:H_1\subseteq X\}$, $h=|A|$. For every rank-three plane through $H_1$, its difference from $H_1$ is a block: these blocks are disjoint, and every member of $A$ either takes the entire block or none by closure. Distinct planes have at most $n$ joint containers (their joint closure, if it exists, has rank at least four). For each of 16 good $y$, its plane has at least $h-t$ containers, from the marginal of $y$. Their occurrence classes have union size at least $16(h-t)-120n$, hence $h\le16t/15+8n$.

Call a block high if it occurs at least $2t/9$ times in $A$. Five would imply $h\ge 10t/9-10n$, contrary to $t>405n$ for large $n$. Every exterior point not in a rank-three block has at most $n$ containers in $A$ (its closure with $H_1$ has rank at least four, or does not exist). Thus other than the at most four high blocks, all exterior points are low: their $A$ frequency is less than $2t/9$.

Each low point occurs in over $7t/9$ members outside $A$, whose total size is at most $(1+1/(k_1-1))t$. Any at most four low points have at least $(1/9-3/(k_1-1))t>n$ common containers in that exterior family. Consequently their common closure has rank at most three. Greedily choose low points outside the preceding closure until all are included in one rank-at-most-three closed set $Q$; more than three choices would raise the rank above three. A witness outside $A$ contains $Q$, so $|Q\cap H_1|\le1$. Since there are many good $H_2$ points in distinct blocks and at most four high blocks, at least two such points are low. Thus $Q$ contains $H_2$.

## The decisive partial-fiber bound

Fix a good low $y\in H_2$. Each $H_1$-only member counted by $f(y)$ is determined by its trace on $Q$ and its choice of high blocks: the trace records all low exterior labels, and $H_1$ is fixed. A trace contains $y$, meets $H_2$ only there, and is proper on $Q$. It is therefore the singleton $y$ or a rank-two line through $y$. Distinct lines through $y$ use disjoint additional points, all outside $H_2$. There are at most $1+|Q\setminus H_2|\le d+2$ such traces. Members choosing at most one high block thus contribute at most $5(d+2)$.

For a member choosing at least two high blocks, consider the closure of $P_y$ and any two corresponding high planes. Its rank is at least four. There are at most six rank-five closures arising from choices of high pairs, each with at most one container. Distinct rank-four closures cannot share a high plane, since their intersection would then contain that plane and $P_y$, and would already have rank at least four. There are at most two such rank-four closures, each involving at least two of the at most four high planes. For each, its $H_1$-only fiber on the trace $H_1+\{y\}$ is intersection-closed of height at most two and has at most $d$ free labels, so contributes at most $d+1$. Altogether
$$
f(y)\le5(d+2)+2(d+1)+6=7d+18.
$$
This contradicts the lower bound and proves the unique common plane must exist.

The proof does not claim a resolution of height six or a literature priority. The Lean companion checks the support-product injection and numeric gap; the rank and high/low arguments above remain a paper proof.

The family argument and the square-root scale were independently audited. The replay checks the exact residual intersection witnesses on 3,200 generated intersection-closed families (24,168 distinct cross-pair witnesses), and 6,553 rational parameter margins. These are supporting checks, not existence claims about Frankl counterexamples.
