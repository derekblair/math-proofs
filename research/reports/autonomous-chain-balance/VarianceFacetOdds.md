# A second-moment refinement of first-facet odds

**Theorem (all finite posets).** Let \(v,u\) be distinct minima of an \(n\)-element poset \(P\). Put
\[
A=e(P+v<u),\quad B=e(P+u<v),\quad f=e(P-v),\quad g=e(P-u),\quad D=e(P-\{v,u\}),
\]
and let \(C=e(P/\{v,u\})\), merging the two minima into one with the union of their strict successors. Let \(h=e(Q+u_1+u_2)\), where \(Q=P-\{v,u\}\) and the two new incomparable minima are copies of \(u\), each below precisely the successors of \(u\) in \(Q\). Then
\[
\boxed{2Af\ge Ch.}
\]
The analogous inequality holds on exchanging the labels. In combination with the upper wedge bound in [MinimalFacetOdds.md](MinimalFacetOdds.md), this proves the exact **clone criterion**
\[
(n-1)Dh>nfg\quad\Longrightarrow\quad B<2A.
\]
Unlike the former first-count criterion \(f\ge g\), this can certify the less likely first element in some cases. A further general consequence is the strict near-tie window
\[
\boxed{40g\le41f\quad\Longrightarrow\quad B<2A.}
\]
Hence ratios in \([40/41,41/40]\) force a strictly one-third-balanced pair of minima. The previous window was \(203/200\) ([SharperNearTieMinima.md](SharperNearTieMinima.md)); the present proof improves its allowed relative excess from 1.5% to 2.5%, and supplies a qualitatively new second-moment criterion. Neither proves the unrestricted conjecture.

## 1. Exact finite-grid refinement

Use the notation of MinimalFacetOdds, with exterior weak order maps into \(\{0,1,\ldots,q\}\). For each exterior map let \(a,b\) be the smallest successor-coordinate caps for \(v,u\), respectively, using \(q\) when there is no successor. Write
\[
W(s,t)=\#\{a\ge s,b\ge t\},\quad H(s)=W(0,s),\quad J(s)=W(s,s),
\]
\[
R(s)=J(s)/H(s),\qquad m(s)=\frac{\sum_{t=s}^q H(t)}{H(s)},\qquad A_s=\sum_{t=s}^q W(s,t).
\]
Every \(H(s)>0\) for \(0\le s\le q\) (the all-\(q\) exterior map is feasible). Condition on \(b\ge s\), a coordinatewise lower box bound. For \(t\ge s\), the events \(a\ge s\) and \(b\ge t\) are increasing principal lower boxes. The finite-box correlation injection of MinimalFacetOdds gives
\[
H(s)W(s,t)\ge J(s)H(t).
\]
Consequently \(H(s)A_s\ge J(s)\sum_{t=s}^qH(t)\).

**Shifted conditional boxes.** Both \(R(s)\) and \(m(s)\) are nonincreasing in \(s\). To see this, translate every exterior coordinate by \(-s\) in the conditional box \(b\ge s\); the resulting box has interval \([-s,q-s]\) and the successors of \(u\) have lower bound 0. If \(s<r\), the two translated conditional boxes are restrictions of the common box \([-r,q-s]\) with the same successor lower bounds: the first imposes the increasing event that each coordinate is at least \(-s\); the second imposes the decreasing event that each coordinate is at most \(q-r\). Positive correlation of increasing principal lower bounds and negative correlation of lower with upper bounds (the same finite-box injections) order the probabilities of every principal lower event between the two conditional boxes. Apply this first to the event that all successors of \(v\) are nonnegative, proving monotonicity of \(R\). Apply it to the events that all successors of \(u\) are at least \(j\), and sum over integers \(j\ge0\), proving monotonicity of \(m\). In this sum restrict \(j\le q-s\) and \(j\le q-r\), respectively; the latter range is shorter. This also handles a missing successor set, for which the cap is the upper endpoint.

Weighted Chebyshev for two nonincreasing sequences and weights \(H(s)>0\) gives
\[
\left(\sum H\right)\left(\sum H R m\right)\ge
\left(\sum H R\right)\left(\sum H m\right).
\]
Indeed the difference is the sum over \(s<t\) of
\(H(s)H(t)(R(s)-R(t))(m(s)-m(t))\ge0\).
Since \(A_s\ge H(s)R(s)m(s)\), putting \(A_q=\sum A_s\), \(f_q=\sum H\), \(C_q=\sum J\), gives
\[
f_q A_q\ge C_q\sum_{t=0}^q(t+1)H(t).
\]
The number \(h_q\) of weak maps of the cloned poset is \(\sum_{z}(b(z)+1)^2\), with \(z\) ranging over exterior maps. Summing the last tail formula over \(z\) gives
\[
2\sum_{t=0}^q(t+1)H(t)=\sum_z (b(z)+1)(b(z)+2)=h_q+f_q.
\]
Thus for every finite grid there is the stronger exact inequality
\[
\boxed{2 f_q A_q\ge C_q(h_q+f_q).}
\]

For a finite \(k\)-element poset the weak-order-map count has leading term \(e(P)q^k/k!\): choose distinct labels in increasing order and a linear extension; ties have lower-degree count. Compare leading coefficients of degree \(2n-1\) on the two sides, with the \(C_q f_q\) term of lower degree. This gives \(2Af\ge Ch\) with identical factorial denominators. The prior upper bound \((n-1)DB\le ngC\) then implies the strict clone criterion.

## 2. Continuous second moment and a structural obstruction

Use uniform exterior order-polytope measure and caps \(a,b,c=\min(a,b)\), all scaled to \([0,1]\). Denote the expectations
\(F=\mathbb E b,G=\mathbb E a,M=\mathbb E c\), and write
\(\mathcal A=\mathbb E[bc-c^2/2]\), \(\mathcal B=\mathbb E[ac-c^2/2]\) for the two wedge volumes after dividing out exterior volume. The grid inequality, or the same weighted integral, gives
\[
2F\mathcal A\ge M\mathbb E b^2.
\]
The normalizations are \(F=f/((n-1)D)\), \(G=g/((n-1)D)\), \(M=C/((n-1)D)\), and \(\mathcal A=A/[n(n-1)D]\), \(\mathbb E b^2=h/[n(n-1)D]\).
In particular this refines \(2\mathcal A\ge FM\) by the factor \(1+\operatorname{Var}(b)/F^2\).
The prior upper wedge bound \(\mathcal B\le GM\) now forces the necessary condition
\[
\mathcal B\ge2\mathcal A\quad\Longrightarrow\quad
\operatorname{Var}(b)\le F(G-F).
\]
If the expected cap of \(u\) is \(F\), a hypothetical skew comparison thus constrains its coefficient of variation by the first-count ratio. A purely combinatorial lower bound on this variance follows by conditioning on the exterior linear extension: \(b\) is the \(R\)-th order statistic of \(n-2\) uniforms, where \(R\) is the rank of the first strict successor (take \(R=n-1\) for a missing successor). The law of total variance yields
\[
\operatorname{Var}(b)=\frac{F(1-F)}{n}
+\frac{\operatorname{Var}(R)}{(n-1)n}.
\]
This includes the constant cap case. Hence any \(\mathcal B\ge2\mathcal A\) requires \(G-F\ge(1-F)/n\), equivalently
\[
n(g-f)\ge(n-1)D-f.
\]
The more informative unrelaxed clone inequality uses the actual second moment. This is a necessary condition on any hypothetical no-balance poset, not a full contradiction.

## 3. Uniform near-tie improvement

Normalize all caps in mean units \(F=1\), let \(g_0=G/F\), \(z=M/F\), \(V=\operatorname{Var}(b)/F^2\), and use the same symbols for rescaled wedge volumes. Suppose \(g_0\le41/40\) and \(\mathcal B\ge2\mathcal A\). By the new estimate and the upper wedge,
\[
V\le g_0-1\le1/40.
\]
The earlier moment bound, reproduced from [NearTieMinima.md](NearTieMinima.md), is
\[
4\mathcal A\ge 2z+z(1-z)^2.
\]
For completeness: \(U=\mathbb E[c(b-c)]\); positive association gives \(\mathbb E[bc]\ge FM\) and \(\mathbb E[(b-c)1_{c\ge t}]\ge F H_c(t)-M\), where \(H_c\) is the log-concave cap survival. Log-concavity and \(H_c(0)=1\) imply \(H_c(x)\le H_c(t)^{x/t}\) for \(x\ge t>0\); integrating gives \(1-H_c(t)\le t/M\). Integration up to \(M(F-M)/F\) proves \(U\ge M(F-M)^2/(2F)\). Since \(2\mathcal A=\mathbb E[bc]+U\), the claimed bound follows. Log-concavity of the survival follows from convexity of the order polytope with a cap lower bound, using Brunn–Minkowski (or Prékopa).

Combining \(2\mathcal A\le\mathcal B\le g_0 z\) with the moment bound forces \((1-z)^2\le2(g_0-1)\le1/20\), hence \(z\ge31/40\), since \((9/40)^2>1/20\). The function \(p(z)=z(2+(1-z)^2)/4\) is increasing on \([0,1]\) and
\[
\mathcal A+\mathcal B\ge3\mathcal A\ge3p(31/40)=305133/256000.
\]
On the other hand the cap \(a\) has log-concave survival with \(H_a(s+t)\le H_a(s)H_a(t)\); integration gives \(\mathbb E a^2\le2G^2\), hence \(\operatorname{Var}(a)\le G^2\). Cauchy–Schwarz and \(\mathcal A+\mathcal B=\mathbb E ab\) imply
\[
\mathcal A+\mathcal B\le g_0(1+\sqrt V)\le(41/40)(1+4/25)=1189/1000,
\]
using \((4/25)^2>1/40\). This contradicts \(305133/256000>1189/1000\). Thus the one-sided strict near-tie claim follows. Exchange minima for the other half. Every hypothetical counterexample with \(m\) minima and \(n\) vertices consequently requires the strictly spaced first-count probabilities satisfying \(\sum_{j=0}^{m-1}(41/40)^j<n\).

## Verification and literature

* [VarianceFacetOdds.lean](VarianceFacetOdds.lean) kernel-checks the weighted Chebyshev summation directly in natural-number cross products, the exact clone criterion arithmetic, monotonicity, and homogeneous rational arithmetic of the 41/40 bound (rescale first moments by a common integer, second moments by its square and extend by continuity). The only axioms printed are propext, Classical.choice, Quot.sound; no sorry or native_decide. The underlying order-polytope and shifted-box identification remain written mathematics, not an end-to-end Lean proof.
* [variance-facet-replay.cjs](variance-facet-replay.cjs) independently tests 10,844 ordered minimum pairs by exact subset DP (4,514 strict clone certificates, 387 despite \(g>f\); 7,447 one-sided 41/40 qualifications, 13 beyond the previous 203/200 threshold). It also enumerates 320,975 literal exterior maps over 404 grid instances, checking 8,645 monotonicity and conditional inequalities, and the exact finite-grid bound. No failures.
* This builds on the Stanley order polytope, standard FKG/four-functions box inequalities, and Chan–Pak's [correlation survey](https://www.math.ucla.edu/~pak/papers/Correlation17.pdf). The [Aires–Kahn large-width paper](https://arxiv.org/abs/2509.11549) and [Aires–Chan–Pak–Panova](https://arxiv.org/abs/2609.30888) are related foundational work. Hosted search of these and relevant terms on December 6, 2026, did not identify this exact clone bound. Actual Google browser surface was unavailable on Bakkie; no priority claim or claim of a solved conjecture.
