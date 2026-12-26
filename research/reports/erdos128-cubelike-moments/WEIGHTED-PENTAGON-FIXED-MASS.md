# Exact fixed-mass profile of weighted pentagons

This is a written lemma used for the search on Erdős #128. It is not the general Erdős–Faudree–Rousseau–Schelp conjecture or a Lean-verified result.

For $\alpha\in[1/2,1]$, the worst possible minimum edge cost of a mass-$\alpha$ selector on a complete weighted pentagon whose five class masses sum to one is
$$
\max\left\{\frac{5\alpha-2}{25},\frac{2\alpha-1}{4}\right\}.
$$
Zero class masses are allowed. Costs count unordered edges. The following uses the independent-set lemma in [Balogh–Clemen–Lidický, Lemma 4.1](https://lidicky.name/pub/10problems.pdf), attributed there to [Erdős–Faudree–Rousseau–Schelp](https://doi.org/10.1016/0012-365X(92)00474-6).

**Upper bound.** Let the class masses be $x_0,\ldots,x_4$ in cyclic order, and call each pair of nonconsecutive classes an independent pair. If some independent pair has mass at least $1-\alpha$, the cited lemma gives cost at most $(2\alpha-1)/4$. The weighted version follows by rational blow-ups and limits. At equality, first take a slightly larger target mass if necessary, then shrink and tend back to $\alpha$; the endpoint $\alpha=1$ follows by Mantel's theorem.

Otherwise every independent pair has mass below $1-\alpha\le\alpha$. Fill any independent pair, say $i,i+2$, and then fill to mass $\alpha$ from exactly one of $i+3$ or $i+4$. Both choices are feasible: the complement of each proposed triple is itself an independent pair of mass less than $1-\alpha$. The two possible costs are $x_{i+2}(\alpha-x_i-x_{i+2})$ and $x_i(\alpha-x_i-x_{i+2})$. Their average over the five pairs and both choices equals
$$
\frac{\alpha}{5}-\frac15\left(\sum_i x_i^2+\sum_i x_i x_{i+2}\right)
\le \frac{\alpha}{5}-\frac{2}{25},
$$
because the bracket is $\tfrac12\sum_i(x_i+x_{i+2})^2\ge 2/5$. One of the ten selectors therefore meets the claimed bound.

**Attainment.** The two terms cross at $\alpha=17/30$. For $1/2\le\alpha\le17/30$, use equal class weights. A minimum is attained with at most one partial class: moving mass between two partial coordinates preserves the total and makes the objective a concave function of the transfer, so one may move to a box boundary without increasing cost. There are two full classes and one partial class. Full adjacent classes already cost $1/25$, more than the claimed minimum over this interval. Full nonconsecutive classes force at least one edge to the partial class; the cost is exactly $(5\alpha-2)/25$ when that class meets only one full class. For $17/30\le\alpha\le1$, take two adjacent classes of weight $1/2$ each. The objective is the product of the two selected masses, minimized by taking one class entirely. This gives $(2\alpha-1)/4$.

**Consequence for an induced pentagon in a putative counterexample.** Let $g$ be the total mass of vertices adjacent to two of its roots, partitioned into the five good classes as in [the structural note](PENTAGON-ROOTED-EXCLUSIONS.md). Only consecutive good classes can have edges between them. If $g\ge9/10$, restrict to good classes and set $\alpha=1/(2g)$. Then $\alpha\le5/9<17/30$, and the complete weighted pentagon gives a mass-$1/2$ selector in the full graphon with cost at most
$$
\frac g{10}-\frac{2g^2}{25}\le\frac{63}{2500}<\frac{253}{10000}.
$$
Thus $9-10g>0$ at every feasible rooted pentagon of a counterexample to the $253/10000$ threshold. This is only a **six-vertex** linear constraint, with two extra sampled flags still available at order eight. It is substantially stronger near the balanced-pentagon obstruction than the earlier Lipschitz bound. On two saved numerical distributions from relaxed searches, the corresponding normalized row values were about $-0.03737$ and $-0.03322$. Neither was an actual graph or feasible for every constraint.

Exact finite grid control evaluated the inequality via all box vertices for 74,096 canonicalized integer cap profiles totaling 60, at each of 19 target masses from 30 to 48 inclusive: 1,407,824 checks. This is a regression test for the stated formula, not a substitute for the weighted proof. No general bound or priority claim.
