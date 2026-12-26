# Explicit fixed-tail bound with a dependent and independent failure split

This supplements the high-polar run theorem for a finite 2-group Q=E×B, with E elementary of rank f and with an odd-order action σ fixing E pointwise and preserving B. It is intended for tails with no remaining moving step, in particular after the only moving step in t=y=1. It bounds that subproblem uniformly for all group orders and does not close a whole new order comparison.

Let m=dim H²(Q,F₂)^σ, s=dim H¹(Q,F₂)^σ, P=f(f+1)/2, A=f(f−1)/2, and h=s−f. Let n be the number of remaining single fixed central Frattini steps. Pick 1≤J≤n with 2J<f. Put R(l,u)=2^[l u+s·binomial(l,2)], the usual raw suffix cap since each fixed step gains at most s in H². Let Alt(f,J) count binary alternating forms of rank at most 2J. A uniform upper bound on the number of resulting top-group-and-action isotypes admitting such a tail over fixed marked Q (not the number of flags, intermediate identifications, or kernel bases) is

  Gaussian(m,J)·R(n−J,m−J)
  + Σ_{j=1}^J Gaussian(m,j−1)·[
       2^(m−A)·Alt(f,J)·R(n−j,m−j+1)
       + 2^(m−P)·R(n−j,m−j+1+h)
    ].

Ignore any impossible prefix dimension (term zero). All summands intentionally overcount. If only an upper bound on m is available, every real nonempty term is still bounded by the displayed monotone formula at that larger m (it may make impossible cases nonzero).

## Prefix and choice counts

Use uniform good condition that every nonzero pure polar combination on E has rank>2J. Up to the first failure all steps inflate from Q, the prefix is a single elementary fixed extension, and its class space U is accounted for by its dimension and a subspace of H²(Q)^σ. Uniform goodness guarantees an exact inflated quotient for every prefix of size≤J by the high-polar lemma; no order or kernel basis has to be kept, because future extensions are counted over the group and action produced by the prefix. Thus the good term uses Gaussian(m,J), and a first failure at j is charged over ≤Gaussian(m,j−1) preceding group-and-action isotypes, taking one representative per base extension class. The odd-order lift of σ for a fixed equivariant central extension is unique up to the usual coprime conjugacy in its 2-group of relative lifts, as in the earlier towers.

At failure the new class still inflates from Q. If its pure E restriction is independent of the prior pure restrictions, a failure means some representative modulo U has polar rank≤2J on E, and at most 2^(m−A)·Alt(f,J) such representatives exist (projection of invariant H² onto alternating forms on E is onto). If it is dependent, choose the representative with zero pure restriction; it is unique modulo U since the old pure restrictions are independent. Its count is at most 2^(m−P), as pure restriction is onto and the pure kernel has that size. The actual relative Frattini class is nonzero, so this representative is nonzero on Q. The new group is still a combined elementary layer over Q at this exact step; the suffix afterwards need not be.

## Independent failure retains all old square losses

Suppose q₁,…,q_{j−1} is the old pure high-polar family and q_j has independent pure restriction. In any squarefree relation Σ l_i∧b(q_i|E)=0, row-reducing the coefficient linears gives a subspace of dimension r=rank{l_i}, every one of whose polars has rank≤2r≤2J, as in the high-polar lemma. If r≥2 the subspace intersects the previous hyperplane in a nonzero form, contradiction. A genuine linear multiplication relation of rank r=1 in the pure polynomial domain would be the product of a linear form and a nonzero combination of independent pure quadratics, so is impossible. Hence no linear syzygy appears on E; the E-degree-two and B-degree-one component likewise kills the remaining B-linear coefficients by pure independence.

For any nonzero old combination u, Sq¹(u|E) is not divisible by a linear form: restriction to its hyperplane would give zero Sq¹ and therefore zero polar on the hyperplane, forcing ambient polar rank at most two. If Sq¹(u|E) were in the new transgression ideal in degree three, the defining linear relation would satisfy the same squarefree test and have coefficient rank at most one. Its right side would be divisible by a linear form (or zero), contradiction. Thus the old j−1 square transgressions are independent modulo all new ideal generators, by applying the argument to every nonzero combination. There is at most one additional surviving square and no linear syzygy. Subtract j inflation dimensions, add at most one square, and obtain dimension≤m−j+1.

## Dependent failure has growth controlled by the complement

Choose q_j|E=0 as above. Any fixed linear syzygy Σ l_i q_i restricts on E to the old equations, so the old E coefficients vanish. In E-degree two and B-degree one it has
  Σ_{i<j} (l_i)_B (q_i)_E + (l_j)_E (q_j)_cross = 0.
If the cross is nonzero, choose a nonzero B-covector component of it. A nonzero (l_j)_E would make the corresponding pure combination equal a nonzero product of two linears, polar rank≤2, contrary to old goodness. Thus (l_j)_E=0 and all old (l_i)_B=0. If cross is zero, the same degree gives old (l_i)_B=0 immediately. Since q_j is then nonzero pure B, E-degree one and B-degree two forces (l_j)_E=0. The only remaining coefficient is (l_j)_B∈H¹(B)^σ of dimension h. All old square obstructions remain independent after restriction to E, where the new generator q_j is zero. Thus the new invariant H² dimension is at most m−j+1+h. These bounds justify the two raw suffix terms shown above.

This removes an artificial full-rank growth charge at the earliest bad coefficient. The small bounded census is not part of this proof. In particular if almost all normalized first classes lie in low rank, or if moving steps still remain, this formula alone does not pay for their counts. No novel-priority or Lean claim is made.
