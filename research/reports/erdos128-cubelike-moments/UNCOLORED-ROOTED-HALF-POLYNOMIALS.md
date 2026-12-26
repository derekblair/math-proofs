# Uncolored rooted inequalities for sparse halves

**Status:** written identities and exact rational replay. No new universal constant, Lean verification, or priority claim.

The [four-root Clebsch half](CLEBSCH-ROOT-DEPTH.md) is a useful first test of a candidate family for Erdős #128. One can feed this and other root-selected sets into a level-eight certificate without assigning each root tuple to a large-mass versus small-mass color. The construction below uses only fully specified rooted graph flags. It complements, rather than verifies or replaces, the [recent unrefereed 0.0253 bound](https://gocheckyourself.org/reports/gcy-erdos128-0253-v1/), whose nonadjacent-pair construction does use a two-regime classification.

## A necessary polynomial on every root tuple

Let the vertex masses sum to one. Write e for the unordered weighted edge count, so e is normalized by n² at uniform mass. Fix a selector a_v in [0,1], for example the indicator of a subset A determined by a rooted adjacency profile. Set
`
s = sum_v w_v a_v,
m = max(s, 1-s),
Q = sum_{uv in E} w_u w_v (a_u-s)(a_v-s),
D = sum_{uv in E} w_u w_v (a_u+a_v-2s).
`
For any r in [0,1] define two fractional halves by taking fractions
`f_±(v)=1/2 ± r(a_v-s)/(2m)` at each vertex. They are legitimate because the centered selector has mean zero and absolute value at most m. Direct expansion gives
`
4m² (edge_cost(f_±)-e/4) = r² Q ± r m D.
`

If there is no fractional half of cost at most c, uniform weights already imply e>4c. Both signs above then give
`r² Q+(e-4c)m² > r m |D|`.
For rational t>0 let
`H_t(s)=(1+1/(2t))(s-1/2)²+1/4+t/2`.
The elementary square `(|s-1/2|-t)²≥0` gives H_t(s)≥m², and m≥s,1-s. Thus, all four of the following uncolored polynomial inequalities are necessary:
`
r² Q + (e-4c) H_t(s) + r b D > 0
for every b in {s,-s,1-s,s-1}.
`
Their average includes the symmetric constraint. Conversely any nonpositive one with e≥4c certifies that at least one of the two explicitly given fractional halves has cost at most c. When e<4c the uniform half works. No choice of t or r is contingent on the root tuple, and the inequalities are all available together. Taking all t>0 and both signs recovers the exact closed two-piece threshold by infimum over t; this does not say that any finite palette suffices.

For an unweighted graph, if its order is odd first scale the fractional selection down from mass n/2 to floor(n/2), which cannot increase the cost. At integral target mass, if two vertex fractions are nonintegral, trade mass between them at fixed sum. The objective is concave along that trade (no loops, and the one shared edge gives a nonpositive quadratic term), so go to an endpoint without increasing cost. Repeating leaves an integral selection. This is the usual rounding step, not a new rounding theorem.

## Exact four-extension formula

On independently sampled extension slots 1,2,3,4, let a_i be the selected vertex's indicator (or fixed profile weight), and let E12 be its edge indicator. In expectation,
`
Q     = E[E12 (a1-a3)(a2-a4)]/2,
s D   = E[E12 (a1+a2-2a4) a3]/2,
(1-s)D= E[E12 (a1+a2-2a4) (1-a3)]/2.
`
Represent H_t(s) on slots 3 and 4 by substituting `a3*a4` for s² and `(a3+a4)/2` for s. Then the product e H_t(s) uses E12/2 on the first two slots, and all terms use at most four extra vertices. Thus the four-root induced-matching intersection enters the level-eight uncolored flag cone. One- and two-root variants can also be multiplied by nonnegative mass terms such as s² or s(1-s) at this same level. This is an identity for sampling with replacement. If a strictly separating coefficient certificate is later found for injective order-eight sampling, apply it to arbitrarily large balanced blowups: the probability of a collision among eight independently sampled vertices is at most 28/n, and merging clone weights back onto the base preserves mass and objective. No certificate is supplied here.

## Replay and boundary

[Exact replay](check-colorless-root-halves.py) checks 4,546 rational weighted cases, including the four-extension product-sampling identity, and the Clebsch witness. For A the intersection of the two root-edge neighborhood unions on Clebsch, e=5/32, s=1/2, D=0 and Q=-3/128. At c=1/50, r=1, t=1/20, the test coefficient is exactly -79/32000. This excludes Clebsch in the uncolored cone without claiming that the same rooted test beats the threshold on every graph.

I enumerated the 410 triangle-free order-eight host types and built 48 uncolored Gram families from four root sizes. A floating-point eigenvector-cut search on ten selectors did not produce a separating certificate at targets 0.0253, 0.0250, or 0.0245. This is not an infeasibility proof for the full SDP, nor a check of the other report's certificate. A next attempt can add localizing multipliers to the smaller root sizes and more root-profile selectors before trying larger census orders. The proven result here is the branch-free constraint and its exact replay, not an improvement to the global bound.
