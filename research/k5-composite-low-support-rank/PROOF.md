# Triangle-exponent composite rank with low-rank column support

This is a sufficient condition for the same tagged exact signed K5 problem. Choose disjoint edge roles AB and CD. Let H have one row per nonzero AB edge and one column per nonzero CD edge, as in the [composite rank proof](../k5-composite-implicit-rank/PROOF.md), and let D(c,d) be the Boolean matrix indicating nonzero CD weight. If both H and D have polylogarithmic rank, the checker and exact count use O(n+m^(18/13+ε)) ordered-field operations with the same square-multiplication assumption as the [two-wedge theorem](../k5-implicit-wedge-rank/PROOF.md). No decomposition is supplied. The analogous Q bit bound has the same small common-denominator or integer input assumptions. This is an additional sufficient condition, not a claim about unrestricted K5 or identification of a new universal fast class. When D has high rank, the earlier composite method still applies at its K4 exponent if H qualifies.

## Support rank and the edgewise triangle primitive

Apply exact skeleton search directly to the sparse D matrix. For an arbitrary label rectangle, the residual squared norm is a support size minus the dot product of the sparse entries with the factors (times two), plus a product of the two restricted Gram matrices. Both support terms scan only the actual input CD edges, evaluating an r-term sum where needed. This costs O(m polylog(m)) under the chosen cap, including factor recognition and the O(log m) row and column bisections per pivot. It returns a support factorization
[
D(c,d)=sum_j X_j(c)Y_j(d),
]
which need not be a disjoint Boolean rectangle partition. D is an indicator, not the weighted CD factor; the CD weights are used in the final contraction.

We also need a vector of weighted triangle counts indexed by the *actual AB edges*. Use the same low-degree removal order as for ordinary signed triangle counts. Each found triangle updates its AB coordinate, at constant additional cost, regardless of which role vertex was removed. In the dense remainder compute AC×CB and read only the supported AB coordinates; put the desired A, B and C unary factors in this product or apply them after it. This retains the same exponent as scalar triangle counting.

## Composite norms factor through edgewise triangles

For a trial row subset S of supported AB and a trial Cartesian column restriction C'×D', use H restricted to actual CD edges in that rectangle. Write F_C(g,c),F_D(g,d) for its two wedge terms. For each support factor j compute two edgewise triangle count vectors, with entries
[
A_j(g)=sum_{cin C'}X_j(c)F_C(g,c)^2,qquad
B_j(g)=sum_{din D'}Y_j(d)F_D(g,d)^2.
]
Their product, summed over j and g∈S, gives the exact sum of H(g,(c,d))² over the restricted supported entries. Squaring the two weights in each triangle's C or D factors realizes the indicated square.

Maintain the skeleton H=UV+R with raw pivot rows in V, as in the composite rank proof. For an index i with pivot row g_i, the cross term with U[:,i] is computed by the same two edgewise triangle queries per j, now replacing F_C(g,c)^2 with F_C(g,c)F_C(g_i,c), and F_D(g,d)^2 with F_D(g,d)F_D(g_i,d). The extra factor at g_i is a C or D unary, so no nonseparable replacement is needed. Multiply the resulting per-g product by U[g,i] before summing. Compute ||UV||² over the restricted supported columns using restricted Grams and a scan of the O(m) actual CD edges. This yields the exact squared norm, with signed cancellation allowed and no materialized H.

The column restriction really must be Cartesian. After discovering a row by bisection over the actual AB edge list, split C labels with all D labels retained, choose a half with positive norm, and repeat. Then split D with the C label fixed. Nonzero norm certifies a nonzero supported pivot in the final singleton pair. Every norm query preserves the support factors, merely restricting their C or D lists. Bisection on an arbitrary ordered list of CD edges would not have this property. The positivity argument is over ordered fields, not finite fields.

If H and D ranks are r and s, each norm uses O(s(r+1)) pairs of edgewise triangle calls, with an additional O(r²m) Gram term. At polylog ranks this gives the advertised exponent. On cap failure, the low-cost probes can precede the previously available fallback. The final contraction is unchanged from the composite K4 approach: per rank index use one ABE and one CDE triangle. Common denominator clearing uses the two independently bounded pivot determinants (one from D, one from H) so no unbounded list of per-entry rational denominators has been hidden.

## Constraints on possible strict separation

If all cross-factor entries are nonzero on the active labels, low support rank s and low composite rank r already imply low individual wedge ranks. Choose s independent columns of D. Every supported C row is adjacent to one selected column; partition the rows by one such partner d. For that group, the H columns at fixed d are an invertibly row-scaled copy of the corresponding F_C columns, so that group has rank ≤r. Sum over at most s groups. The symmetric argument for D gives the same sr bound for F_D. Thus a genuine strict separation from the two-wedge promise needs some zero pattern (or unused labels/rows), not just cancellation of everywhere-nonzero entries. For rank-one nonzero Boolean support, after deleting unsupported labels and composite-inactive rows, H rows are nonzero outer products; a linear functional nonzero on the finite set of raw factors contracts each tensor row to a nonzero multiple of its other factor. Both individual ranks are then at most rank H.

The included exact Python replay checks the norm arithmetic, Cartesian pivot procedure, and final signed small K5 count against literal tests. It is not an arithmetic speed benchmark or Lean result.

An explicit strictly separating family is in [SEPARATION.md](SEPARATION.md): its CD support has rank two, composite rank four, and no edge role has two individually low-rank wedges. All supported edges belong to a K5. [The two-wedge](../k5-implicit-wedge-rank/PROOF.md), [general composite](../k5-composite-implicit-rank/PROOF.md), and this support-factored algorithms may be tried in order and used when their own checked promise applies.
