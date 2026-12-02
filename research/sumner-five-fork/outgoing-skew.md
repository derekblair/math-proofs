# Optional outgoing subdivision/center bundle: skewed source magnitudes

This is an auxiliary partial lemma used in the complete proof. The still-open optional outgoing signatures have the core either b,d→c→w→a with r>0 outgoing leaves at c or b→w→c→a,d→c with r>0 outgoing leaves at w. In either case a has x≥2 incoming leaves; b,d have y,z>0 outgoing leaves, with no other leaves. This argument closes every such tree where max(y,z)−min(y,z)≥r, without tying the larger bundle to the long or short arm.

For arithmetic write y≥z, T=y+z+r, n=x+T+5. A vertex of outdegree at least max(2(n−y−1)−2,n−1) supports the larger source by placing the proper remainder in its out-neighborhood; that remainder has at most four internal vertices. If this fails, the maximum outdegree is at most 2x+2z+2r+5. Thus the set H of vertices of outdegree≥T+3 obeys

    |H| ≥ (2n−2)(x+3/2)/(2x+z+r−y+3) ≥ n−1.

The denominator is positive in any avoiding host, and y≥z+r by hypothesis. Choose a of minimum outdegree (thus indegree≥n−1), and let S=N⁻(a).

In the sink-side subdivision case, suppose S\H is nonempty. Then a is outside H as well. In the tournament induced on H at most three vertices have indegree≤1; let G be the others. If no c∈G sends an arc into S, a vertex in S\H dominates all G, so has outdegree at least |H|−3≥x+T+1≥T+3, contradiction. Choose such c and some successor w∈S; its two H predecessors furnish b,d, distinct from a and w. If S⊆H, choose c with at least two predecessors and one successor in the induced S (at most three vertices fail the first condition and one fails the second). The same roles then work entirely inside S.

In the source-side subdivision case, pick c∈S with three H predecessors: within H at most five candidates fail by averaging, and outside H at most two induced H predecessors would imply outdegree≥|H|−2≥T+3. Among three choose an edge b→w and use the third for d. This meets the core constraint and all of b,d,w belong to H.

For the two source bundles, each parent has at least T−1 exterior successors and one has at least T, because their mutual arc cannot be counted outward at both. The extra-bundle parent has at least T exterior successors: it belongs to H and has a specified predecessor inside the core, so at most three of its outgoing neighbors lie there. Therefore Hall supplies all T outgoing leaves (any subset involving the extra parent has union at least T). The sink a has x+T exterior predecessors and hence can finish its x incoming leaves after these uses.

The balanced case max(y,z)−min(y,z)<r remains open for this argument. This strongly skewed numerical criterion does not close whole capped signatures, so the explicit 48-code residual count from the preceding packet is unchanged.
