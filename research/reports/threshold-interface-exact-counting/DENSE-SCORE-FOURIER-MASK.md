# Dense threshold circuits whose aggregate score hides from low Fourier degrees

2026-12-03. This is an explicit barrier for analysis that retains only the low-degree Fourier projection of the *real aggregate score*, even allowing exact values and shallow restrictions. It is not a barrier for algorithms inspecting the actual circuit, nonlinear score statistics, or the coefficient at degree zero of the final Boolean output.

For infinitely many n there are two exact depth-two threshold instances, with a positive common cutoff, whose scores agree in every Fourier coefficient of degree below d=Θ(log n). One rejects all inputs, while the other accepts a fraction 1−O(1/log n), and every input variable is essential for the latter Boolean output. All its bottom gates have weights ±1 on **every** input variable and thresholds in [−n,n]; there are polynomially many such gates and polynomial-bit integer top weights. The all-zero baseline can be represented by canceling dense gates.

## A finite-difference compiler for a Walsh level

Fix a group D of h designated control coordinates. Use sign variables x and let y be the other variables. For every sign word z on D form the dense linear score

    L_z(x,y)=Σ_(i∈D) z_i x_i + Σ_(i∉D) y_i.

For any S⊆D of size d≥1, expand the degree-d power:

    Σ_z χ_S(z) (L_z(x,y))^d = 2^h d! χ_S(x).

Indeed summation against χ_S(z) kills every monomial whose z exponent parity differs from S. A surviving monomial must contain at least one copy of every z_i in S. Degree d forces exactly one each, no others, and no y factor. The multinomial coefficient is d!.

For integer v in [−n,n], telescope

    v^d = (−n)^d + Σ_(j=1−n)^n [j^d−(j−1)^d] · [v≥j].

The constant cancels in any nonzero Walsh level. Thus for every p(x)=Σ_(|S|=d) c_S χ_S(x) on group D, the scaled integer score 2^h d! p is a linear combination of the 2n·2^h dense gates [L_z≥j]; the coefficient at (z,j) is (Σ c_S χ_S(z))(j^d−(j−1)^d). Sharing all the gates across the Walsh terms is important. If desired, a negative coefficient can be converted into a positive weight on the complementary dense threshold plus an explicit constant offset.

## A high acceptance gap with no irrelevant input variables

Choose k≥1, q=2^k, h=q−1 and d=q/2. Index the coordinates in each group by the nonzero elements v of F₂^k. Define the syndrome L=Σ_v z_v v where x_v=(−1)^{z_v}. The score

    F(x)=−Σ_(a≠0) χ_{ {v : a·v=1} }(x) = 1 − q·[L=0]

has Walsh support exclusively at degree d: every nonzero a selects q/2 coordinates. The equality follows by character orthogonality. The syndrome is uniform because its indexed columns include the standard basis. The one-group Boolean function at positive threshold 1 therefore accepts exactly 1−1/q.

For n=gh with g≥2, apply this compiler separately to each group using the other inputs as its dense padding, and write F_i for the resulting unscaled group score. All scores share the scale 2^h d!. Let W=qg+g+1 and use

    S = W F_1 + Σ_(i=2)^g F_i,     cutoff τ = W+(g−1)−q(g−2)>0.

If the first syndrome is zero, even the maximum possible remaining score fails. Otherwise it passes precisely when at least one other syndrome is nonzero. The acceptance fraction is (1−1/q)(1−q^{−(g−1)}). Each coordinate in the first group is pivotal when another group succeeds and its own syndrome toggles between zero and its label. Each coordinate in any other group is pivotal when the first succeeds and all remaining groups fail. Thus there is no padding of irrelevant input variables in the final Boolean function. The raw score remains supported exactly at degree d. Choose h=Θ(log n) along the family (e.g. g=2^h), giving O(ng2^h) gates with coefficient bit length O(d log n+log(qg)). Using scale 2^h d! on the threshold makes the comparison integral.

Fixing any r<d input coordinates can lower each Walsh degree by at most r. Hence after any such restriction, the scores still agree in every Fourier coefficient below d−r. This includes a constant projection after r≤d−1 fixes, even if the restriction choice depends on previously returned projection data. The score is not the final indicator: its low-degree projection and the low-degree projection of the thresholded output are different interfaces.

## Scope and replay

The construction differs from a failure of gatewise deduplication: it is the **one exact weighted sum** which deliberately cancels all low-degree modes while retaining large Boolean bias. Threshold algorithms using explicit gates, distributional information, higher moments, nonlinear preprocessing or full exact count are not excluded. In particular it does not contradict [Chen–Tal–Wang's CAPP algorithm](https://eccc.weizmann.ac.il/report/2026/039/) or establish a complexity separation. [Walsh background](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf).

Run node check-dense-score-fourier-mask.js. Exact checks cover 689,300 dense score evaluations, 3,812 direct threshold telescopes, 5,530 Walsh coordinates, 77 restricted low-degree checks, 20,560 multi-group assignments and 36 essential-variable witnesses. The general argument is written, not end-to-end Lean checked. No priority claim.
