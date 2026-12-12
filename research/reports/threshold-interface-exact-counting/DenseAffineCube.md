# Dense real affine cube sections have a small exact counting core

December 7, 2026. A structural and deterministic exact-counting theorem for real affine sections of a Boolean cube, applicable to the cumulative flat queries in FeasibleAffineFlats.md. This is not an unrestricted threshold-circuit counting speedup.

## Theorem

Let a rational affine subspace V of R^n have dimension d, and put C=|V∩{0,1}^n|. Set δ=C/2^d. If δ>0, there is a polynomial-time identifiable set H of at most (9/2)δ^(−2) coordinates of a coordinate-based free-variable parameterization of V such that, after fixing H, all other coordinate Boolean constraints become unary or constant. In particular the intersection is a disjoint union of at most 2^|H| subcubes in the free-coordinate projection. Each subcube can be lifted affinely to V, with dependent coordinates constants, free bits or their complements on that subcube.

Consequently exact C can be computed in poly(input bit complexity) times 2^min(d, |H|) time, with |H| chosen deterministically without knowing δ or C. For any fixed δ lower bound this gives polynomial-time exact counting; for δ≥n^(−1/2+ε) with fixed ε>0 the exponential part is 2^O(n^(1−2ε)). One can always choose the better of this and previously established generic cumulative-count methods. This bound is for promised relative density measured against V's dimension, not against the entire ambient cube.

## 1. Free-coordinate projection and local bound

Rational Gaussian elimination gives d actual Boolean input coordinates x for which V is the graph of a rational affine map, with every other coordinate an output form f_j(x). Each Boolean point of V corresponds bijectively to an x∈{0,1}^d for which every f_j(x) is 0 or 1. (Inconsistent systems are handled first.) Clear denominators separately in each row.

Given a form depending nontrivially on r≥2 unfixed independent Boolean bits, no shift of its constant can make it Boolean on all four combinations of any two such bits. Indeed three or four distinct values occur among c,c+a,c+b,c+a+b for nonzero a,b. So its probability of being 0 or 1 is at most 3/4, uniformly even after conditioning every other bit. This local statement is kernel checked below.

A second uniform estimate uses Sperner's antichain bound: complement the variables with negative coefficients, making every nonzero coefficient positive. The subsets attaining either fixed target value form an antichain; any such family has at most binom(r,floor(r/2)) members. Thus the probability of the two target values together is at most 2 binom(r,floor(r/2))/2^r ≤ 2/sqrt(r+1). For completeness the central-binomial estimate follows by induction from c_(2j) = [(2j−1)/(2j)] c_(2j−2), and ((2j−1)/(2j))²≤(2j−1)/(2j+1); for odd r=2j+1 use c_(2j+1)=(2j+1)/(2j+2)c_(2j). The bound is valid for arbitrary signed rational rows and arbitrary constants. Define q(r)=min{3/4,2/sqrt(r+1)}.

## 2. Greedy fresh-support chain

Start with H=empty. While some row has at least two nonzero coefficients at coordinates outside H, choose any such row, put its entire support in H, and repeat. If the chosen rows have r_1,…,r_t fresh coordinates (each ≥2), then |H|=sum r_i. At step i the values of every earlier chosen row depend only on the previously exposed coordinates, so conditional on all those bits the new r_i independent bits remain uniform. The local estimate bounds the probability that row i is Boolean by q(r_i) for every possible earlier assignment. Inducting on i, the probability all chosen rows are Boolean is at most prod_i q(r_i). Therefore

    δ <= prod_i q(r_i).

(The complete system can only reduce that probability.) As q(r_i)≤2/sqrt(r_i+1), we have r_i≤4/q(r_i)^2. If t≥1,

    sum_i q(r_i)^(-2)
      = (prod_j q(r_j)^(-2)) * sum_i prod_(j≠i) q(r_j)^2
      <= δ^(-2) * t (9/16)^(t−1)
      <= (9/8) δ^(-2).

Indeed t(9/16)^(t−1) has its maximum at t=2: the consecutive ratio is ((t+1)/t)(9/16)<1 for t≥2. This gives |H|≤(9/2)δ^(−2). If no row is selected H is empty and the assertion is immediate. No repeated disjoint-packing or logarithmic loss is needed.

When the procedure stops each remaining row has at most one unfixed variable. The core is a vertex cover of the graph joining any pair of variables co-occurring in a row (not necessarily minimum); the argument proves this graph always has a greedily constructible small vertex cover at positive relative density.

## 3. Exact counting and sharpness of the structural exponent

For each assignment on H, compute each row's residual constant and any single surviving coefficient. A constant either rejects the branch or imposes nothing. Every unary row specifies an allowed subset of {0,1} for its own variable; intersect all these allowed subsets for each variable. The branch is a Cartesian product and its cardinality is the product of the allowed-set sizes, zero if any empty. Summing over H gives the exact C, with no rounding, no positivity testing oracle, and only polynomial-size integers and rational coefficients. The projection subcubes are disjoint because their H-assignments differ. On a valid branch, each dependent output having both unary bit values allowed is necessarily x_i or 1−x_i, or a constant; when the bit is fixed it is constant. This also proves the structural lift description.

Since the algorithm actually computes H before any enumeration, it can choose the minimum of 2^|H|, meet-in-middle in the original variables, and pivot enumeration; it does not require a density promise as input for correctness. High relative density guarantees the small core, but low density or even empty intersection may also have a small core. A large H is a certified contrapositive upper bound δ≤sqrt((9/2)/|H|).

The dependence Θ(δ^(−2)) for this kind of coordinate-fixing certificate is asymptotically necessary. Consider just the output form f=sum_(i=1)^r x_i−floor(r/2). Its two central binomial levels have relative density Θ(r^(−1/2)) by Stirling's formula. Its support graph is a clique on r vertices, so any coordinate set making every residual form unary has size at least r−1=Θ(δ^(−2)). This is a tightness statement about the structural certificate, not an algorithmic time lower bound: this example has a direct binomial count.

## 4. Consequence for affine flat queries and limits

For any generated affine-equality flat W of augmented rank r (and no inconsistent final-coordinate pivot), the free-coordinate dimension is d=n−r. Its cumulative count C(W) from FeasibleAffineFlats.md can now be computed using this additional dense-core method, choosing the cheapest available deterministic option per flat. In particular a rank-r flat with many solutions relative to 2^(n−r) has cheap exact counting even if its rank or ambient dimension is large. The method handles arbitrary integer weights, rank degeneracy, constants and arbitrary rational pivots.

This does not bound the number of feasible flats, their relative densities, or the cost of infeasible candidate queries in arbitrary THR∘THR. It does not prove an unrestricted circuit lower bound or SAT improvement. Related primary literature is Melo–Winter, https://arxiv.org/abs/1712.01763 (affine cube intersection sizes and extremal gap), and Groenland–Johnston, https://arxiv.org/html/1810.02729 (large-size classification, especially support shape Lemma 10 for density >1/2). This theorem is a general-density backdoor and algorithm rather than a new classification of possible intersection sizes. No novelty/priority claim.

## 5. Verification

DenseAffineCube.lean kernel checks the four-point anti-concentration fact for arbitrary integers after clearing denominators and the unary count bound. Lean 4.36.0 axiom reports use only standard propext, Quot.sound and Classical.choice (unary lemma); no sorry or native_decide. The greedy probability argument and asymptotic bound are written proofs, not end-to-end Lean.

dense-affine-cube-replay.cjs independently compares the core branch product against literal enumeration for 1,200 seeded systems, 230 nonempty intersections, 775,584 literal assignments, accumulated core size 4,755. For each nonempty system it also checks the exact integer reformulations of |H|≤(9/2)δ^(−2) and δ≤(3/4)^t. All pass. Gemini Neon exact XHigh was unavailable until the provider quota reset reported by the preceding wake; no model switch or completed external review.
