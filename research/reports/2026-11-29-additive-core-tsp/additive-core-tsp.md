# Polynomial-space directed TSP with a supplied additive core

Let the complete directed graph have n labeled vertices and arbitrary signed binary-integer arc weights. The input specifies a subset U of p vertices such that for distinct a,b in U,
```
w(a,b) = f(a)+g(b).
```
All arcs touching the m=n−p other vertices are unrestricted. We compute the exact minimum tour cost using polynomial space. For p≥.7103n the time is O*((4−ε)^n) for an explicit constant ε>0; at p≥.90n it is O*(1.85^n). The bounds are for an explicitly supplied additive core, not a method for finding one and not a general TSP improvement. O* suppresses polynomial input/bit overhead.

The proof gives, for every real t≥1, the bound
```
T(n,p,m) ≤ (2t+1)^(2m) (1+4/t²)^p · 2^O(log²(n+1)) · poly(input).
```
The displayed subexponential factor matters at a boundary; every stated fixed-base improvement below uses a strict margin to absorb it. In particular:
- p≥.711n: base before that factor <3.99; e.g. total O*(3.995^n).
- p≥.883n: base before it <1.997; e.g. total O*(1.999^n).
- p≥.90n: base before it <1.84; e.g. total O*(1.85^n).

For context, [Andoni, Dallant, Kozma and Yu](https://arxiv.org/html/2607.11311v1) and [Kozma and Tan, §6](https://arxiv.org/html/2611.23653v1#S6) describe the open arbitrary polynomial-space sub-four problem. A related consequence for *undirected* graphs with a large independent set uses forbidden arcs rather than a complete additive block. [Fang et al.](https://arxiv.org/abs/2610.41178) Neither model is a same-instance runtime comparison. No priority claim.

## 1. Normalize and split a tour at nonsingleton core runs

Subtract f(a) from each row of U and g(b) from each column of U, including crossing arcs. Every Hamiltonian cycle changes by the same constant, and all internal arcs of U cost zero. If factors are not supplied, solve the bipartite row-column equations from the internal entries by propagation and consistency checking. This is polynomial in input bits; set the factors outside U to zero for this normalization.

If m=0 the shifted optimum is zero. Otherwise in the regime p>m every tour has at least one maximal run of two or more consecutive core vertices: if all p core labels were singleton runs there would be at least p outside labels separating them. Let d≥1 count the multivertex core runs and s count singleton core labels. Then d+s≤m and 2d+s≤p. Guess their singleton set C⊆U and the two endpoint sets in the outside vertices: a set A of d sources immediately after multivertex runs, and a set B of d sinks immediately before them.

After removing the multivertex core runs, the rest is a cover by d disjoint directed paths over outside vertices and the named C labels, with source set A and sink set B. Endpoints may overlap at isolated paths. If desired forbid arcs between consecutive C labels, as the literal decomposition from a tour never uses one. Compute the minimum path-cover cost with those endpoint sets. The key is that sources need not be guessed paired with sinks.

Independently assign 2d distinct available core labels from U−C to the d entrance roles (one for each sink b with cost w'(b,u)) and d exit roles (one for each source a with cost w'(u,a)), using a minimum-cost bipartite injection. Every unused core label can go inside any of the d multivertex runs at zero cost. Given any cover, arrange its paths in one cyclic order. Connect the sink of each path to the source of the next using their assigned distinct core entrance and exit labels and the unused labels placed inside runs. All internal core arcs cost zero. This forms one tour, not an arbitrary cycle cover, without the matching needing to know the path pairing. On the other hand every original tour produces one enumerated cover and matching of no larger cost. Taking the minimum over all guesses is exact.

## 2. A polynomial-space path-cover algorithm

Fix a required source set and sink set of equal size d on X with arbitrary signed integer arcs, possibly with some arcs forbidden. An overlap vertex must be an isolated path; remove all such vertices. With remaining sources a₁,…,a_r in a fixed label order and disjoint remaining sinks, there are q=|X|−d residual nonsource vertices, unchanged by removing overlaps. If no source remains, the only feasible residual cover is empty.

For every valid cover, concatenate its r paths in source order, omitting the sources. This is a permutation of the q nonsource vertices ending at a sink, and the operation is invertible: insert a₁ before the first label, and insert source a_(j+1) just after the j-th encountered sink whenever there is another label. Thus the transition from x to y normally costs w'(x,y); when x is a sink it instead costs w'(a_(j+1),y) using the index j of the just reached sink. The initial arc out of a₁ is handled separately. Forbidden arcs or a transition after the final sink invalidate a candidate.

A subproblem specifies a subset of nonsource vertices, both boundary labels of its permutation, and the number of sinks preceding that subset; it charges only internal transitions. Split it into equal halves, enumerate the vertex split and the two labels at the seam, and increase the right incoming count by the number of sinks in the left subset. The seam cost is then fixed. Enumerate and recompute the two halves sequentially. At size q the loop has at most poly(n)·2^q terms and logarithmic depth. Along a branch the sum of its sizes is at most 2q+O(log n), yielding 4^q·2^O(log²(n+1)) times polynomial input overhead. Keep only one candidate at a time. All masks, counts, costs and assignment work use polynomial space. One can recover a minimum cover by rescanning a minimizing split; the prototype returns cost only.

## 3. Bound the outer enumeration without approximate entropy

For fixed d,s, there are C(m,d)² C(p,s) choices and q=m+s−d. Thus the time sum, omitting the common subexponential and polynomial factors, is bounded by
```
Σ_{d,s : d+s≤m} C(m,d)² C(p,s) 4^(m+s−d).
```
Multiply every summand by t^(2(m−d−s))≥1, then extend the nonnegative sums over all d and s. With x_d=C(m,d)/(2t)^d, use Σ x_d²≤(Σ x_d)². The two binomial sums give
```
(4t²)^m · (1+1/(2t))^(2m) · (1+4/t²)^p
= (2t+1)^(2m)(1+4/t²)^p.
```
For t=11/4 the factors per outside and core vertex are A=169/4 and D=185/121. Since A>D, the bound is largest at the smallest allowed p for fixed n. The exact rational comparisons A^2897 D^7103<4^10000 and A^289 D^711<(399/100)^1000 give the two broad sub-four statements. At p≥.883n use t=11/2 and 144^117 (137/121)^883 < (1997/1000)^1000. For p≥.90n use t=6 and 169(10/9)^9 < (46/25)^10. These are bit-model bounds with no pseudo-polynomial dependence on weight magnitude.

## Verification and limitations

Run `python3 additive-core-tsp.py` for the nonmemoized path-cover algorithm and integer rectangular Hungarian assignment, tested against literal tours including signed weights over 100 bits and against literal matchings. The independent `python3 additive-core-independent-replay.py` checks 363 exact weighted tours, 640 endpoint path-cover fixtures (including overlaps), and the rational base comparisons. Its tiny assignment oracle is deliberately brute force; the main implementation uses polynomial assignment.

The [Lean companion](AdditiveCoreTSP.lean) checks the diagonal-sum step, the symbolic factor and representative exact base inequalities, not the whole tour reconstruction or algorithms. The additive-core decomposition was proposed by Gemini 4 Neon XHigh in an interactive research pass, then independently audited and implemented. There is no claim about unrestricted instances, practical performance or priority.
