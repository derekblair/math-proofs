# Exact no-reuse min-plus formula complexity of directed TSP

Consider a binary tree formula with min and ordinary plus gates. Input leaves are directed arc weights or fixed real constants. There are no repeated subformula pointers, weight-dependent control flow, multiplication gates, or cancellations: reuse of a result would be a circuit rather than this formula model. A variable leaf is charged once per occurrence. We consider complete directed graphs with fixed vertex labels and no self-loops.

Define
```
H(1)=1
J(d,p)=p·C(d−1,p),  1≤p<d
H(d)=min_p J(d,p)·[H(p)+H(d−p)].
```
For directed TSP on d≥2 vertices, the exact minimum number of variable-leaf occurrences is **H(d)**. The same d-edge recurrence is exact for a directed Hamiltonian path with fixed endpoints and d+1 vertices. In particular
```
H(d) = 4^d · 2^( (log₂ d)^2/4 + O(log d) ).
```
This holds even when only inputs from {0,1,2} are required, or when the input is restricted to directed metrics with off-diagonal weights {2,3,4}. In particular no (4−ε)^d fixed min-plus formula family can solve the problem in this model. This is not a lower bound for arbitrary polynomial-space algorithms, shared circuits, branching algorithms or symmetric TSP.

**Credit and context.** The fixed-context method for formula growth is from [Snir, ICALP 1980, §§2–3](https://snir.cs.illinois.edu/listed/C3.pdf). The Hamiltonian support capacity (d−1)! is in [Jerrum and Snir, JACM 1982, §4.4](https://snir.cs.illinois.edu/listed/J7.pdf), where it is used in a different shared-circuit bound. This report combines those classical ingredients, gives matching pivot formulas and a sharp logarithmic-square correction, and shows the finite-weight restriction and weighted gate objectives explicitly. It is not a priority claim. Recent [Dallant–Kozma](https://arxiv.org/html/2604.05645v1) and [Andoni–Dallant–Kozma–Yu](https://arxiv.org/html/2607.11311v1) study exponential-time/space tradeoffs; the general sub-four polynomial-space question is separate.

## 1. Extract the Hamiltonian support on a three-weight domain

Expand a min-plus formula conceptually as a minimum of affine monomials b+Σ_e α_e w_e with nonnegative integer exponents α_e; write d for the sum of exponents. All-zero weights force every output bias b≥0. All-two weights force b+2d≥2n for an n-edge tour. For any target tour use weight one on its arcs and two off them. The optimum is n. A minimizing monomial cannot have d<n, since then b+d≥2n−d>n, and cannot have d>n because b≥0 and all weights are at least one. It follows that every target has an output monomial of bias zero, degree n and support confined to that tour.

A zero-bias monomial must use a variable in each vertex's outgoing row and incoming column: setting only that row (or column) to one produces optimum one. Otherwise that monomial would give zero. Thus every zero-bias degree-n monomial is a permutation incidence vector. It cannot be a disconnected cycle cover, because weights zero on its arcs and one elsewhere would give value zero when every directed Hamiltonian cycle costs at least one. This also shows the target monomials above are the exact tour incidences. The same argument for fixed-endpoint paths uses d=n−1 arcs and the d required rows and d required columns (omitting the last vertex's row and first vertex's column). A resulting non-path degree-d support is rejected by the same zero-versus-one test.

Prune the formula to its lexicographically smallest (bias,degree) monomials. At a plus gate the smallest pair is the sum of smallest pairs of its two children, because lexicographic minimization commutes with independent addition. At a min gate keep only children attaining the smallest pair. The root pair is (0,n) for tours or (0,d) for paths, and the retained support is precisely all desired incidences. Contributions of degree zero can be erased when counting supports, since they contribute only the empty exponent vector; remove any resulting unary nodes. Every pruning step only decreases variable leaves and gate counts.

For directed metrics {2,3,4}, subtract two from all weights and interpret each formal monomial with effective bias b+2d−2n at the root (or subtract 2d for a fixed-length path). This is analysis, not insertion of shift gates: use a +2 bias contribution per original variable leaf to compute all lexicographic keys and then prune the original tree. The shifted instances stay in the directed metric domain because a two-arc detour through a third distinct vertex is at least four and each arc is at most four.

## 2. Exact lower bound from conditioned supports

Fix a positive-degree live subtree of degree d. Choose one monomial from each plus-sibling along its path to the root, fixing a single complementary context. Every monomial of this subtree, joined with that same context, must be a valid output incidence. In a tour the fixed complement consists of n−d arcs of one tour, hence d oriented path components covering the vertices, including isolates. Completion chooses a cyclic order of these components, so the subtree support has at most (d−1)! members. Every subtree monomial also has the same row and column sets: precisely the missing rows and columns of the context. For a fixed-endpoint path the context leaves d+1 components, with the first and last components fixed and distinct, so there are again at most (d−1)! completions.

Define its density ρ=|support|/(d−1)!≤1. At a min node (union of supports), ρ≤ρ_left+ρ_right. At a plus node whose degrees are p and q=d−p, the fixed outgoing row sets of the two children are disjoint. Thus their support products are injective, and the density is ρ_left ρ_right/J(d,p) because
```
(d−1)! / [(p−1)!(q−1)!] = p·C(d−1,p).
```
Inductively the number of leaves in a subtree is at least H(d)ρ. The leaf case has degree one and density one; the min case follows by the union inequality. For plus, density factors are in [0,1], so H(p)ρ_left+H(q)ρ_right≥[H(p)+H(q)]ρ_leftρ_right≥H(d)ρ. At the root ρ=1, because the support comprises all (d−1)! tours or paths.

## 3. Matching formulas, including weighted objectives

For a fixed-endpoint d-edge path choose the vertex visited after p edges, then its p−1 earlier internal vertices. This gives (d−1)C(d−2,p−1)=J(d,p) choices and partitions all valid paths. Each such term is the plus of two smaller endpoint paths, and the min over choices recovers the optimum. At a cycle root anchor a vertex, then choose the vertex visited after p edges and the p−1 vertices preceding it in exactly the same way. Taking minimizing splits proves the matching H(d) bound, with no constants. The binary formula therefore also has exactly H(d)−1 internal gates, and these are minimal for the combined gate objective.

More generally, assign costs a,b,c≥0 to a variable occurrence, plus gate and min gate respectively (constant leaves are free). The exact minimum cost is K(d)−c, where
```
K(1)=a+c
K(d)=min_p J(d,p)·[K(p)+K(d−p)+b−c].
```
For the upper bound, each split uses J plus gates above recursively optimal children and J−1 min gates to combine the terms; shifting by c gives the displayed recurrence. For the lower bound, use shifted subtree cost and the same density induction. At min a shifted parent cost is the sum of shifted children. At plus it is their sum plus b−c. If b≥c use the ordinary product inequality. If b<c, write e=c−b, child densities x,y, shifted child costs A,B. Then A≥c and A≥xK(p), B≥c and B≥yK(q). Hence
```
A+B−e−xy(K(p)+K(q)−e)
    ≥ (1−y)A+(1−x)B−e(1−xy)
    ≥ c(1−x)(1−y) ≥ 0.
```
This proves the claim for every nonnegative objective, including plus-only and min-only. The earlier finite-weight pruning cannot increase any such objective.

## 4. Evaluate the leading terms of H

Let p≤d/2. Uniformly for d≥25,
```
J(d,p)/4^p ≥ √d/8.
```
If p≥d/4, monotonicity in d and C(2p,p)≥4^p/(2√p) give J(d,p)/4^p≥√p/4≥√d/8. This central binomial inequality follows by induction from the ratio of C(2p,p)/4^p at p+1 to its value at p, namely (2p+1)/(2p+2). If √d≤p≤d/4, C(d−1,p)≥((d−1)/p)^p gives J(d,p)/4^p≥p(1−1/d)^p≥3p/4. If p≤min(√d,d/4), the same base (d−1)/(4p) is ≥√d/5≥1, so keeping just one of its p factors proves the bound.

For the lower asymptotic follow the larger child q=d−p in a minimizing H split, discarding the other positive child term. In H(d)/4^d the factors 4^p telescope, leaving a product of the ratios above. Such a chain decreases by at most a factor of two per step. While d≥256 each factor √d/8 is ≥1; the terminal normalized H at d<256 has a positive absolute minimum. For the first floor(log₂(d/256)) steps the current size is at least d/2^i. The product of √(d/2^i)/8 contributes 2^((log₂ d)^2/4−O(log d)). This proves the lower asymptotic with its logarithmic-square coefficient.

For the upper, use balanced p=floor(d/2), q=ceil(d/2). The standard central binomial upper bound gives J(d,p)=O(√d·2^d); summing both children costs at most a factor two compared with the more expensive one. Along a recursive branch, the sizes satisfy d_i≤d/2^i+O(1), hence their sum is ≤2d+O(log d) and the product of their square roots is at most 2^((log₂ d)^2/4+O(log d)). This gives the matching leading upper bound.

## Verification and limitations

Run `python3 tsp-formula-replay.py`. This uses the exact recurrence to construct literal variable-leaf formula trees and compares 396 optima against full permutation enumeration (directed paths, unrestricted small integer tours, and metric tours), 300 contracted-context counts, 3,940 exact factor checks and 84 weighted-objective tree costs. These are finite replays, not a runtime benchmark.

[Lean](TropicalTSPFormula.lean) kernel-checks the pivot and support-factor identities, ordinary and negative-offset density steps, exact central-ratio inequalities and a finite base comparison. It does not formalize every contextual combinatorial argument or give a lower bound for any general RAM algorithm. The formula shape is a single fixed tree and the theorem has no claim about priority.
