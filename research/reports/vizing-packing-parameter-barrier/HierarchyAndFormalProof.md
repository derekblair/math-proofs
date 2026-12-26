# Exact integer-packing hierarchy and a fully formalized realization

December 7, 2026. This is a strengthening and formal verification of the packing-parameter realization in README.md, not a proof of Vizing's conjecture.

## A complete Lean proof of the core realization

`VizingRealization.lean` constructs a finite simple split graph for every k>=3, proves the exact domination number k, distance-two packing number 1, and integer 2-packing number k, with matching witnesses and universal upper/lower bounds. It proves the graph's adjacency is symmetric and loopless and that the closed-neighborhood relation in the domination and packing definitions agrees with adjacency or equality. The main theorem `VizingRealization.realizes_barrier` checks with only the standard Mathlib axioms (propext, Classical.choice, Quot.sound); no sorry, axiom declarations or native_decide.

This fully formal construction is an alternative, simpler graph. Its independent vertices are k special vertices T and 2(k-1) outsiders. Its clique has a center for every ordered choice of two independent vertices (allowing repetitions) and one outsider. The center sees precisely these up to three independent vertices. All vertices have a common closed neighbor pairwise; any triple with at least one non-special vertex has a common closed neighbor. Each center can dominate at most three independent vertices, so domination requires at least k; k-1 centers covering one special/two outsiders each plus the last special vertex attain k. The special indicator is a 2-packing of weight k; if a 2-packing has a weight-2 vertex it has no other positive vertex, and otherwise its support lies within T or has at most two elements. This directly certifies the parameter point p=1/k in the published Aliabadi–Krop [arXiv:2607.01109v3](https://arxiv.org/html/2607.01109v3) Remark 6.3. The usual additive disjoint-union argument in README.md gives every rational p<=1/3. The stronger fractional-domination claim concerns the original F_k in README.md, not this alternative graph.

## A general family with the entire integer hierarchy

Let k>=3, 2<=r and 2r<=k+1. Generalize the original incidence construction F_k to F_{k,r} by replacing pairs P of T with all r-subsets P of T. Thus T contains k independent special vertices, J contains 2k indices, each independent u_A is indexed by a (k+1)-subset of J, and clique centers c(j,P) see P and the u_A with j in A. The exact domination number remains k: choose k distinct indices and r-subsets covering T; the lower bound by unused indices is unchanged. All vertices have pairwise intersecting closed neighborhoods (since r>=2), so rho=1. Equal fractional center weights with total k/r dominate T exactly with weight 1, outsiders with (k+1)/(2r)>=1, and the clique with k/r>=1. Weight 1/r on T is a matching fractional packing. Therefore gamma_f=k/r.

For every integer m>=0, the exact packing value is
```
rho^{ {m} }(F_{k,r}) = k floor(m/r) + floor(2k (m mod r)/(k+1)).
```
In particular all even capacities in the original F_k=F_{k,2} give mk/2, and all odd capacities give k(m-1)/2+1. This is an exact formula, not just a fractional upper bound.

### Reduction to one integer parameter
Let d be the total weight on clique centers, M the maximum over indices j of the total weight of outsiders u_A containing j, and B the sum of the r largest weights on T. The simultaneous closed-neighborhood capacity constraints on all clique centers are exactly d+B+M<=m. Independent vertex constraints follow from these: a special weight is at most B, an outsider weight at most M, and the incident center weight at most d. We may eliminate all center weights without decreasing total weight, by moving d units to one special vertex: B increases by at most d, so capacity remains feasible.

Given a budget L=m-M on the sum of the r largest special weights, their maximal total is
```
top(k,r,L) = k floor(L/r) + (L mod r).
```
Indeed the r-th largest is at most floor(L/r) and all others no larger. Equality is attained by floor(L/r) on every special vertex plus the remainder on a single special vertex. For the outsiders, summing index loads gives (k+1)s<=2kM when s is total weight. This bound is sharp for every M: take s=floor(2kM/(k+1)) consecutive blocks of size k+1 in an indefinitely repeated cyclic list of the 2k indices. Every block is a legal subset; repeated blocks become integer weights on that same outsider vertex. Index loads differ by at most one, hence are at most M. Thus the packing optimum equals the maximum over integer 0<=M<=m of
```
top(k,r,m-M) + out(k,M),    out(k,M)=floor(2kM/(k+1)).
```

### Exact optimization
Write m=qr+u, 0<=u<r. Whenever M>=r, replace M by M-r: special capacity increases by r, giving k more special weight; outside loss is at most ceil(2kr/(k+1))<=k because 2r<=k+1. So some optimum has M<r. For M<=u the objective is kq+u-M+out(k,M), which is nondecreasing in M because out(k,M+1)>=out(k,M)+1. Its maximum on this range is at M=u. For u<M<r, subtract the candidate at M=u. The difference is
```
-k+r+u-M + out(k,M)-out(k,u)
<= -k+r+M-u <= -k+2r-1 <= 0.
```
Here the middle estimate uses out(k,M)-out(k,u)<=2(M-u). Thus M=u is globally optimal. The explicit maximizer uses uniform weight q on every special vertex and the cyclic outside witness of size out(k,u). This proves the formula.

`VizingHierarchy.lean` kernel-checks the full universal integer optimization (including the cyclic remainder and carry cases, independent of graph incidence). `vizing-hierarchy-replay.cjs` checks all k=3..80, legal r and m=0..100: 8,035,560 exhaustive objective comparisons, 157,560 cyclic witnesses, 3,767 sorted special-weight assignments. Full graph incidence-to-optimization reduction is written, not yet formalized in Lean, whereas the alternative graph's core realization above is fully formalized.

## Reproduction
Lean files in this report using Mathlib were tested with Lean v4.34.1 and matching Mathlib compiled modules, using `lean --stdin` with the Mathlib LEAN_PATH. The separate VizingPackingBarrier.lean uses only core Lean v4.36.0. The two JavaScript replays run under standard Node.js. The graph-invariant theorem and optimization theorem print only the standard axioms, no admitted statements. No external priority, publication or product counterexample claim.
