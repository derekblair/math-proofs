# Realizing continuous comparison laws inside uniform linear extensions

A finite set of designated labels in a uniformly random linear extension can emulate the full relative-order law of **any finite family of independent one-dimensional log-concave densities**, up to arbitrarily small total variation. There is also a correlated extension with explicit maximum and minimum hinge potentials, optionally subject to an induced order among the designated labels. This gives a reusable source of exact finite probes for proposed small-label inequalities in the 1/3–2/3 program. It does not control comparisons involving all other vertices and does not settle the balance conjecture.

## The clock and witness construction

Use the uniform order polytope representation of a uniform extension: condition i.i.d. uniform coordinates on respecting the poset. Every allowed total order has the same simplex volume, as in [Stanley's order polytope triangulation](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Stanley/stanley.posetpolytopes.pdf). Put a chain of N clock vertices in the poset. Conditional on just their chain relations they are uniform order statistics. Clock rank nearest (N+1)a concentrates at any fixed 0<a<1. In the proof first let N grow with the number of other vertices fixed. Thus we can design the remaining relations using deterministic marker locations, then justify replacing each marker by a finite clock vertex.

Choose a small physical interval [a,a+δ], say a=1/2, for all designated root coordinates X_i, and write x_i=(X_i−a)/δ. Optional inequalities x_i<x_j on the roots can be imposed directly; individual interval restrictions within the cube can be imposed by more markers. For a set of roots S and a normalized knot t, a right witness u satisfies
```
clock(a+δt) < u,       X_i < u for i in S.
```
No other restrictions on this witness are needed. Its available physical interval has length
```
1−a−δt − δ (max_{i in S} x_i−t)_+ .
```
A left witness satisfies u<clock(a+δt) and u<X_i for i in S. Its available length is
```
a+δt − δ (t−min_{i in S} x_i)_+ .
```
Witnesses have no independently imposed pairwise relations (transitive implications are automatic). Given the roots and the clock, free witness volumes therefore multiply. The chain, root box and any prescribed induced order can be satisfied with strict inequalities on a positive-volume region whenever the desired root region has positive volume.

For any c≥0, give the right witness ceil(c(1−a−δt)/δ) labeled copies, omitting it if c=0. After removing its constant length factor, their product converges uniformly as δ→0 to exp(−c(max_{i∈S} x_i−t)_+); this follows by expanding log(1−v)=−v+O(v²) for 0≤v=O(δ). Use ceil(c(a+δt)/δ) copies for the left version. Products realize the exponential of the negative sum of **any finite nonnegative linear combination** of these right/left hinges, on the prescribed root region. Probabilities converge in total variation after normalization. These generators allow genuinely coupled root distributions. No claim is made for arbitrary multivariate log-concave densities.

In one dimension, every continuous convex potential on a compact interval is uniformly approximable by convex piecewise-linear interpolation. Such an interpolation is a constant plus a linear slope and a nonnegative combination of right hinges; a negative slope can be written as a positive left hinge at the interval's right endpoint plus a constant. Log-concave densities with possibly unbounded log at support endpoints can first be restricted to compact subintervals of their support interiors with arbitrarily small discarded mass. Densities on unbounded domains can likewise be truncated and all commonly rescaled to bounded coordinates, preserving comparisons. The positive normalized product then converges in total variation. This proves the independent approximation for the *entire* designated relative-order law, not just pairwise probabilities.

## Finite clock accuracy and why conditioning does not spoil it

Use Lebesgue measure for the physical root cube and average the unnormalized witness/box weight w_N over the order statistics **before** any conditioning except the chain. For deterministic markers let the analogous weight be w and Z=∫w>0. Every witness length is ≤1 and 1-Lipschitz in its one marker. Every root bound changes its indicator on a slab whose width is at most the marker error. Product telescoping, then integrating over the roots, gives
```
||w_N−w||_1 ≤ (L+2d) (1/(N+1) + 1/(2 sqrt(N+2))),
```
where d is the number of roots and L the number of witness copies. There are two bounds per root; use their actual count instead if redundant bounds are retained. The expected absolute error of a marker is bounded by its order-statistic mean rounding error and standard deviation, using its beta law. Root-to-root inequalities enter both weights as the same indicator. Normalizing gives total variation distance at most ||w_N−w||_1/Z: compare normalized densities by adding and subtracting w_N/Z. This may require a large clock because Z can be small, but controls finite error without exchanging the N and δ limits. It also explains why one cannot simply treat the clock as still unbiased after conditioning on all witness relations. Affine changes of physical coordinates and projection to relative order cannot increase this error.

## Implication and exact regression

Every strict comparison-law phenomenon realizable by the above continuous class can be approximated by honest uniform extensions, so an inequality universally valid for a fixed designated relative-order marginal must hold in this closure. This does **not** refute any global-search principle that can exploit comparabilities or pairs involving the clock/witness labels. For example shifted/reflected independent exponentials about a nearly fixed third root recover the type of upper obstruction in [Fishburn's proportional transitivity work](https://doi.org/10.1016/0095-8956(86)90027-4): if X=E−s, Y≈0, Z=s−E′, with E,E′ independent mean-one exponentials, the two consecutive chances approach 1−e^(−s) while the endpoint chance is 1−(1+2s)e^(−2s). At s=log 3 the former approach 2/3 and the latter is strictly below it. Taking s slightly larger and Y in a sufficiently narrow uniform interval gives strict margins and hence finite poset realizations. The Fishburn comparison phenomenon is prior, not a novelty claim.

`node replay-poset-density-clock.cjs` computes an exact rational test with X density proportional to (1−max(1/2,x))² and Y density proportional to y³ on the physical interval [1/3,2/3]. Two right witnesses and three left witnesses give these pinned densities. Piecewise polynomial integration gives Pr(X<Y)=6899/9660. On literal finite clock posets the replay counts linear extensions exactly by dynamic programming over the chain prefix and seven other labels. At clock lengths 11 through 1,535, the comparison converges to the benchmark (last absolute discrepancy less than 0.00053). This is an exact finite counting check of the geometry, not an end-to-end Lean formalization. No priority or conjecture-resolution claim.
