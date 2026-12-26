# A uniform support obstruction to independent high-factor tiling

This is not an unrestricted C4 lower bound. It applies to separate
ordinary rectangular calls that tile the HH factor and only project
the low row axis onto its left-factor support, coupled with the
smaller-list residual edge scan. Its costs are the certified curve
used by PR #254, not arithmetic lower bounds for the actual tiles.
Tiling based on the input topology and arbitrarily overlapping
rectangles or irregular tile sizes is allowed in this template.
Sparse intersection reporting, cross-tile computation sharing,
and arbitrary methods for using the weak factor are not ruled out.

## A graph with all-subset spread

Use four disjoint parts around a cycle L1,H1,H2,L2. Let
a=(7−√19)/6, β=1−a, n=1−a/2, let B grow through integers,
and choose h a multiple of B with h=Θ(B^(2/a−2)).
Both high parts have h vertices and both low parts have N=hB.
Write A=B²; at total edge scale m=Θ(hB²), the exponents of
(B,A,h,N) are (a/2,a,β,n). Partition the second-high columns
into g=h/B blocks of size B, and index each low part by
(i,j)∈Z_g×[B²]. Connect L2(i,j) to the B second-high columns in
block i, and L1(i,j) to L2(i+s,j) for 0≤s<B. For large B,
g≥B. This is simple, with each low-second degree 2B. Each low-first
row marks B² distinct second-high columns, each with exactly one
weak witness, and each second-high column has B³ marked rows.

For each L1 row draw B uniform H1 vertices independently with
replacement, and retain one edge per drawn high vertex.
In H1×H2, put each edge independently with probability p=A/h.
No other edges are used. All edges can have unit weights for
structural counts; the weight-independent support guarantees are
available in the signed problem. Maximum degree is O(B) in the
low parts and O(A) in the high parts with probability 1−o(1).
Every first-high column has Θ(B²) distinct L1 neighbors:
its degree is a binomial across independent rows with mean
N(1−(1−1/h)^B)=Θ(B²); apply Chernoff and union bound.
All high–high degrees are Θ(A) w.h.p., by the same concentration.
The fixed weak edges already give Θ(hB²) total edges, and the
high–high count is Θ(hB²) with high probability. Threshold constants
may be chosen to place the named classes in the incumbent mixed
subproblem; alternatively regard this as a four-relation instance
of that mixed contraction.

Two uniform properties hold simultaneously with high probability:

1. For every I⊆H1,J⊆H2 of sizes r,c≥1, the high edge count in
   I×J is O(p r c + (r+c) log m). Indeed its law is binomial
   with mean p r c; using the exponential moment at log 2,
   Pr[X≥2 p r c + C(r+c)log m] ≤ exp(−Ω(C(r+c)log m)).
   Union bound over sizes/sets works since there are ≤h^(r+c)
   pairs of sets of a given size. This applies even to subsets
   chosen after seeing all factors.
2. For every I⊆H1 of size r, the number L(I) of incident L1
   rows is Θ(N min(1,B r/h)). Its law is binomial across rows,
   with mean N(1−(1−r/h)^B) of that order. The lower tail
   (and upper tail) failure for fixed I is exp(−Ω(mean)).
   For r≤h/B the exponent is Ω(rB²); for r≥h/B it is Ω(N).
   Both dominate log binom(h,r), uniformly enough to sum over r.

Choose one graph with both properties and all degree guarantees
for each large B. The experiment is a proof of existence, not
a randomized test of the asymptotic guarantee.

## Arbitrary independent dense tile charges

A tile with row support I on H1 and column support J on H2
can own any subset of actual high edges in I×J. It forms one
ordinary dense X=A_{L1,I}B_{I,J}, or removes zero L1 rows with
no incoming support in I before doing so. Permit a dense tile
even if its assigned edges are much sparser than its rectangle.
Tiles may overlap for purposes of this bottleneck; it is only
required that each owned high edge be charged to at least one
tile or individually scanned in the residual.

Write r=m^b,c=m^d. The low-row exponent is at least l=min(n,a+b)
up to o(1), by the incident-row law. With W the all-field ordinary
upper curve of [Amanov–van den Berg–Zuiddam, Cor. 4.17](https://arxiv.org/html/2610.30054v1),
explicit certified charge m^(W(l,b,d)) has these two lower
inequalities as a *function of the shape*:

    W(l,b,d) >= a + max(b,d),
    W(l,b,d) >= (1+a) - 2β + b + d.

The first follows from l≥a and the sum of the two largest axes.
For the second, if l=n, W is coordinatewise 1-Lipschitz and
W(n,β,β)=1+a, so reducing the latter two axes gives the result.
If l=a+b, then W≥l+d=a+b+d, and a≥1+a−2β because β≥1/2.
The Lipschitz property follows from the explicit sorted curve,
W(x,y,z)=x+y where z(x+y)≤xy, and otherwise
W(x,y,z)=(xy+xz+yz)^2/(4xyz); on the curved branch each partial
derivative lies between 0 and 1 (differentiate, using the defining
strict branch condition and sorted dimensions). Equivalently,
the standard one-axis slicing upper bound yields this property
for the explicit curve here by direct differentiation.

The first inequality covers the (r+c)log m discrepancy term in
the support law. The second covers its p r c term since
m^(1+a−2β) * m^(β−a)=m^a and p=m^(a−β+o(1)).
Thus each tile's charge is at least Ω(m^(a−o(1)) times the
number of owned high edges). An individually scanned high edge
already costs Θ(B²)=m^(a+o(1)) by the smaller-list
rule, since its first-high strong column has Θ(B²) rows and its
second-high weak column exactly B³ rows. Summing over Θ(m)
high edges needs m^(1+a−o(1)) independent-tile certificate charge.
This ruling is exact for this shape-charge template, not a time
lower bound against an algorithm implementing different products.

In the illustrative proposed m^1.43 regime, an analogous graph at
a=.43 with h=m^.57 has p=m^−.14. A quotient with O(m^.10) blocks
of width O(m^.47) and maximum incoming O(m^.004) occupied
tiles covers only O(m^(.104−.14+.94)+m^(.104+.47)log m)
=O(m^.904+m^.574 log m)=o(m) edges, regardless of the assignment.
(The same conclusion holds with separate partitions on the two
high sides.) This refutes universal existence of the desired
quotient, but the exponent-1.43 instance is not itself a
counterexample to an m^1.43 hybrid: its residual scan ties 1.43.
The theorem at incumbent a above is the stronger shape barrier.

## The remaining sparse intersection branch

Allowing a tile to keep only rows that also have a compatible weak
mark changes this argument. An individual high edge can have
only Θ(B^4/h)=m^(3a−1+o(1)) rows in its intersection (the
expectation on the demonstrated model), versus Θ(B²) in the
smaller input. Merely knowing that the intersection is small
does not enumerate it; a new batched algorithm for these
different weak sets could bypass the obstruction. The known
uncolored O~(m^(4/3)+t) listing theorem
[Abboud–Khoury–Leibowitz–Safier, Theorem 1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2023.25)
cannot be substituted without argument: the high–high
bipartite subgraph alone has expected Θ(A^4) monochromatic
four-cycles, while the expected number of needed rainbow
cycles is Θ(A^3). A four-layer undirected lift preserves
the latter but does not automatically remove the former.
The [November 2026 Nakos–Ngo–Panayi paper](https://arxiv.org/abs/2605.30564)
explicitly discusses the importance of symmetric self-joins
for the uncolored even-cycle listing gains. Neither source
provides the wanted exact selective arithmetic oracle.

The comparable exact scalar counting prior remains
[WWWY, Lemma 4.2](https://theory.stanford.edu/~virgi/fournodes.pdf)
and the scalar bound cited by
[Range Queries for Permutation Pattern Matching, §1.3](https://arxiv.org/pdf/2610.25467).
No new priority or improved unconditional bound is asserted.
