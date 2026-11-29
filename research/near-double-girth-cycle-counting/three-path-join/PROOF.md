# Exact cycle counting by a signed join of three paths

**Theorem.** Fix a maximum degree Δ≥3 and a relative-girth constant C.
For ordinary adjacency-list input of a simple undirected graph
with n vertices and girth at least a supplied g≥3, and an integer
3≤h≤Cg, deterministic exact counting of unoriented simple h-cycles
takes soft-O((n (Δ−1)^ceil(h/3))^α) time, where
α=2w/(w+1) for any fixed available exact square matrix multiplication
exponent w>2 over the rationals (including arbitrarily small fixed
slack in an exponent infimum). No transitivity, named generators,
orbit data, or supplied separators are needed. In the running-time
equation below the input read n is included; if h>n return zero.
For h=O(log n) the polylog factors depend on fixed C,Δ and the chosen slack; for general h use an additional poly(h,log n) factor.

## Three directed paths with unknown endpoints

Choose the three positive integer lengths differing by at most one
that sum to h, in fixed order. For each role enumerate all oriented
simple paths of its length, starting at every vertex. Let the
three roles be A from a to b, B from b to c, C from c to a; the
vertices a,b,c need not be guessed ahead of time. Their names are
matched, respectively, by join key tables between C/A, A/B, B/C.
All three anchors are different in any triangle join because each
individual path has different endpoints.

For each of the three role pairs, with common endpoint v, let I
be their intersection graph: keep common vertices other than v,
and common edges whose endpoints both survive. Then I is a forest
(maximum degree two), being a subgraph of either path, and

  x = number of common surviving vertices
          − number of common surviving edges

is exactly its number of components. Its value is zero iff that
role pair shares only the designated endpoint. This condition also
disallows the other two anchors from unintended interiors automatically.
All three conditions are necessary and sufficient for the three
paths to concatenate into a simple cycle.

There is a constant cap R for x depending only on h/g. To see this,
divide each original path into contiguous segments of length at most
floor((g−1)/2). There are at most 4 ceil(h/g)+4 such segments per
path, using floor((g−1)/2)≥g/4 for g≥3. Any two segments together
have fewer than g edges, hence form a forest. Their intersection
is empty or connected by uniqueness of simple paths in a forest.
The resulting O((h/g+1)^2) intersections cover all common vertices.
After removing v from an intersection path, there are at most two
components, so it suffices to take
R = 2 (4 ceil(h/g)+4)^2. No claim of a small practical constant.

## Signed edge keys and exact algebraic contraction

For any path and each of its endpoint seams, emit a positive
vertex feature for each vertex other than the seam vertex, and a
negative unordered edge feature for each edge not incident to it.
Feature keys have separate vertex/edge namespaces. A matched
feature contributes +1 or −1; the sum over matches is x.

Let P(x)=product(j−x,j=1..R) and expand in ordinary powers.
It equals R! at x=0 and vanishes for integer 1≤x≤R. For its
degree-j monomial, expand x^j as the sum over ordered j-tuples of
features, allowing repetition. Matching a tuple matches each
coordinate exactly, contributing the product of feature signs.
Assign the coefficient and signs to the path at the outgoing
seam, and only a neutral weight 1 to the incoming seam. The empty
tuple handles j=0. Each original path emits one integer row on
its two incident pair keys for every combination of the two
seam tuples. A pair key includes the designated endpoint ID and
the full ordered tuple. The three key domains are typed by their
role pair. Group repeated rows by summing weights and drop zero
rows. There are at most O(h^(2R+O(1))) emitted rows per path.

Take the scalar weighted triangle contraction across the three
role edge tables. Expansion by distributivity shows each original
triple of endpoint-compatible paths contributes precisely the
product of the three P(x) values. Valid triples contribute
(R!)^3; invalid ones contribute zero. Each unoriented simple
h-cycle gives exactly 2h triples, one for each choice of orientation
and starting vertex, because the three segment lengths are fixed.
Divide by 2h(R!)^3, once, over exact integers. No division occurs
in the input grouping; there is no sampling or numerical rounding.

Let M=O(n D^ceil(h/3) h^(2R+O(1))) be the emitted row count,
where D=Δ−1. In the tripartite support graph classify a vertex as
light if its incident support degree is at most a threshold T.
Sum all triangles with a light vertex using wedge enumeration
at their first light vertex in a predetermined order. This costs
O(MT) iterations with exact lookups (logarithmic overhead).
Every remaining class has O(M/T) vertices; form dense signed
weighted matrices there and compute their triangle contraction with
a matrix product and an entrywise dot. Cost O((M/T)^w) operations.
Balancing at T=M^((w−1)/(w+1)) gives M^α. Weights of records,
aggregates, and direct loop intermediates have O(log M+R log R)
bits. A fixed rational bilinear scheme recursed to logarithmic
depth only adds O(log M) bits to scaled numerators and denominators:
clear the fixed coefficients' denominators at each level and use
polynomial integer magnitude growth. Thus exact integer/rational
bit arithmetic and deterministic sorting contribute only the
indicated polylog factors when h=O(log n), the regime for the
explicit asymptotic comparisons below. In unrestricted h, replace
soft-O by an explicit extra factor poly(h,log n). This distinction
also applies to graph classes of large girth that permit large h.

## Same-model comparisons and nontransitive dyadic family

The 1997 Alon–Yuster–Zwick sparse triangle counting primitive is
prior (https://people.csail.mit.edu/virgi/6.890/papers/cycles-ayz.pdf);
the signed and typed adaptation above is direct. The exact cycle
case of Björklund–Husfeldt–Kaski–Koivisto, ISAAC 2018 Corollary 3
(https://doi.org/10.4230/LIPIcs.ISAAC.2018.17), takes
O(n(2Δ−2)^ceil(h/2) h² log n) without any relative-girth promise.
Giscard–Kriege–Wilson use connected-induced-set enumeration for
all lengths up to h, a different parameter bound (Theorem 1,
https://eprints.whiterose.ac.uk/id/eprint/142675/1/Algo.pdf).
The method compared most stringently here is the prior explicit
relative-girth signed two-half join, O~(n D^(h/2)), which already
removes the full subset factor using the same overlap statistic.
The new method uses unknown separator addresses as join variables,
not pinned roots. It is not uniformly an acceleration; take the
minimum where applicable. Fixed-length cycle listing results, e.g.
arXiv:2607.27147, are a different output and parameter regime.
No general lower bound or literature priority is asserted.

For h=c log_D n+O(1), the new exponent is α(1+c/3), strictly
less than 1+c/2 once c>6(w−1)/(3−w). With the conservative
w=2.372, valid using arXiv:2404.16349 plus slack, the crossover
is below 13.109. The primary result in arXiv:2404.16349 applies its
tensor framework over fields, including the rationals; fixing one
exact bilinear base with sufficient exponent margin permits exact
rational recursion with the bit accounting above.

For a concrete infinite family, take fixed-degree-6 bipartite
Lubotzky–Phillips–Sarnak graphs (p=5;
https://doi.org/10.1007/BF02126799), choosing sufficiently large
primes q ≡ 13 mod 20 so (5/q)=−1. In Case (i)(a) of the primary
paper, the bipartite graphs have n=q(q²−1) and girth at least
4 log_5 q − log_5 4 ≥ (4/3)log_5 n−O(1).
Keep any spanning tree and delete any ceil(n/log² n) distinct
edges outside that spanning tree. This preserves connectedness
and cannot decrease girth; the resulting graphs are nontransitive
since some vertices lose incident edges and others do not.
The maximum degree remains 6. Take h to be the least power of
two ≥14 log_5 n, so 14≤c<28, and a publicly certified girth lower
bound g=Theta(log n) from the construction. This remains within
a fixed relative-girth constant, while the comparison is a strict
polynomial gain against the prior explicit two-half method.

In fact on these inputs, half enumeration really has
Ω(nD^floor(h/2)) rooted half walks, not just that upper bound.
In the original regular graph take a uniform nonbacktracking
walk of length O(log n). For any two indices distance at least
g apart, condition on the walk up to k edges before the later
index where k=floor((g−1)/2). At most one k-edge path from that
position to the earlier indexed vertex can occur: two distinct
paths of that length create a cycle of length ≤2k<g, and the
tail is simple as k<g. The conditional probability of such a
return is at most D^(−k). Indices closer than g cannot repeat.
Apply the O(h²) union bound, which is o(1). Among all uniform
rooted NB walks, at any fixed position the directed edge is
uniform by regularity (the directed-edge walk is doubly
stochastic). Thus deleting ceil(n/log² n) edges affects at
most O(h/log² n)=o(1) of these paths. The remaining simple
half paths force the stated explicit enumeration work.
This is an analytical large-input example, not an attempted
runtime benchmark on lengths 14 log_5 n at toy sizes.

## Exact finite replay

Run python3 replay.py (standard library only). It independently
checks component counts and joins on small controls, using direct
sparse scalar contraction rather than fast asymptotic matrices,
and compares all results against a separate simple-path DFS.
The replay computes a tighter overlap cap by explicit pair audit;
the algorithm uses the proven uniform cap and does not need
that quadratic audit. See CONTROL.log. Neither the numerical
replay nor this written theorem claims end-to-end Lean verification.
