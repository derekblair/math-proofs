# A uniform overlap/replication barrier for mixed C4 routing

This is a worst-case obstruction to two explicit, input-adaptive
mixed-term certificate families. It is not a lower bound for signed
C4 arithmetic, nor does it rule out lazy joint intersection
reporting. The published unrestricted exponent is not changed.

Let a=(7−sqrt(19))/6, β=1−a, n=1−a/2. Let B tend to infinity,
take h=Θ(B^(2/a−2)), and put N=hB. The high sides H1,H2 each
have h vertices and each low side X,Y has N. There are four
independent factor relations around the cycle X,H1,H2,Y:
1. every x draws B IID uniform H1 neighbors and deduplicates;
2. H1×H2 edges are Bernoulli with probability B²/h;
3. each y↔z∈Y×H2 edge is Bernoulli with probability B/h;
4. every x draws B IID uniform Y neighbors and deduplicates.

All graphs are simple. With probability 1−o(1), every row has
Θ(B) distinct draws in both sampled factors; e.g. chance of
≤B/2 distinct values in B uniform draws from universe U is at
most binom(U,floor(B/2))(B/(2U))^B=exp(−Ω(B log(U/B))).
H1/H2 high edges have degrees Θ(B²) on both axes. Each H1
has Θ(B²) row neighbors from X (independent across x); each H2
has Θ(B²) Y neighbors; each Y has O(B) neighbors per factor.
These all follow from binomial concentration (the remaining
incoming Y degree counts before dedup have mean B). Union
bounds hold because B grows polynomially in h. Thus total
m=Θ(hB²), low degrees are O(B), and named colors have the
usual incumbent scales. The theorem concerns this fixed layered
mixed subproblem; it allows arbitrary signed weights on the
structural edges and can take unit weights for support witnesses.

Write S[x,z] for the sum of weak two-hop products X→Y→H2,
and say a mark exists when at least one such topological path
exists. Each row has Θ(B²) marks w.h.p.: conditional on the
weak X→Y row having Θ(B) distinct elements, marks across H2
are independent Bernoulli of probability Θ(B²/h). Each
column has Θ(B³) marks w.h.p.: conditional on its Θ(B²) Y
neighbors, its mark process is independent over all X rows,
with probability Θ(B²/h) per row.

## Every five columns are rarely marked together

For a subset Q of H2 let D(Q) be those weak centers Y adjacent
to every column in Q. For a fixed Q of size s, |D(Q)| is
binomial with mean N(B/h)^s. Uniformly over the choices:
- for s=1 it is Θ(B²);
- for s=2 it is O(B³/h), whose exponent in B is positive;
- for s=3 it is O(log h), since mean B⁴/h² tends to zero.
Union bounds and a binomial exponential moment suffice; monotonicity
extends the third upper bound to any s≥3. Condition on this event.

Fix five columns Q. If one X row marks all five, choose a
witness draw position for each column. Their shared positions
partition the five columns. For any fixed set partition
Q=Q1⊔...⊔Qk, the probability of distinct positions
witnessing every block is at most

    ∏_{j=1}^k B |D(Qj)| / N.

The B^k factor counts assignments of positions; entries in distinct
draws are independent even though they might coincide as vertices.
A singleton factor is O(B²/h). A pair factor O(B³/h²) is no
larger than constant times the square of a singleton estimate.
If all blocks have size ≤2, the partition bound is O((B²/h)^5).
Otherwise at least one factor is O(log h/h), and the other factors
are O(1), so the partition bound is O(log h/h). For these exponents
(B²/h)^5=o(1/h), since 5(β−a)>β, equivalently 5a<4β.
The finite number of partitions gives probability O(log h/h)
per row. Conditional on D, row draws are independent, and the
expected number of rows marking Q is O(B log h). Chernoff and
union over h^5 choices give a uniform maximum O(B log h).
Any larger class has no more full occurrences than one of its
five-element subsets. This result is independent of how classes
are chosen, even if adaptively from all four supports.

## Eager weak-class indexing plus high-factor routes

Consider any family of complete weak classes, allowing arbitrary
overlap, number, and adaptivity. A selected weak class C may be
processed on arbitrary rows which mark all its columns. To run
the shared class route, fully index each high edge (u,z) into
the bucket (u,C) for every class containing z. The cost of
materializing those records is Ω(B² Σ_C |C|), since every z
has Θ(B²) high predecessors. This includes routing through the
original Y bicliques, where each z belongs to Θ(B²) such
classes. Do not assume cells of this index are needed by all
rows; by definition this is only the eager preindex template.

Charge any row-class query once for every incoming A edge from
H1, as in the previously proved exact weak routing algorithm.
Assign processed marks to classes without repeats if necessary.
Classes of size at most four can cover at most four marks per
row-class query and d_A(x)=Θ(B) uniformly. Thus routing R small
class marks costs Ω(B R), even if the queries find no
compatible high neighbors. Classes of size at least five can
cover at most O(B log h Σ_{large C}|C|) marks altogether,
regardless of repetitions. It follows that any eager whole-class
scheme of cost O(m^(1+a−ε)) for fixed ε>0 can route only
o(h B³) marks: small queries cover o(m^(1+a)/B)=o(hB³);
the large class incidence bound gives o(hB³) even with the log.
This is stronger than failure of a disjoint partition or a few
partitions; it allows every possible simultaneous overlapping
class family as long as its index is materialized in this way.

The same graph satisfies the previous high-tile properties: for
all I⊆H1,J⊆H2, e(I,J)=O((B²/h)|I||J|+(|I|+|J|)log m)
and L(I)=Θ(N min(1,B|I|/h)), where L(I) is the number of
X rows incident to I. For the first, use independent HH
Bernoulli and exponential moment/union bound; for the second,
use binomial concentration across independent X draws, whose
mean is Ω(|I|B²) below |I|≤h/B and Ω(N) thereafter.
Thus leaving o(hB³) handled marks removes half the marks in
only o(h) high columns. The remaining columns each retain
Θ(B³) weak-support rows, and their incident high edges account
for m−o(m) of the high relation, interpreting m here as high-edge
count (which is Θ(total input edges)).

Now process only residual weak marks. A residual high edge
at a retained column still costs Θ(B²) under the individual
smaller-input-list rule. Independently computed high tiles
with only left-incident low row pruning have the same pricing
obstruction. For r=m^b,c=m^d a tile's row size exponent is
l=min(n,a+b). Its certified ordinary dense cost W(l,b,d)
is at least a+max(b,d) from dense dimensions, and at least
1+a−2β+b+d: when l=n this is 1-Lipschitz in b,d from
W(n,β,β)=1+a, and otherwise W≥l+d=a+b+d.
The first inequality pays m^a per discrepancy edge from the
uniform e(I,J) bound; the second pays m^a per density-based
edge after dividing by p=B²/h. These are costs of the upper
curve, not universal arithmetic lower bounds. The same conclusion holds even if provably all-empty residual
high edges are dropped for free. Before weak routing, every
(u,z) has Θ(B⁴/h) common rows with high probability by binomial
concentration conditional on the weak support: z has Θ(B³)
marked rows and the independent A draws mark u with probability
Θ(B/h) each. Also every (x,z) uses at most O(B³/h) distinct
eligible high middles u with both A[x,u] and HH[u,z] present.
Indeed condition on HH[z] of size Θ(B²): the B draws in a
given x hit that set with binomial mean Θ(B³/h), polynomially
large, so Chernoff plus union over Nh coordinates yields the
bound, and dedup does not increase it. All events are
simultaneous before any marks are removed. Removing o(hB³)
marks destroys at most o(hB³)·O(B³/h)=o(B⁶) high-supported
triples. Deleting all compatible rows of one actual high edge
destroys Ω(B⁴/h) triples, so at most o(hB²)=o(m) high edges
can become empty, no matter how the handled marks were chosen.

Consequently a universal sub-(1+a) guarantee cannot come solely
from this combination of eager complete weak classes,
left-pruned rectangular tiles charged with the current dense
curve, and smaller-input residual scans. Proof does not price
target-aware pruning, bilateral row intersections, lazily
memoized selective preindexing, class queries on incomplete
weak rows, or joint sparse contractions. In particular the
expected number of genuine weighted-monomial paths in the
random layered graph is Θ(B⁶)=m^(3a+o(1)), so a joint method
which enumerates only real rainbow witnesses could improve the
mixed term. The generic uncolored lister cannot simply do
that: spurious 4-cycles in the HH bipartite graph alone have
expectation Θ(B⁸).

Primary scopes: [Amanov–van den Berg–Zuiddam, Cor. 4.17](https://arxiv.org/html/2610.30054v1)
is the explicit ordinary dense curve; [WWWY Lemma 4.2](https://theory.stanford.edu/~virgi/fournodes.pdf)
is the original exact sparse scalar decomposition, and [Range Queries, §1.3](https://arxiv.org/pdf/2610.25467)
cites its scalar rate. [AKLS Theorem 1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2023.25)
is the output-sensitive **uncolored** lister; [Nakos–Ngo–Panayi, Nov 2026](https://arxiv.org/abs/2605.30564)
discusses symmetry/self-joins. No new fastest algorithm or
priority claim follows from the above.
