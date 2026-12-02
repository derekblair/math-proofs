# Tie-free consecutive two-thirds failure in a strict majority order

There is a finite poset whose strict majority relation on *every* pair is a total order, and three consecutive vertices \(x,z,y\) in that order with
\[
 \Pr(x<z)>2/3,\qquad \Pr(z<y)>2/3,\qquad
 1/2<\Pr(x<y)<2/3.
\]
Here probabilities use a uniform linear extension. Thus even a strict, transitive majority order does not make two-thirds preference transitive on consecutive triples. This is not a counterexample to the 1/3–2/3 conjecture or to the existence of an adjacent balanced pair. Without consecutivity [Fishburn's 1986 result](https://doi.org/10.1016/0095-8956(86)90027-4) was already stronger.

## A reusable tie-breaking construction

Let \(P\) be a finite poset on \(a\) old vertices. Suppose its strict majority classes form a total order, ties occur only within classes, and transposing any two vertices within a tied class is a poset automorphism. Choose positive integer labels \(h(u)\) distinct within each tied class and nondecreasing along the old partial order. Append a chain \(C\) of length \(L-a\) *after all of* \(P\). Take a second chain \(Q_1<\cdots<Q_m\), initially disjoint. Add the arrows \(u<Q_{b+h(u)}\) for each old vertex, where \(b\ge2\) and \(m\ge b+\max_u h(u)\). Take transitive closure.

Without the arrows the random extension is a uniformly random shuffle of two sequences of lengths \(L,m\). The first sequence is an independent uniform extension of \(P\) followed by \(C\); the second is \(Q\). Conditioning on the arrows gives uniform extensions of the constructed poset. An arrow can fail only if \(Q_{b+1}\) precedes the last old slot. This forces at least \(b+1\) marker symbols among the first \(a+b\) slots, so its probability is bounded by
\[
  e_L=\binom{a+b}{b+1}\left(\frac m L\right)^{b+1}.
\]
Conditioning changes the probability of any event by at most \(e_L\), as the unconditioned probability is a mixture of its two conditional probabilities. In particular all fixed strict inequalities and all old interclass comparisons survive for sufficiently large \(L\). All the old vertices are majority-before every marker, since an unconditioned marker precedes the last old slot with probability at most \(am/(L+m)\), by looking for a marker among the first \(a\) slots.

An old tied pair \(u,v\) with \(h(u)<h(v)\) is now strictly ordered, not just weakly biased. In any extension satisfying all arrows with \(v\) before \(u\), exchange the two labels. This keeps the old relations by the automorphism. It keeps both upper constraints because the original later vertex \(u\) already preceded the earlier marker, so both vertices can fit below that earlier marker. This is an injection into extensions with \(u\) before \(v\). It is not surjective: choose an old extension sorted by labels (possible because the labels are weakly order-preserving), inserting each marker after all old vertices with that marker or earlier and before the first old vertex with later marker. Put \(C\) last. This extension satisfies the arrows with the earlier marker strictly between \(u,v\); swapping creates an invalid arrow. Thus all labels within each old tied class are now strict-majority ordered.

The only remaining issue is ties across the long chain and the marker chain. If these ties are absent, their majority tournament is transitive: a directed triangle would include two vertices of the same chain, and cannot have both opposite majority comparisons against an ordered pair. All old vertices are majority-before both chains, so they remain together as the initial block. In particular any old consecutive block of singleton classes stays consecutive.

### Arbitrarily large admissible choices of the padding

For completeness this method works generally, not only for the explicit rank certificate below. Take any even fixed \(m\) large enough. Write \(F_j\) for the distribution function of the \(j\)-th of \(m\) independent uniform variables, and \(q_j\) for its median. The polynomial \(2F_j-1\) has integral coefficients and constant term \(-1\), so a rational median in lowest terms must have numerator 1. The reflection \(1-q_j\) is also a median (for index \(m+1-j\)), so if \(q_j\) were rational, the only possibility is \(q_j=1/2\). For even \(m\) the central binomial mass is strictly positive, and binomial upper tails at \(1/2\) jump strictly over \(1/2\) between the two central indices. Hence every \(q_j\) is irrational.

In the unconstrained shuffle, the chance \(Q_j\) precedes rank \(r\) of the long sequence is \(E[F_j(U_{(r)})]\), where \(U_{(r)}\) is the \(r\)-th of \(L\) uniforms, independent of the marker coordinates. Put \(u=r/(L+1)\). The exact beta moments \(E[U_{(r)}^k]=\prod_{i=0}^{k-1}(r+i)/(L+1+i)\), expanded for the fixed polynomial \(F_j\), give uniformly in \(r\)
\[
 E[F_j(U_{(r)})]
 = F_j(u)+\frac{u(1-u)}{2(L+1)}F_j''(u)+O_m(L^{-2}).
\]
Consequently near \((L+1)q_j\) the crossing rank is
\[
 (L+1)q_j-\frac{q_j(1-q_j)F_j''(q_j)}{2F_j'(q_j)}
       +O_m(1/L),
\]
with positive slope of order \(1/L\). The distance from this leading rank to the nearest integer can be kept above a fixed \(\delta>0\) simultaneously for all \(j\) along infinitely many \(L\): for each irrational \(q_j\) the individual fractional parts are equidistributed, and the union of the \(m\) exclusions has upper density at most \(2m\delta<1\). No joint equidistribution assumption is needed. Evaluating at the two nearest ranks bounds the distance of the unconstrained probability from \(1/2\) below by a positive constant times \(1/L\); monotonicity in rank handles the other ranks. The loss \(e_L=O(L^{-b-1})\) is smaller. This proves existence of infinitely many tie-free paddings and preserves any finite list of strict old comparison inequalities, however small their margins.

## An explicit finite poset

Use the [5,725-vertex seed](../balance-isolated-majority-triple/ISOLATED-MAJORITY-TRIPLE.md) with roots \(L_0,x,z,y,R_0\), root edges \(L_0<x,y<R_0\), and lower/upper leaf counts \((604,851),(0,6),(1399,1399),(6,0),(851,604)\). Its 13 classes are strictly ordered as recorded in the seed, with the three consecutive singleton classes \(x,z,y\). The exact seed replay recomputes all 78 interclass probabilities and checks their distance from \(1/2\) exceeds \(10^{-9}\). The two short and the long comparisons have margin greater than \(10^{-9}\) from their relevant bounds (the equality of the two short probabilities is by reflection).

Use \(L=2^{25}=33{,}554{,}432\), \(a=5725\), \(b=48\), and \(m=2848\). The padding chain has \(L-a=33{,}548{,}707\) vertices. Give each consecutive group listed below its indicated ranks \(h\), using any fixed indexing of identical leaves.

| Class | h values |
|:--|:--|
| \(L_0^-\) | 1 through 604 |
| \(L_0\) | 605 |
| \(L_0^+\) | 606 through 1456 |
| \(x\) | 606 |
| \(x^+\) | 607 through 612 |
| \(z^-\) | 1 through 1399 |
| \(z\) | 1400 |
| \(z^+\) | 1401 through 2799 |
| \(y^-\) | 1 through 6 |
| \(y\) | 7 |
| \(R_0^-\) | 1 through 851 |
| \(R_0\) | 852 |
| \(R_0^+\) | 853 through 1456 |

The labels are nondecreasing along old comparabilities. The total order is *not* imposed as a poset relation. There are \(33{,}557{,}280\) vertices in the constructed poset. The arithmetic gives \(e_L<10^{-24}\) and \(am/(L+m)<49/100\). This succinct description is an explicit finite example, not a proposal to enumerate 33 million vertices.

For all \(2848\) marker indices the replay checks two neighboring long-sequence ranks where the unconstrained probability of the marker preceding that rank lies on opposite sides of \(1/2\), both with margin greater than \(10^{-13}\). The first rank counts \(r=a+1\) as the start of the actual padding chain. The check uses
\[
 \Pr(Q_j<C_r)
   = \frac{\sum_{i\ge j}\binom{r+j-1}{i}\binom{L+m-r-j+1}{m-i}}
           {\binom{L+m}{m}},
\]
where \(C_r\) is shorthand for *long-sequence* rank \(r\), not padding index \(r\). Indeed the event occurs if and only if at least \(j\) of the first \(r+j-1\) symbols in the shuffle are markers. Monotonicity in \(r\), even after conditioning, leaves no unexamined comparison. Thus the 5,696 exact boundary inequalities give a strict majority comparison for all padding/marker pairs. The least certified margin from the fixed-point verification is above \(8.1\times10^{-13}\), far larger than the conditioning effect.

## Reproduction and proof scope

Run `bash verify-strict-majority.sh <new-output-directory>` (C++17, GMP and Python 3). The floating-point scout merely proposes ranks. Two independent arithmetic checks reject incorrect proposals: C++ directly sums exact large integer hypergeometric counts without truncation, and Python encloses the mode-relative signed sums with exact outward-rounded integer intervals. Both check 5,696 thresholds. The seed C++ checks all 78 interclass margins from its order-polytope recurrence. The measured SHA-256 of the rank list is `765f08b5babae1d7474b45d06c7be22a8e51e281dfdf33cc9d17cb649ee5bd6f`; correctness does not require trusting this digest or any floating-point result.

The standalone [Lean](StrictMajority.lean) checks the local swap and strict witness inequalities, the exact padding arithmetic, and representative boundary cases. In addition, `bash verify-kernel-ranks.sh ranks.txt <new-output-directory>` generates 45 kernel-checkable batches from the untrusted scout output, proves the list has exactly 2,848 columns, and links all 5,696 boundary inequalities in `StrictMajorityKernel.all_boundaries`. The linked check uses only `propext` and `Quot.sound`, no compiler-evaluation axiom. The projection argument, equidistribution theorem application, and full finite example are not end-to-end formalized. No priority claim or resolution of the original 1/3–2/3 conjecture is made.
