# Exact capping of the Fibonacci-poset obstruction

**Scope.** The general finite-poset 1/3–2/3 conjecture is open. This note gives an exact criterion for arbitrary finite end caps on a classical obstruction to local proofs, and a finite certificate that one small end cap followed by even a single Fibonacci block forces a balanced pair for *every* possible remainder. There is no claim of priority, nor of formalizing the general poset arguments in Lean.

## Port gluing

Use the ordinal sum of nonempty posets B_0,...,B_k. At each boundary omit just the comparison between a chosen maximal element of the preceding block and a chosen minimal element of the following block. The omitted pair cannot be recovered by transitivity: any intermediate element would have to contradict the maximality or minimality of its endpoint. No other comparison is lost, and the retained relation is transitive.

For each extension, the only possible cross-block inversions are the omitted port pairs. Each inverted pair must be consecutive in the extension: a third element in either block is forced outside its interval, and all other blocks are on one side. The inverted pairs cannot share a vertex, since two inversions sharing a vertex force a forbidden inversion across two boundaries. Swapping them back gives a unique concatenation of extensions of the individual blocks. Conversely any such concatenation with any chosen disjoint subset of eligible boundary swaps remains an extension. This is a bijection, not a weighting approximation.

At a block the transfer matrix with rows indexed by whether the entering boundary is swapped and columns by whether the exiting one is swapped is
\[
\begin{pmatrix}E&B\\ A&D\end{pmatrix}
\]
where E counts all extensions of that block, A starts at its incoming port, B ends at its outgoing port, and D does both using distinct ports. For a singleton internal block D=0 (the two swaps would share the singleton). Restricting any within-block comparison simply restricts the four counts. To count an inversion at one boundary fix its state to one. The two sides then act independently, and if their ratios of state-one to state-zero counts are u and v, its odds are uv.

## Fibonacci block and arbitrary boundary cap

Let T be the chain a<b and an isolated z, using a and b as entry and exit. Its three words are azb, abz, zab, and its matrix has entries 3,2,2,1 in row order. Its message map is f(t)=(2+t)/(3+2t). With incoming and outgoing messages q,t its reverse-comparison probabilities for z<a and b<z are, respectively,
\[
(1+t)/Z,\quad (1+q)/Z,\qquad Z=3+2q+2t+qt .
\]
Each is at most 2/5 for q,t in [0,1]. Thus the first is balanced iff (E-e)t >= 2e, and the second iff e >= (2E+e)t, where q=e/E is the proportion of cap A's extensions ending at the port. The cap-to-T cross reversal is balanced iff 2e f(t)>=E, because its reverse odds are q f(t)<=2/3. Within A the distribution is exactly its uniform extension measure with weight 1+f(t) on extensions ending at the port and weight 1 on the others. If C counts x<y in the cap, L counts x<y and ending at the port, that pair is balanced iff both inequalities
\[
(3C-E)+(3L-e)f(t)\ \ge0,\qquad (2E-3C)+(2e-3L)f(t)\ \ge0
\]
hold. After multiplying by 3+2t, both are affine in t. All four ways of witnessing balance (two comparisons in T, one across the boundary, and the pairs of A) are therefore exact unions of closed intervals.

**Small cap, arbitrary remainder.** Let A have between one and seven elements and an arbitrary maximal port. Graft A to T by deleting the single port comparison. One may then graft *any* nonempty finite poset R to T by deleting its single entry-port comparison, with no restriction on the order or width of R. One may also leave R empty. There is a balanced pair within A, within T, or across their shared boundary. The finite certificate is to cover [0,1] by the above intervals independently for every marked cap. This suffices because t is exactly the probability that the chosen entry port of R is first (t=0 without R).

The replay enumerates naturally labelled posets by adding each largest label with any ideal of the preceding poset as its strict predecessor set. Every finite poset admits such a labelling. A backward extension DP, a prefix DP, and the analogous DP for the cap minus its maximal mark yield E,e,C,L. It checks all maximal marks, all pairs, both signed inequalities, and exact rational interval union (including endpoints). Naturally labelled cap counts by size 1 to 7: 1, 2, 7, 40, 357, 4824, 96428. Marked cap counts: 1, 3, 13, 86, 860, 12775, 277251 (290,989 across 101,659 labelled caps). Every interval union covered [0,1]. JS uses only exactly representable integers for this finite census; no floating decision. An independent literal extension generator checked the swap model on 125 concatenations, including a singleton shared port and nontrivial caps: 978,538 extensions and 20,750 ordered-pair table entries. An independent audit enumerated all forward-relation masks, rejected nontransitive masks, enumerated the 16,606,966 literal cap extensions, and checked interior rational samples in 761,115 cells cut by the exact affine roots. All passed; coverage of each open cell implies coverage of its endpoints because the finite witness union is closed. This is a computer-assisted class result, not a Lean proof of the census.

## Exact stabilization for arbitrary caps on a long bridge

Let A and the oppositely rooted dual form arbitrary caps of a sequence T^m with m>=2. Internal T blocks have both messages in [3/5,2/3], and both incomparable reverse probabilities are strictly below 1/3: the two conditions 2q+qt>t and 2t+qt>q follow immediately on this box. A T–T cross reversal is also below 1/3 since its odds are at most 4/9. Thus only the two caps, their adjoining T blocks, and their two boundary comparisons can contain a balanced pair; all other cross-block pairs are comparable. At each end the adjoining T block has t in [3/5,2/3], hence its second comparison above is below 1/3 for any q<=1.

Let α=(√5−1)/2, the fixed point of f. Given a cap (A,port) with q=e/E, call it dangerous if
\[
 \alpha/(2+\alpha)<q<1/(2\alpha)
\]
and **all** cap pairs under weight 1+α on extensions ending at the port have balance strictly below 1/3. For each fixed pair of finite end caps, a sufficiently long bridge violates the conjecture iff both caps are dangerous (analyze the right cap dually). In particular the existence of *one* dangerous cap suffices for infinitely many counterexamples, by using its dual on the other end. The criterion is exact; the two cutoff values of q are irrational, so a rational q cannot sit on them. If a cap event's limiting comparison threshold is met with equality, its two integer coefficients vanish, hence it is tied at the exact threshold for every finite message too.

For an explicit onset, H=2 max(E_A,E_B) bounds the absolute coefficients of the univariate signed threshold tests before taking the limit: the first T pair uses the message f^{m−1}(q_opposite); the cap pair and boundary use f^m(q_opposite). For integers a,b bounded by H, either both vanish, or
\[
 |a+b\alpha| \ \ge\ {1\over 3H}
\]
by the nonzero integer norm a²−ab−b² and the conjugate β with |β|<2. Also f(x)−f(y)=(y−x)/[(3+2x)(3+2y)], so every iterate on [0,1] is within 9^{−j} of α. All nonzero limiting signs are attained for m≥2+ceil(log_9(3H²)). In particular the full finite-length question for any *fixed* pair of caps reduces to a finite exact computation plus the algebraic sign test; there is no approximation near 1/3.

## Verification and previous work

Lean 4.36.0 kernel-checked the two bulk inequalities (one by symmetry) and the f interval and odds inequalities. The first two bulk inequalities need propext/Quot.sound; the range lemma also uses Classical.choice, all standard; there is no sorry or native_decide. The general bijection, cap classification, and sign-separation proof are in this note, not end-to-end Lean.

The infinite Fibonacci poset and the contrast between its bulk and finite endpoints are classical: [Brightwell–Felsner–Trotter, §7](https://doi.org/10.1007/BF01110378) and [Aires–Chan–Pak–Panova, §1.3](https://arxiv.org/html/2609.30888v2). Neither the golden-ratio bulk nor its endpoint phenomenon is claimed here. Also compare [Chen's finite small-balance family](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i4p43), and the exact [public problem statement](https://lefttosolve.com/p/Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3). On Dec. 3, 2026, public scholarly and live Google searches used “Fibonacci poset balancing pairs boundary transfer matrix” and “‘Fibonacci poset’ ‘1/3’ Brightwell linear extensions”. No general arbitrary-cap classification was identified in those inspected sources; this is not a priority determination.

Replay: node fibonacci-cap-intervals.cjs (Node 22+). Independent audit: node fibonacci-cap-independent.cjs. Lean: lean FibonacciCaps.lean.
