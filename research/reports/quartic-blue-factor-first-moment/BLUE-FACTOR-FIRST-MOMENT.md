# A sharp first-moment obstruction to the uniform-Hamilton approach

Fix a blue 2-factor on \(n\) labeled vertices. Draw a uniform red Hamilton cycle, and condition on the colored union having girth at least \(g\), where coincident edges count as 2-cycles. Suppose every blue component has length at least \(g\), there are no blue 4-cycles, and \(3\le g\le\sqrt{\log n}/4\). Let \(n_7\) be the number of vertices in blue 7-cycles and set
\[
 k=\frac{3n_7}{7}+\left\lfloor\frac{2(n-n_7)}5\right\rfloor,\qquad \theta=\frac{n_7}{n}.
\]
The expected number of size-\(k\), red-independent, closed-blue-dominating sets, after conditioning, is at least
\[
 \exp\!\left(n\left[(1-\theta)c_0+\theta c_7-o(1)\right]\right),
 \qquad
 c_0=\tfrac15\log(3^6/5^4)>0.03078,\quad
 c_7=\tfrac17\log(2\cdot4^8/7^6)>0.01543.
\]
The error is uniform in the component lengths and in this range of \(g\). In particular **for every target girth at least five**, with no further minimum permitted blue component length, this uniform red Hamilton model cannot refute closed domination via a vanishing first moment. The estimate does not bound the probability of any witness away from zero. It does not settle the [closed high-girth question](https://arxiv.org/html/2211.08105#S4), and does not concern open-neighborhood total domination.

The respective exponential constants are attained within this uniform model by all blue components of length 10 and 7, when the target girth permits those lengths. At girth four there is a real transition: all blue components can be 4-cycles, and one can give explicit simple triangle-free examples without any such witness, at **every order divisible by four and at least 12**.

## Supply of blue witnesses without a large minimum length

Let \(Z(l,k)=[x^{l-k}](1+x+x^2)^k\). This counts the selected-vertex gap sequences with \(k\) entries for a piece of length \(l\) whose first vertex is selected (each selected vertex is followed by 0, 1 or 2 zeros, including the last). For a whole blue cycle of length \(l\) the count is instead \(D(l,k)=l Z(l,k)/k\), by rooting at a selected vertex. Both interpretations guarantee closed domination, and rooted pieces concatenate with no compatibility loss.

Use genuine cyclic components of lengths \(3,5,6\) and 8 through 63 unchanged; set aside each 7-cycle. Partition any longer component into rooted pieces of length 64 and one final piece with length in \([64,127]\). For each type (length plus rooted/cyclic), group the pieces in sets of five. Write \(j=\lfloor2l/5\rfloor\), \(r=2l\bmod5\), and let \(C_l(k)\) be the appropriate rooted or cyclic count. In each group use \(j+1\) selections in \(r\) of the five pieces and \(j\) in the others, so the group has exactly \(2l\) selections. When \(r=0\) the upper choice is simply \(j\). The exact inequalities
\[
 \binom5r\, C_l(j)^{5-r} C_l(j+\mathbf{1}_{r>0})^r \ge 5^l
\]
hold in all 59 cyclic and 64 rooted length cases. The floor and ceiling counts are positive. Lean checks these inequalities by integer arithmetic using
\[
 Z(l,k)=\sum_{i\ge0}(-1)^i\binom{k}{i}\binom{l-1-3i}{k-1},
\]
with out-of-range binomial values zero. An independent replay uses both this identity and coefficient recurrence, including the three equality lengths \(5,10,15\) on the cyclic side.

There are at most four leftovers per type, so the total number of vertices in leftovers is bounded independently of \(n\). Choose floor or ceiling in those pieces to reach the required floor of two-fifths on the vertices outside 7-cycles; this is possible as these integer intervals realize every intermediate total. A 7-cycle has exactly 14 closed dominating three-sets, and we use three selections in every such cycle. Thus the number of candidates of size \(k\) is at least
\[
 5^{(n-n_7)/5-O(1)}14^{n_7/7}.
\]
The factor \(\binom5r\) in the grouped count matters for short cycles. Treating each length independently with the worst floor count would not give this uniform result.

For any fixed set \(S\) of size \(k\), the probability of independence on uniform red is
\[
 p(n,k)=\frac{n}{n-k}\frac{\binom{n-k}{k}}{\binom nk}.
\]
Indeed circular nonadjacent \(k\)-sets in red slot order number \(n\binom{n-k}{k}/(n-k)\), and all slot \(k\)-sets are equally likely. With \(p=k/n\), Stirling gives logarithmic rate \(R(p)=2(1-p)\log(1-p)-(1-2p)\log(1-2p)\). The second derivative is \(-2/((1-2p)(1-p))\), so the log rate is concave. Apply concavity between \(2/5\) and \(3/7\), then add the candidate count. Floors cost only \(o(n)\) here. The sign and order of the two endpoint rates follow by exact integer comparisons.

## Quantitative conditioning by girth

Fix a candidate \(S\) and condition red on independence of \(S\), whose two parts both have linear size. The law is invariant under every permutation preserving the two parts. Consider a prescribed mixed cycle of length \(\ell<g\), with \(r\) red edges forming \(c\) paths on \(r+c\) vertices; length two means one red and one blue copy of the same edge. For any red cycle drawn under this law, there are at most \((2n)^c\) positional embeddings of the \(c\) red paths before enforcing types. The number of type-compatible injections for their \(r+c\) given vertex labels is at least \((n/3)^{r+c}\) for all sufficiently large \(n\), uniformly, since \(r+c\le g\). Consequently its prescribed red edges occur with probability at most \(6^\ell n^{-r}\). After deleting the red edges from the cyclic pattern, the \(r\) remaining components are blue paths or isolated vertices. There are at most \((2n)^r\) label choices obeying blue adjacencies, and at most \(2^\ell\) color patterns. Pure short cycles are excluded by the hypotheses. Summing (with overcount allowed) bounds expected short cycles by \(24^g\). At least half of the red cycles in the conditioning family have at most \(2\cdot24^g\) short cycles. The same argument for unconditional uniform red omits types and gives at most that bound.

Here is a size-controlled repair preserving the planted set \(S\). At each step take a shortest colored short cycle of length \(\ell\), and select a red edge \(ab\) on it. Use a cyclic orientation of red and select a distant oriented red edge \(cd\), with its endpoints at old graph distance greater than \(2g\) from \(a,b\). The distance restriction eliminates only \(O(3^{2g})\) candidates. Switch from \(ab,cd\) to \(ac,bd\), reversing the middle red segment to keep a single Hamilton cycle. Since at most one of \(a,b\) is selected, preserving independence excludes at most \(k\) oriented choices, according to whether \(c\) or \(d\) must be unselected. Thus an eligible edge exists for large \(n\), including in the growing \(g\) range.

No new cycle of length at most \(\ell\) can use only one inserted edge, by separation. A new cycle using both requires retained paths \(a\leadsto b\) and \(c\leadsto d\). Each path would close an old cycle with the removed edge and therefore has length at least \(\ell-1\). The new length is at least \(2\ell>\ell\). The selected shortest short cycle disappears. At most \(2\cdot4^g\) longer short cycles can be created by either inserted edge, by counting short paths from its endpoints. Give a length-\(\ell\) short cycle potential \((4^{g+1})^{g-1-\ell}\). This nonnegative integer potential decreases each move. The number of moves is bounded by
\[
 T=2\cdot24^g\,4^{g(g+1)}\le n^{1/4}
\]
for sufficiently large \(n\) in the stated \(g\) range, since \(\log(4)/16<1/4\). A deterministic repair map has at most \((1+2n^2)^{T+1}\) preimages per output, because one reverse switch is specified by two edges and an orientation choice. Hence
\[
 \Pr(\text{girth}\ge g\mid S\text{ independent})\ge \exp(-o(n))
\]
uniformly. The unconditional version holds as well, by not imposing the type restriction. In the conditional expectation, sum the joint probabilities over all candidate \(S\) and upper-bound the common conditioning denominator by 1. This proves the lower bound. Conversely, for all 10-cycles at density \(2/5\) there are exactly 25 choices per cycle (every witness must attain the per-cycle minimum); for all 7-cycles at density \(3/7\) there are exactly 14. Divide the unconditioned expectation by the unconditional girth probability, which is \(\exp(-o(n))\) or larger, to get the matching upper rates in these examples.

## Exact triangle-free obstructions at the excluded length four

If every blue component is a 4-cycle and \(n\) is divisible by four, there is also a negative conditional first-moment bound for the uniform red model at target girth four. Every witness must have size exactly \(n/2\): each blue cycle requires at least two selections and red allows at most \(n/2\). There are \(6^{n/4}\) such blue candidates and a fixed one is independent on uniform red with probability \(2/\binom{n}{n/2}\), since only the two red parity classes are independent at that size. The unconditional short-cycle repair above applies with \(g=4\) to this blue factor too, and bounds the probability of the conditioning event below by \(\exp(-o(n))\). Dividing by this probability preserves the negative upper exponent \(\tfrac14\log 6-\log2<0\). Thus the conditional uniform model in this case has no witness with probability tending to one. The following explicit examples do not need the random model.

Use consecutive blue 4-cycles on each list of four vertices. These red cyclic orders give three explicit triangle-free, simple quartic base graphs:
\[
\begin{array}{c|l}
12&0,7,2,5,9,3,11,6,1,10,4,8\\
16&0,8,2,13,10,15,5,11,7,3,12,9,1,6,14,4\\
20&0,11,12,7,3,16,1,9,6,19,10,2,8,15,5,18,13,4,17,14.
\end{array}
\]
Each has three of its red-even vertices in the first blue 4-cycle; the complementary parity class has only one. Each blue component needs at least two selected vertices, whereas a red Hamilton cycle has independence number \(n/2\) and its only independent sets of that size are the two red parity classes. Thus neither parity class works. For a larger graph concatenate any desired copies of the three red cyclic orders into a single red cycle, retaining each blue factor. Internal edges are only deleted; the new cross-block edges form a matching and cannot make a triangle (an exit from a block needs another crossing to return, and a triangle with at least two cross edges would have incident cross edges). Each block has even size, so existing parity imbalances are retained. Every multiple of four of order at least 12 is a sum of 12, 16 and 20. These examples have exact girth four because they retain all blue 4-cycles. They do not say that any higher girth permits a counterexample, and all of them have a visible Hamilton cycle.

## Verification

The Lean certificate verifies all 123 grouped length inequalities, the endpoint rate signs and the three triangle-free base checks, and exhausts all 4,096 subsets of the order-12 fixture. The portable replay independently uses coefficient recurrence and inclusion-exclusion and checks the same finite graph predicates. The random-model argument, quantitative repair and infinite graph construction are given as written proofs, not end-to-end Lean. No priority or resolution of the general closed-domination or Sheehan conjecture is claimed.
