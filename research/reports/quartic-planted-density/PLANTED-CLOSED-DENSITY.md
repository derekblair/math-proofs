# A nonvacuous density gap for closed domination by a second Hamilton cycle

For each fixed integer \(g\ge3\) and every sufficiently large \(n\) divisible by eight, there are edge-disjoint red and blue Hamilton cycles on \(n\) vertices whose union has girth at least \(g\), and whose minimum size \(m\) of a red-independent, closed-blue-dominating set satisfies
\[
                 \frac{17}{50}n < m \le \frac38 n.
\]
Thus the gap above \(n/3\) is at least \(n/150\) while the minimization is guaranteed feasible. This does **not** prove or disprove the high-girth existence question of [Haxell, Seamone and Verstraëte, Independent dominating sets and hamiltonian cycles](https://mathweb.ucsd.edu/~jverstra/PAPERS/independent-final.pdf), §2.4. In particular, the larger exclusion interval in the preceding unplanted estimate does not by itself guarantee a feasible graph, whereas this one does.

## Planted witness and competitor overlap

Blue is the cyclic order of the integers modulo \(n\). Let \(S\) consist of residues \(0,3,6\pmod8\); its gaps are \(3,3,2\). The red order has the fixed type word \(01010100\) repeated, where type 1 means membership of \(S\). Independently place the two populations in their respective slots by uniformly random bijections. This always gives a Hamilton red order in which \(S\) is independent.

Let \(T\) be any closed-blue dominator of size \(k\), and put \(a=k/n\), \(d=3a-1\). Every cyclic gap is 1, 2 or 3, so \(d\ge0\). There are at most \(dn\) gaps of size less than 3. Cutting after these gaps breaks the cyclic sequence of selected vertices into at most \(dn\) strings at step 3, when there is at least one such gap. Each eight consecutive steps along a string sees all eight residues and contains exactly three vertices of \(S\). A leftover of length \(l\le7\) with \(w\) selected residues has \(\max(0,l-5)\le w\le\min(l,3)\), so its absolute discrepancy from \(3l/8\) is at most \(15/8\). If no gap is deficient, then \(3\mid n\) as well as \(8\mid n\) and overlap is exactly \(3k/8\). Thus in all cases
\[
 \left||S\cap T|-\frac{3k}{8}\right|\le \frac{15}{8}dn.
\]
For the fractions \(p=|T\setminus S|/(5n/8)\) and \(q=|T\cap S|/(3n/8)\), write \(p=a-3z/5\), \(q=a+z\). The bound gives \(|z|\le5d\).

## Union bound with an exact finite certificate

The red slots marked by membership in \(T\) have the law of independent Bernoulli variables of means \(p,q\) by type, conditioned on their two exact population totals. Each conditioning total is a binomial mode at its integer mean, hence their joint probability is at least \((n+1)^{-2}\). Write \(F(p,q)\) for the product-law probability of no internally adjacent occupied pair in the eight-slot path \(01010100\). The factorization across the disjoint eight-slot blocks deliberately ignores the red edges between them. If all but at most a fixed \(J\) blocks lack an internally adjacent pair, the unconditioned probability is at most \((J+1)(n+1)^J c^{n/8-J}\) for any bound \(F(p,q)\le c<1\), by choosing the exceptional blocks and ignoring their contents. Accounting for conditioning multiplies this by at most \((n+1)^2\).

For any coordinate, increasing its Bernoulli mean can only decrease the probability of the decreasing event defining \(F\). Use these two regimes:

* \(1/3\le a\le339/1000\): \(|z|\le85/1000\). The lower endpoints for \(p,q\) on a grid cell \([t/1000,(t+10)/1000]\) are \((5000-9(t+10))/15000\) and \((5000+15t)/15000\). There are 17 cells; \(F\le11/20\).
* \(339/1000\le a\le17/50\): \(|z|\le100/1000\). The same grid uses base 5085 instead of 5000, i.e. the lower density \(339/1000\). There are 20 cells; \(F\le67/125\).

All 37 inequalities above are checked by integer arithmetic in Lean, without axioms. Starting with \((A,B)=(1,0)\), a slot of probability numerator \(r\) replaces the weights for final unoccupied and occupied by \(((A+B)(15000-r),Ar)\). Sum the two weights at the end and divide by \(15000^8\). The independent Python verifier instead enumerates the 256 bit strings.

For any \(k\), the number of blue dominating sets of that size is \((n/k)[x^{3k-n}](1+x+x^2)^k\): count rooted gap sequences by their gap deficits. Evaluating the nonnegative polynomial at \(x=1/16\) bounds this by \((n/k)(273/256)^k 16^{3k-n}\). The two rounded endpoint inequalities needed to make the union bounds exponentially decreasing are
\[
 (11/20)^{1000}(273/256)^{2712}16^{136}<1,
 \qquad
 (67/125)^{1000}(273/256)^{2720}16^{160}<1 .
\]
These are exactly the respective exponential rates raised to 8000, evaluated at the upper endpoint of each interval. Lean proves both strict integer inequalities by kernel reduction, with no axioms. Consequently, for each fixed \(J\), with probability tending to one every blue dominating set of size at most \(17n/50\) has an internally adjacent occupied pair in more than \(J\) of the original red blocks.

## High-girth repair without losing the guarantee

Temporarily retain a red and a blue copy of a shared edge and count it as a mixed 2-cycle. Expected counts of all cycles of lengths 2 through \(g-1\) are bounded in \(n\). To see this for one mixed color sequence with \(r\) red edges, choose placements of its blue runs and isolated vertices in \(O_g(n^r)\) ways, since deleting the \(r\) red edges leaves exactly \(r\) components. The specified red edges form \(c\) disjoint paths with a total of \(r+c\) vertices. Their slots can be chosen in at most \((2n)^c\) ways, while the probability for any fixed type-compatible distinct slots is the reciprocal of the product of the type-population falling factorials. It is \(O_g(n^{-r-c})\). A wholly red or wholly blue short cycle is impossible; the same bound for a duplicated edge uses \(r=c=1\). Markov's inequality gives a positive probability of at most a constant initial number of short cycles.

Here is the repair, including the case of a new cycle whose local path passes through the vertex being switched. Choose a shortest remaining short cycle, of length \(\ell\), and a vertex \(x\) on it with one red and one blue incidence. Find a vertex \(y\) of the same type, at old graph distance greater than \(2g\) from \(x\) and on no current short cycle. Swap their positions in the **red** order. This changes only the four incident red edges; the old red neighbors of \(x\) now join \(y\), and conversely. Regard the new edges as crossing between the two old neighborhoods. In a new cycle of length at most \(\ell\), the old-edge segments cannot run between the neighborhoods by the distance bound.

On the \(y\) side the endpoints of crossing edges are \(y,y\) and its two old red neighbors. A local segment joining \(y\) to a neighbor or joining its two neighbors would make an old short cycle through \(y\), by adding back one or two old red edges. A four-crossing simple cycle would have to use both incidences at \(y\) together and link its two neighbors by an old local segment, so is also impossible. The only possible new cycle of length at most \(\ell\) uses the two crossing edges at \(y\), plus an old path between the two old red neighbors of \(x\). If that path passes through \(x\), adding an old red branch gives an old cycle of length strictly less than \(\ell\), a contradiction. Otherwise substituting \(x\) for \(y\) gives an injectively associated old short cycle of the same length containing both red incidences at \(x\). The selected mixed cycle at \(x\) is removed and cannot be such an image. This proves that there is no shorter new cycle and that the count at length \(\ell\) strictly decreases. It does **not** require counts of longer short cycles to decrease: each swap can create only \(O_g(1)\) of them incident to the four new edges.

Inducting over lengths 2 through \(g-1\) bounds the total number of swaps by a constant \(R_g\) whenever the initial short count is bounded. The number of ineligible remote vertices is bounded throughout (the two type populations both grow linearly). All swaps preserve the red type word, the blue order, and feasibility of \(S\). At most \(4R_g\) of the original red edges can have been removed, so a set independent after repair had at most \(4R_g\) bad original blocks. Select an initial draw with bounded short count and the union-bound guarantee for \(J=4R_g\); their intersection has positive probability for all sufficiently large \(n\) divisible by eight. Repair yields the asserted simple high-girth graph with no feasible set of size at most \(17n/50\).

## Reproduction and scope

The fixture file gives both displayed Hamilton cycles (blue is the natural cyclic order) for \((n,g)=(120,4),(192,5),(240,6)\). The independent replay checks the minimum-girth threshold by deleting each edge in turn and performing bounded breadth-first search. It checks the planted feasible set and rejects all 3, 141315, and 272003 blue dominators at or below \(17n/50\), respectively. It does not determine the exact minimum in these graphs. The Lean file checks the endpoint weights, integer exponential rates and discrepancy bound, **not** the graph switching or probability proof; the latter are given above. There is no novelty or original-conjecture resolution claim.
