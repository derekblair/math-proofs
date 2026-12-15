# A linear lower bound on the blue support of every Hamilton alternate

For every n divisible by four with n≥12, here is an explicit simple bipartite quartic with a planted Hamilton cycle H and n/4 disjoint blue 4-cycles in its complement, such that the **minimum number of blue edges in a second Hamilton cycle is exactly n/4−1**. In particular, no proof of Sheehan can assume that an alternate always has o(n) support, including when the blue factor consists entirely of squares. The [endpoint-star kernel](ENDPOINT-STAR-MARKED-KERNELS.md) compresses a specified support, but this family rules out making that kernel sublinear by bounding the support universally. The result is not a counterexample to Sheehan; there is an explicit alternate attaining equality.

## Graph and alternating winding

Write n=2m, m even and ≥6. Indices below are modulo m, with vertices L_i and R_i. The red rim contains L_i R_i and L_i R_(i+1) for each i, and traverses ⋯,R_i,L_i,R_(i+1),L_(i+1),⋯. Its complement consists of disjoint K_(2,2) on left pairs (L_(2a),L_(2a+1)) and right pairs (R_(2a−2),R_(2a−1)); equivalently, the blue edge L_i R_(i−d) has d∈{1,2} for even i and d∈{2,3} for odd i. For m≥6 the four incident edges are distinct.

Given another spanning 2-factor J, let B be its blue edges and R=H−J its removed red edges, with equal size k. At each vertex their degrees agree. Orient the blue B edges L→R and the removed red R edges R→L. The resulting Eulerian digraph decomposes into directed circuits. Each step L_i→R_(i−d)→L_(i−d−e) moves strictly backward by d+e between 1 and 4, where e∈{0,1} is the removed red edge phase. Thus each directed circuit winds backward at least once, spending a total displacement at least m. In particular every nonempty balanced switch has k≥m/4. If k<m/2, the total displacement is <2m, so there is exactly one circuit, winding once. Its left indices are distinct by strict backward motion before a full wrap, and the same holds for the right indices (successive R indices differ by the current red decrement plus the next positive blue decrement). Thus both switch supports are matchings.

## Why a short Hamilton switch allows at most one forward red cut

For this sole backward circuit, list the selected left indices in increasing cyclic order. Number the cuts by a∈Z/k, let A_a be the selected left endpoint and C_a its matched *removed red* right endpoint. Let e_a=0 for removed L_i R_i (right endpoint before left on the rim) and e_a=1 for removed L_i R_(i+1) (right after left). The blue switch matches A_a with C_(a−1), since its backward circuit visits consecutive selected left indices in reverse cyclic order.

Contract each blue switch edge to its label a (the pair A_a,C_(a−1)), and contract the uncut red rim paths between consecutive removed edges to single graph edges. The resulting graph is 2-regular as a multigraph, including loops when a red path closes via one blue edge. The red path from after cut a−1 to before cut a connects the following labels:
```
(e_(a−1), e_a)   label edge
     00          (a−1, a+1)
     01          (a−1, a)
     10          (a, a+1)
     11          (a, a)
```
In circular label order, no edge crosses a boundary between a and a+1 marked by e_a=1: the listed arcs of length ≤2 only cross zero-marked boundaries. Two or more such boundaries disconnect the graph. Thus Hamiltonicity forces at most one forward cut. With exactly one, the quotient is connected: renumber the forward flag as k−1, so the interior contains the two paths in steps of two on even and on odd labels, joined by (0,1) and (k−2,k−1). For k=2 these are two parallel edges. These contractions preserve connectivity of the original 2-factor.

## Sharp bound and explicit equality

For the step from a left vertex of parity b to its preceding selected left vertex of parity a, a removed red phase e=0 gives decrement ≤2+b−a: the maxima are 2 at equal parity, 3 from odd to even, and 1 from even to odd. Phase e=1 increases these bounds by at most two. This is verified directly from the displayed blue possibilities, which are determined by the departing parity b. The parity terms telescope around the circuit. With at most one forward cut the total displacement satisfies m≤2k+2. If k≥m/2 this lower bound on k is automatic. It follows for every Hamilton alternate that k≥m/2−1.

For equality take every odd left index except 3 as a cut, use red phase 1 at index 1 and phase 0 everywhere else, and add the blue matching to the right endpoints of the respective previous cuts. In increasing cyclic order all cut gaps are 2 except the gap from 1 to 5, which is 4. Thus their blue displacements are 2 or, at that exceptional gap (with previous red phase 1), 3, both allowed at odd indices. The sole forward cut makes the quotient connected, proving the upper bound.

As a separate obstruction to choosing a minimum balanced support, when 4 divides m and m≥8, take cut indices i≡1 mod 4, all in phase 1, with blue displacement 3. This realizes k=m/4, the minimum for a nonempty balanced switch. Every switch at that minimum, not just this witness, has winding one and must use only maximum decrement 4. It therefore has only forward cuts, so is not Hamiltonian (its quotient consists of loops). The explicit minimum switch gives m/4 disjoint 8-cycles: each retained red path between these equally spaced cuts closes via the blue edge. This distinguishes a minimum feasible support for a 2-factor from one for a Hamilton cycle.

## Scope and replay

For related approaches to a second Hamilton cycle in bipartite graphs, see [Björklund et al., ICALP 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.26) for the Pfaffian setting. The claim here is a specific edge-distance obstruction, not an algorithmic hardness claim or a priority assertion. `node replay-linear-hamilton-support.cjs` checks explicit Hamilton witnesses for 298 sizes, 149 disconnected minimum balanced switches, exhaustive small literal walks (101,312 oriented closures), and 67,056 winding-one switches against literal connectivity and the cut quotient. The general theorem is proved above, not formalized in Lean.
