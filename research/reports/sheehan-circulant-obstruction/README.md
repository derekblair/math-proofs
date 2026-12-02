# Cycle squares: exact directed Hamilton counts and 4-vertex-connected forward obstructions

**Theorem.** For n≥5, let D_n have vertex set Z/nZ and directed steps +1, +2 and −2. Counting directed Hamilton cycles up to cyclic rotation, its exact number is
\[
 1+(n+2)\mathbf{1}_{n\text{ odd}}+3\mathbf{1}_{3\mid n}.
\]
In particular, for every even n not divisible by three, n≥8, the square of the n-cycle is a simple 4-regular, 4-vertex-connected graph whose mixed orientation (the cycle oriented forward, both directions allowed on the complement) has exactly one directed Hamilton cycle. The undirected graph has at least 2^floor(n/3) Hamilton cycles. This strengthens the earlier [4-edge-connected forward obstruction](../sheehan-forward-obstruction/README.md). It does not refute Sheehan's conjecture.

## Local conservation law

For a putative directed Hamilton cycle let a_i,b_i,c_i be its binary choices of steps +1,+2,−2 at residue i, periodically extended to all integers. Its indegree and outdegree constraints are
\[
 a_i+b_i+c_i=1,\qquad a_{i-1}+b_{i-2}+c_{i+2}=1.
\]
Subtract the appropriate outdegree equality to obtain that
\[
 K=a_i+c_i+c_{i+1}+c_{i+2}+c_{i+3}
\]
is independent of i. Since a_i+c_i≤1, K is an integer in 0 through 4. A Hamilton cycle of length at least five has no 2-cycle, so b_i and c_(i+2) cannot both be one. Writing A,B,C for the counts of the three choices, summing the invariant gives nK=A+4C, while A+B+C=n. The total signed displacement is therefore A+2B−2C=(2−K)n.

* **K=0 or 4.** Respectively every step is +2 or −2. The result traverses all residues exactly when n is odd, giving two cycles then and none when n is even.
* **K=1.** A negative-two step at i would force both a_(i−2) and c_(i−2) to vanish by the flux equality at i−2. This means b_(i−2)=1, a forbidden 2-cycle. So every step is +1.
* **K=3.** A +2 step at i would force c_(i+1)=c_(i+2)=c_(i+3)=1, again giving a 2-cycle. Thus b is zero and each three-term window of a has exactly one one. This repeats with period three, impossible unless 3 divides n. When 3 divides n, each of the three phases gives one Hamilton cycle: from a residue with step +1, three steps visit offsets +1 and −1 and then move to offset −3; iteration visits every three-residue block in its phase.

[CirculantFlux.lean](CirculantFlux.lean) checks the flux identity and the local rules for K=1 and K=3.

## Zero winding gives an odd interval

For **K=2** the total signed displacement is zero. Lift the cycle to the integer line by taking the indicated signed step each time. Its first n positions are distinct (their residues are distinct) and it returns to the starting integer. Any finite simple directed cycle of length at least three on the line with these available steps has the following shape, translated to have minimum 0:
\[
 0,1,3,\ldots,2k-1,2k,2k-2,\ldots,2,0 \quad(k\ge1).
\]

To prove this, the only possible predecessor of 0 is 2, and the successor of 0 must be 1 to avoid the 2-cycle on {0,2}. Inductively the current largest odd label x has been reached by the ascending odd path from 1, and x+1 lies on the even path descending to 0. The step x→x−2 cannot be used: for x=1 the target is outside the interval, and otherwise it already has its predecessor on the ascending path (0 when the target is 1). Thus x either goes to x+1, closing the entire cycle of the displayed form, or goes to x+2. In the latter case, the predecessor of x+1 cannot be x and cannot be x−1, whose edge is already fixed. It must be x+3. This extends both paths simultaneously. Finiteness forces eventual closure; no other vertices can belong to the same cycle after closure. The local extension implication is also checked in Lean.

Consequently zero winding supplies no Hamilton cycle for even n. For odd n, each choice of the minimum label modulo n gives exactly one of these cycles by projecting the corresponding interval of n consecutive integers. Different minima give different cycles: for a fixed directed cycle the signed steps are uniquely determined by its arcs, and any lift is the same cycle on the line up to an overall translation by a multiple of n or a change of starting point. This gives exactly n cycles for odd n and completes the count.

## Connectivity, many undirected cycles, and minimum obstruction size

In the undirected cycle square, deleting at most three vertices produces at most one gap of two or more consecutive deletions around the circle. Gaps of single deletions are bridged by the square edges, so the remaining vertices are connected even if the single longer gap has no direct bridge. Deleting the four neighbors of any vertex isolates it for n≥6, giving vertex connectivity exactly four. The complement of the designated cycle is the two parity cycles when n is even. Swapping the last two vertices in any independent selection of consecutive disjoint three-vertex blocks gives a Hamilton cycle using only distance-one or distance-two edges. The choices give distinct edge sets: all can be oriented from vertex 0 with next vertex 1 or 2, while their reverse traversals start at one of the last two vertices. This supplies at least 2^floor(n/3) undirected Hamilton cycles.

Eight vertices are smallest for a forward-only obstruction of this kind in any simple 4-regular Hamiltonian graph with designated cycle. On five vertices the complementary 2-factor is itself Hamiltonian. On six or seven vertices this also suffices when the complement is connected. Otherwise the only possible partitions are 3+3 and 3+4, respectively. On six vertices its two independent triples in the designated cycle are the two parity classes, and the formula above gives alternatives. On seven vertices the independent triple has cyclic gaps 2,2,3, so up to relabeling it is {0,2,4}. The other four vertices must have complementary cycle 5–1–6–3–5, since 5 and 6 are consecutive on the designated cycle and cannot be joined in the complement. The directed cyclic order 0,1,2,4,5,3,6 is then a second forward-compatible cycle.

Run [verify.sh](verify.sh) from the pinned Lean project. Independent Python path DP counts all directed cycles for each n from 5 through 21, verifies all constructed cycles through n=100, checks 56 triple deletions in the eight-vertex square, and verifies the minimality witness at n=7. The general combinatorial proof and the graph-connectivity argument are written rather than formalized end to end. [Morris's work on circulant Hamiltonicity](https://deductivepress.ca/dmorris/papers/NonHamDeg3.pdf) provides related context. No first-publication claim is made.
