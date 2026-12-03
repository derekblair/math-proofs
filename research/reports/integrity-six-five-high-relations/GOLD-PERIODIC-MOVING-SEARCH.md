# A central Gold obstruction and faster exact moving-query search

2026-12-03. [Periodic single-comparison localization](PERIODIC-BALANCE-END-LOCALIZATION.md) relies on at most one tight Perron inequality. Here a specified Gold pattern can require the exact midpoint, but its feasible positions can still be found efficiently for fixed lengths.

## A marked pattern with no end-localized witness

Start with the five-element poset whose only strict relation is 0<1. Mark isolated vertex 2 as both the entry and exit port. Repeat N copies, all cross comparisons forward except the single bridge pair joining successive copies of 2. The incomparability graph is connected and has degree at most six. The period matrix (incoming/outgoing swap bits) is [[60,12],[12,0]]: the shared port can be first or last in 12 extensions each, but cannot be both.

In one copy ask whether 0 is before 3, then whether 2 is before 4. With normalized exterior ratios s,t, the four joint cells in 00,01,10,11 order are proportional to (10+4t,10+4s,20+8t,20+8s), by enumerating the local extensions with no port constraint, port first, port last, or both. Their Gold slacks T−2q−q_sibling are (30+8s+4t, 30+4s+8t, 4(s−t), 4(t−s)). The pattern works exactly when s=t.

At position k, with empty caps, s=f^k(0) and t=f^(N−1−k)(0), where f(x)=1/(5+x). The orbit is injective: two equal iterates cancel by injectivity of f and would make a positive iterate return to zero, impossible. Thus only the central copy passes when N is odd, and none passes when N is even. No fixed end radius can capture this specified pattern. Other witnesses exist: 3 and 4 are interchangeable, so comparing those labels gives an exact half split. This is not a counterexample to global Gold witness existence.

## Binary search on conditioned counts (concrete lengths)

For each fixed first query, let E be the total extension count and B≥E/2 the larger first branch. The lighter branch automatically satisfies Gold no matter how it is split. If C is the count of one answer to a proposed second comparison *within the larger branch*, its two Gold inequalities become

    2B−E ≤ C ≤ E−B.

This follows by applying Gold to leaf masses C and B−C with intermediate mass B. It includes singleton count intervals and gives an empty interval if B>2E/3. The choice of orientation of the second query only exchanges C with B−C. In a tie B=E/2 both branches automatically pass.

Split at the first marked copy and absorb its conditioned matrix into the exterior vector of each unmarked repeated subsegment. In a subsegment of L copies, fixing one second query type and phase gives

    C(k) = u T^k Q T^(L−1−k) v,  0≤k<L.

Bridge marks use a diagonal filter assigned consistently to a copy; missing endpoint bridges are separate finite cases. The already marked copy and fixed caps require only the fixed number of direct joint-count queries. A determined second query is a constant count and may be handled separately as a repetition of the first.

For primitive 2×2 T, divide by the same λ^(L−1) at all k. If μ≠0 is the second eigenvalue, restrict k to a parity. The divided sequence is A+D w^k+F w^(L−1−k), for w=|μ/λ| in (0,1); the product of the two second modes is constant. The sign of the difference from k to k+2, divided by w^k, is the sign of

    D(w²−1) + F(w^(-2)−1) w^(L−1−2k).

It is monotone in k or constant. Therefore the count sequence on each parity has at most two monotone pieces. Determine the directions from the first and last differences. If they have opposite signs, binary search for the reversal. Equal-to-zero differences are included with weak monotonicity, and if the two endpoint differences are zero every difference is zero. On each monotone piece binary search both ends of the closed count band. This returns the full set of feasible positions as up to two intervals on each parity, including exact equality and flat intervals. If μ=0, all deep counts are constant; separately test the endpoint copies. All evaluations are exact integer matrix products, with no eigenvalue approximations needed at search time.

Enumerate the O(N) nonforced first queries for a fixed template whose total number of copies is N. Each gives a bounded number of second-query types, repeated subsegments and finite direct cases. Total exact count probes O(N log(N+2)), rather than O(N²) full pairs. With cached repeated squaring, a probe uses O(log(N+2)) fixed-size integer matrix multiplications; this is a **count-probe** statement, not time polynomial in the binary encoding of N (counts themselves can have Θ(N) bits). Alternatively, a finite co-moving pattern's multiple slacks can be intersected as interval lists on each parity, with logarithmically many probes per slack and no guaranteed near-end witness.

## Checks and scope

Run node check-periodic-moving-gold.js. Exact replay checks 4,186 midpoint positions and 28 independently enumerated literal small posets. The finite search matches 16,200 count bands spanning 682,200 scanned positions, 50,400 conditioned ranges in heterogeneous two-period inputs, and 69,600 position-membership checks for the returned interval lists. Rank-one periods, both signs of the second eigenvalue, and singleton count targets are exercised. General proof written, not Lean-verified; no claim of priority or fixed-template decision for all unbounded coupled moving Gold queries. [Pęczarski's Gold definition](https://cdm.ucalgary.ca/article/view/62349).
