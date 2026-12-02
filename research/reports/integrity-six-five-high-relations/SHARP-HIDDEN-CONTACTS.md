# Sharp geometry of the hidden-comparison projection

For the hidden fibers defined in [the exact decomposition](ALL-HIDDEN-FIBERS-FIBONACCI.md), the contact lower bound improves from 1/25 to the sharp constant **1/13**, and the maximum degree of the projected graph is at most **2n−4** for n≥3. This uses actual rank positions, in addition to the previous description of each fiber's Boolean comparison law.

## Contiguous block layout

Choose the canonical point of a hidden fiber by setting all free coordinates of each run to its unoccupied (phase) value. For a singleton run use zero as its phase. Its fixed coordinates remain unchanged. At this point a single change of any free comparison yields another valid order, since one occupied site is legal on its independent-set path. Two permutations differing in just one comparison must swap adjacent labels: if a third label lies between them, reversing their comparison alone violates transitivity. Therefore every free pair is consecutive in the canonical **rank order**. A run of free reference pairs consequently forms one contiguous rank block of its reference labels, either in forward or reverse order; two disjoint runs form disjoint blocks of labels. The remaining individual labels are singleton blocks. Every order in the fiber is obtained by independent disjoint adjacent swaps inside these blocks. Thus neither block memberships nor their rank intervals change within a fiber.

## Every possible hidden adjacency has probability at least 1/13

Consider a hidden comparison that is accessible from the fiber. If its two labels lie in different blocks, their blocks must be neighbors, and each label must be exposed at its block's facing endpoint. There are at most two possible exposed labels on each side; being exposed is determined by the boundary swap bit of that block. In a Fibonacci free run the endpoint minority is at least 1/3; a singleton is exposed surely. The two blocks are independent, so the required boundary event has probability at least 1/9.

Inside a block, labels can move at most one rank from the canonical order. For canonical gap two, either the left endpoint moves right and the right endpoint does not move right, or the dual case; the cases are disjoint. Each inward move has probability ≥1/5, and conditional on it an additional free outside swap is unoccupied with probability ≥1/2, by deleting that swap from any independent set that contains it. Thus the contact fraction is at least 1/5. For canonical gap three the endpoints must both move inward. This is the event that two free swap sites of distance two, say i and i+2 on a run of r sites, are both occupied. The Fibonacci probability is exactly
```text
F_i F_(r−i−1) / F_(r+2).
```
It counts the leftover paths on either side of the two selected sites and their forbidden neighbors, with the same formula at empty left/right boundaries since F₁=F₂=1. Put a=i and b=r−i−1, so a,b≥1. The inequality F_(a+b+3)≤13 F_a F_b follows in each variable by the same Fibonacci recurrence on both sides, starting from the four base pairs a,b∈{1,2}. The largest base ratio is F₇/(F₂F₂)=13; equality is possible. Larger canonical gaps cannot meet. Root gaps within a monotone canonical block equal canonical gaps, so these cases cover all hidden in-block comparisons.

For a projected graph edge the accessible comparisons are precisely the legal swaps used to cross the edge; if the labels were comparable in the original poset, their hidden bit could not change at all. Therefore the fiber intersection across any edge has weight at least 1/13 from either side. The constant is sharp: in the six-label antichain, the all-forward hidden fiber has 13 orders; labels 1 and 4 in zero-based reference order can meet only by occupying the two inward swaps (sites 2 and 4 in one-based site order). That one order can swap the hidden pair, so the crossing fraction is 1/13.

## At most 2n−4 hidden neighbors

A block of size ℓ contributes at most a(ℓ)=(ℓ−2)_+ +(ℓ−3)_+ internal hidden adjacencies. At a boundary between blocks of sizes ℓ_i and ℓ_(i+1), at most b_i b_(i+1) label pairs can meet, with b_i=min(2,ℓ_i). This overcounts comparabilities and root pairs, which is safe. The internal and boundary bounds sum to at most 2n−4: indeed a(ℓ_i)+b_i² equals 2ℓ_i except that ℓ_i=1 or ℓ_i≥3 costs one. Also
```text
Σ_i b_i b_(i+1) =
Σ_i b_i² − (b_first²+b_last²)/2 − Σ_i (b_i−b_(i+1))²/2.
```
A single block of n≥3 already obeys the claim directly. With multiple blocks and both ends b=2, endpoint costs four. With only one end b=1, the endpoint cost 5/2 plus one singleton and at least one change costs ≥4. With both ends b=1, there are two singleton costs and endpoint cost one; either some b=2 incurs two changes or at least three singleton blocks are present for n≥3. Again the total cost is at least four.

The degree is sharp for every even n=2m≥8. In an antichain, divide the reference labels into consecutive domino blocks of two. Order these dominoes so neighboring domino indices never differ by one: for m=4 use 2,4,1,3, and for m≥5 use odds followed by evens. Fix all hidden comparisons to this order. Each domino's internal comparison is free. Each consecutive reference comparison joining two distinct dominoes is fixed by transitivity through a label in a third intervening domino, since those two reference-neighboring dominoes are non-neighboring in the chosen rank order. Thus the fiber has exactly the stated two-label blocks. All four pairs at each of the m−1 boundaries are hidden and can meet; each incomparable swap realizes a different projected neighbor. The count is 4(m−1)=2n−4.

## Verification and limitation

`replay-sharp-hidden-contacts.cjs` checks all 16,799 fibers through eight labels, all 46,232 order reconstructions from their canonical block patterns, all 127,246 directed contacts, and both named equality values. `PosetHiddenContact.fib_contact` in Lean encodes the sharp Fibonacci inequality alone; it does not formalize the graph and probability steps. This yields an optimal local geometric description. It does not show that the weighted projected measure, together with its frozen root bits, must contain a globally 1/3-balanced comparison.
