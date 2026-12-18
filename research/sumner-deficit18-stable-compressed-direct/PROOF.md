# A compressed first proof for the stable deficit-18 family

For every tree order n≥35, at least **141,724,773,275** of **155,109,870,253** qualifying reversal classes embed into every tournament on 2n−3 vertices. The exact stable class count and the certified lower bound are separate. The threshold is a leaf parent with at least n−18 incident arcs opposite that leaf edge.

Normalize p to have d=n−18 incoming jobs and one reserved outgoing singleton. There are sixteen extra vertices. The unsigned orbit correction vanishes at n≥35: two qualifying marked vertices would have degree sum at least 2(n−17)>n. At the same center the reverse sign can be eligible only at order35 with all branches singleton, giving the already unique balanced mixed-star word. A higher cutoff marking at p would require at least d+1 in the given sign or at least d+1 out, neither of which exists. Another center meeting the higher cutoff is precluded by the same degree sum. The signed rooted Euler transform gives 125,848,620,453 new strict classes. Add the verified deficit-17 total of 29,261,249,800.

## Positive incoming excess

With verified capacities 2b−2 for b=2,…,15, cap31 for b16 and cap1 for b1, all 913 positive size partitions with largest branch at most sixteen pack into their exact D=d+e compatible seats. The exact sort-and-prefix arithmetic verifies this at d=17. Replace the whole inward forest by D leaves, apply the verified same-order deficit-17 theorem, then replace the D leaf images by the original incoming jobs. The left forest fills those same compatible seats.

The remaining lone order-17 inward branch consumes all sixteen extra vertices. Dross–Havet's few-leaf theorem gives at most 33 seats for at most six leaves. An oriented tree with at least fifteen leaves has at most two internal vertices. A star is handled by degree averaging, and for two internal vertices use their directed edge along a consecutive median block, with compatible outside widths 2N_L and 2N_R for the two collections of singleton jobs. This gives cap32. All these branches therefore fit with D≥33. Independently tracking the true unrooted leaf count within the signed rooted Euler transform, this closes 4,581,526,441 of the 17,873,508,798 rooted types in the lone branch row.

## Counting the successful direct outward arms

In the zero-inward sector there are 5,609,297,942 outward rooted forests. A right job of order b attached at depth i has offset 2(U_b−b)−i. In descending offset order, a completed prefix of volume P fits if 2P+offset≤2N_R. A negative piece of order b at depth i≥1 uses b+i≤16 and its ordinary left cost is at most fourteen. All such remote pieces fit before appending the n−18 ordinary inward leaves for n≥35. Thus every right pass certified below gives a full embedding for its normalized tree. The algorithm counts failed arm choices via smaller rooted branch types and exact multiset binomial coefficients, not graph sampling.

## Leaf-refined recurrence

The recurrence tracks attached-leaf counts and a leaf-dependent surplus without listing individual trees. A branch type records order, attached leaf count and certified surplus. Commit its positive children only as a multiset of these types. Count the negative forest by its total order, attached-leaf count and root child count capped at two. The full unrooted leaf count of the branch is its attached leaf count plus one precisely when the root has one child. This computes the needed capacity type without exposing any hidden negative shape. At immediate children, the right-side queue uses only order and surplus, so the same recursive product of exact no-arm child weights applies, now by type rather than by size. Memoize selected type, depth and the multiset of right order/offset pairs.

The tighter capacities use the verified path exceptions, the three-leaf n+1 bound from order five, Dross–Havet's few-leaf bound, and the verified uniform caps. For size16, the branches with at least fourteen leaves have at most two internal vertices and use cap30. All selections continue to satisfy the same left margin by the uniform caps. The source verifies every rooted branch inventory against the signed Euler recurrence. It examines 6,015 outer capacity profiles and uses 11,165 memo states. The order-16 catalogue needs only 20 capacity types and 22,036 weighted formulas for their immediate children. A separate literal exhaustive control reproduces 10 misses from all 14,830 forests at spend eight and 40 from all 70,678 at spend nine.

The pure-outward lane now certifies **271,071,067** centered words and **5,245,112,254** further directed-arm words. Only **93,114,621** raw words remain in this lane. Adding the same verified incoming rows proves at least **141,724,773,275** of the **155,109,870,253** qualifying reversal classes at each n≥35. The source is `leaf-refined.js` and the exact literal regression is `literal-control.js`. The larger residual is still the inward order-17 branch of leaf counts 7 through 14, with 13,291,982,357 raw rooted words.

### Independent cold audit

`independent-incoming.py` uses a separate bivariate generating product
to derive every exact attached-leaf inventory and the stable cutoff
totals (including verification of all 913 smaller partitions). For
the two-center 17-vertex inward branch bound, allocate separate
left/right intervals of twice the counts of incoming and outgoing
leaves around two consecutive vertices of a local median order.
Each center has at least the total left/right quota of its required
signed neighbors, accounting for the other center by rounding the
odd prefix. This permits greedy disjoint choices and uses 32 seats.

Run `sha256sum -c SOURCE.sha256`, then:
`node leaf-refined.js | diff - LEAF-REFINED.log`,
`node literal-control.js | diff - LITERAL-CONTROL.log`, and
`python3 -B independent-incoming.py | diff - INCOMING.log`.
The new degree-17 inward exceptions and residual 93,114,621 raw outward
words remain unresolved. No full deficit-18 proof or Lean verification.
