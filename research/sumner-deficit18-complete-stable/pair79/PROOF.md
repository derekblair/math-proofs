# Stable deficit 18: outward branch-order profile [7,9] complete

This packet proves that the two-nonsingleton outward profile [7,9] is complete at host 2n−3 for every n≥35. In the normalized marking p has d=n−18 inward singleton leaves, its reserved outgoing singleton leaf, and outward-attached rooted branches of orders 7 and 9. This does not address other outward profiles or the whole stable cutoff.

## Exact roster

The [pinned leaf-refined predecessor](https://github.com/derekblair/math-proofs/blob/832657d632d271984a8c1284c8b97c147fb62fba/research/sumner-deficit18-stable-compressed-direct/PROOF.md) certifies all centered passes and all direct successes along a positive path from p. There are 2,058×44,947=92,500,926 rooted words of this branch partition including both arc signs; the sizes distinguish the two nontrivial branches. There are 58,205,400 centered passes, 16,475,122 further direct-arm passes, and 17,820,404 misses of that particular sufficient test.

Fix the near-root branch capacity types of orders 7 and 9. In the test of an arm beginning in one, the other branch contributes only a fixed right job with its order and surplus. Consequently, after a centered failure, true direct misses exactly form the product of the separately failed order-7 and order-9 branch rosters against their respective fixed opposing jobs. The compressed method expands each failed branch recursively into positive children with order, attached-leaf count, surplus and its own positive profile, retaining negative aggregate weight. Descending a selected positive child fixes all sibling jobs; all continuations fail exactly when every exposed choice fails. For a repeated profile of weight w and multiplicity k, there are binomial(w+k−1,k) unordered compatible choices. For each residual state the cumulative weight must equal the pinned noArm recursion. The result is 76,048 distinct full profile pairs of total weight 17,820,404, from 24 nonempty near-root type pairs.

Independent Python builds every signed rooted tree at orders ≤9 from sorted multisets of signed child words, checking the complete known recurrence counts. It follows every literal positive path using the independently coded deadline inequality, groups the failed words by the same information, and reconstructs the product. It compares the normalized, sorted weighted roster exactly, SHA-256:

    d8ed74422b66c4e604e8c189acbaab4b3ee810297ebe71c4de1e539a27edafc8

The canonical hash newline records are compact JSON [packed seven-profile, packed nine-profile, decimal string weight], with every nested list of positive children sorted by compact serialization, then full records sorted by code point. Coverage is of disjoint rooted words; the required marking is unique, since no vertex outside p has degree greater than 9 and p points outward along just three arcs. Its forward incoming multiplicity d is exactly the deficit-18 threshold and cannot meet prior threshold d+1. Opposite sign cannot qualify since d≥17. Thus the 17,820,404 new rooted words are exactly that many distinct strict reversal classes at every stable order.

## Actual host 67 and extension

At n=35, D=17 and the host has 67 vertices. Use the archived grouped search: choose a connected marked core from the visible positive profile and interchangeable ordinary p-inleaves; assign every off-core positive child to an exterior right job and every hidden negative forest at a selected node to a left job from its inferred mass and attached-leaf count. The grouping never uses hidden negative orientations. Before learning which local median orientation occurs, choose an actual width h and a common split (L,R) with L+h+R=67; the core injection and witness are allowed to vary after learning the pattern. For each interval pattern the search enforces injectivity and oriented core adjacency, and an independent deadline formulation rechecks the signed side allocations at the selected common split. The core shapes carry an invariant that their vertices and all exterior jobs sum to 35. Every compatible position used for a forest root is on the required side of its marked core parent because its available seats are restricted to actual in- or out-neighbors. The external seat functions, grounding of branch capacities, and accepted extension are the same as the [sole-branch predecessor archive](https://github.com/derekblair/math-proofs/pull/234). Negative mass per grouped vertex is at most eight here, since neither branch exceeds order nine; the profile-independent negative-cap control covers all masses through ten.

| Width | Groups | Rooted words |
|---|---:|---:|
| 3 | 4,347 | 61,865 |
| 4 | 66,128 | 16,805,334 |
| 5 | 5,292 | 892,048 |
| 6 | 265 | 58,295 |
| 7 | 16 | 2,862 |
| Total | 76,048 | 17,820,404 |

The exact grouped cover includes 413,278 model/deadline rechecks and no open profiles or literals. The replay confirms every admissible width3..7 median word independently by explicit optimum permutation enumeration (2,4,17,108,1343, respectively), and all 55 negative mass/leaf queue offsets by 522 exact negative type multiset allocations. No sampling or generic branch-capacity conjecture is used.

For n=35+k, retain h and R, and grow the left side by 2k. Exactly k further inward leaves at p enlarge one left job by k. Each left deadline grows by k (same median interval positions and known arcs, exterior size L+2k); its occupied prefix grows by at most k. Thus every checked receipt extends, without needing the same local pattern to recur.

## Reproduction

`group-replay.js` reads the exact sole16 archive (set `SOLE16_ARCHIVE` to its local path), SHA-256 d5010ba273b07d9e026fd9d8d8cc88e7ebc47379539bb107765996aa6ac2c207; read it from Node stdin without changing source. It validates member hashes and the immutable leaf-refined baseline pin, then imports the existing kernels without writing scratch files. Run `SOLE16_ARCHIVE=/path/to/sole16.tar.gz CHECK_DEPS=1 MAXH=7 node - < group-replay.js` and `python3 independent-roster.py`. Optional `MAXH=0` replays only the exact compressed roster. The main pass asserts all counts, roster hash, and zero opens. In inherited group width verifiers, model injection checks occur during search and deadlines are independently recomputed on the successful common split; no literal branch expansions are needed. This is exact computer-assisted evidence and a mathematical extension proof, not end-to-end Lean.
