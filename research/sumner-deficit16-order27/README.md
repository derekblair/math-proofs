# The deficit-16 bridge at order 27 and host 51

Every oriented n-vertex tree with a leaf whose parent has at least n−16 incident arcs opposite to its leaf edge embeds in every tournament on 2n−3 vertices, for all n≥27. This packet supplies the last case, n=27, with [the prior n≥28 result](https://github.com/derekblair/math-proofs/blob/5f9a8d9f7def6d9060d034fa4cdc827dd66f0f03/research/sumner-deficit16-order28/README.md) covering every larger order. This is a restricted written/computer-assisted theorem, not unrestricted Sumner, end-to-end Lean, or a priority claim.

The exact target is 5,536,582,331 qualifying reversal classes, including 4,485,529,726 newly strict. The marked-word count is 4,485,531,429 minus 863 impossible incoming-slot words. Remove 244 words already in the higher cutoff and 596 strict duplicates, then add the 1,051,052,605 previously verified deficit-15 classes. The arithmetic is in `sumner-finite-bridge-inventories-through-gap-four.md`. We certify all valid normalized rooted words before those unrooted/reversal corrections. The marked p has eleven inward branches and one reserved outward singleton. The excess e inward plus t extra outward is fourteen.

## Incoming queue and structural substitutions

With the verified capacities 2b−2 at b=2,…,15, and U_1=1, the exact centered incoming queue fails only at the four shapes [13], [14], [2,14] and [15]. The latter three have at most two outward singletons. The first has an outgoing singleton plus two vertices forming two additional singleton branches or an order-two branch. These four shapes all have direct host-51 proofs in `sumner-deficit16-order27-high-inward.md`, which preserves the designated branch root and uses only already proved branch caps and independent few-leaf tables.

Structural substitution applies when there is an inward order-two branch or a Hamiltonian-unavoidable path of order b≥5, and q≤4 inward nonsingleton jobs. Collapse that branch to a singleton. For b=2 the predecessor is actual order 26 and deficit 15, and the proof certifies each valid normalized p-word at d=11. Its median certificates put p in the core. Any direct high-inward predecessor proof at a lone branch of order 11–14 after collapse is harmless: the original adds one order-two branch, and its remaining outgoing spend is at most three. At orders 11–13 that new centered queue passes the 501-profile check; order 14 with the extra order-two inbound branch is one of the separately proved high-inward shapes. For b≥5, verified predecessor cutoffs give n'=28−b and the same threshold at p. For b=5 use deficit 12 at order 23, for b=6 use deficit 11 at order 22, and for 7≤b≤13 use deficit 10 at orders 21 through 15. The degree-sum control makes any other vertex ineligible at those thresholds. If p itself has a tied sign at order 23, all branches form the balanced mixed star and give the same symmetric centered certificate. For b=14 at order 14 the predecessor has at most one extra unit after its eleven inward branches and reserve. It is either a mixed star or includes an order-two job of surplus zero, so the centered test passes. For b=15 the order-13 predecessor is the mixed star.

All the predecessor median cores include p and use a directed spine or a block of width at most eight. With q≤4, after collapse there are at least twelve minus q inward singletons, hence at least eight interchangeable such jobs. Some are exterior. Redesignate the collapsed job to one of them by permuting the leaves of p. Substitution by the order-sized branch preserves the surplus and increases the affected left prefix widths by exactly 2(b−1). Incoming paths of orders 3 and 4 are deliberately retained in the literal nonstructural search because the needed earlier thresholds at orders 25 and 24 are unavailable.

For q≥5, outward spend t≤9. All t≤7 pass the old exact directed/centered right test; combined with the ordinary incoming queue this suffices. At t=9 the only q≥5 case has five order-two branches. At t=8 it has six order-two branches, or four order-two branches and one order-three branch. Combine the 15 and 3 corresponding old failed outward forests with these actual incoming forests. Their total is 216 tail words, independent of the positive low-excess remainder. For e=2,…,6 the positive low-excess join uses 7,26,99,544,2770 incoming forests after excluding order two and Hamiltonian-unavoidable branches of order at least five. The exact outward failure factors remain 40,415,1,435,143,15,3. Every e=1 word has an inward order-two branch. The arithmetic gives 350,842 positive residues, in addition to the 216 tails.

For any outward directed arm with k selected vertices after p, the left remote job of order b at depth i satisfies b+i≤t. For e≥1 this gives t≤13 and hence (U_b−b)+ceil(i/2)≤11. Schedule those jobs first, leaving all original inward p-jobs (of total order 11+e) for later. For the right lane, the usual offset test 2P+2(U_b−b)−i≤2N_R suffices at width 2N_R−1+k. It is unchanged from the pinned predecessor, because the total host size is exactly obtained with left width 2N_L−1. Thus every direct outgoing success fits, independent of its incoming details.

## Zero inward excess

For the original conservative outward successes, the same margin proof as above works, except for the unique possible cost-overflow pair b=13,i=1. It forces the sole order-14 outward branch to consist of its attachment vertex receiving from p and from a branch of order 13. That shape has a direct proof in `sumner-last-three-remote-branch.md` by the last three vertices of a median order and the verified capacity 24. Therefore all baseline direct successes are covered at this order.

The remaining 2,340,535 conservative misses contain 2,019,975 multibranch words. Their prior direct passes descend to host 51: the multibranch maximum outward branch order is 13, so the same remote offset ≤22 leaves the eleven original p-inleaves enough room. For the archived exact width-five adaptive cases, branch order is at most ten, and an off-core remote left component has b≤9. Tightening its capacity to 2b−2 gives actual offset t≤18. At p the singleton offset t_p is nonnegative by median feedback. If m≥13 of the fifteen old p leaves lie exterior, then t−t_p≤18≤2m−8. The only remaining case with remote jobs is m=12. Exactly three p-inleaves are then in the five-position core, and the two other vertices are p and an outward branch root r. If p is not last, its immediate successor must be r, the sole vertex of the core to which it points. Thus t_p=d_p and the remote offset exceeds it by at most 15. If p is last, r cannot immediately precede it, so r has at most two earlier positions and t_p=2. The difference is at most 14. In both cases t−t_p≤2m−8. Sort remote jobs of equal offset before the p leaves, and let the prefix through the last p leaf be P*. Earlier remote prefixes have P≤P*−m and width requirement at most 2P*+t_p−9, so they fit even after reducing the left width by eight. Remove four exterior p leaves. Subsequent prefixes each lose eight width units. If there is no remote job the deletion is immediate. Central pattern and right width are unchanged. The remaining 1,730 exact multibranch literals in the pinned archive passed independently in host 51, using 63,911 literal comparisons. [Pinned multibranch roster](https://github.com/derekblair/math-proofs/blob/827a045ad8500535e1143ebb5ac22b790000d519/research/sumner-deficit16-all-zero-excess/TEXT/multi29/DESCENT.md)

The sole order-14 outward shape begins with 320,560 conservative misses. Re-run the weighted anchored median-block calculation with the left cost ceiling eleven. The strengthened capacities and chosen outward cores accept 219,681 of them, leaving 100,879 rooted words from 267 groups. The original weak right test is preserved so all additional successes are disjoint. The new ordinary path stage still has only the analytically handled remote shape exception. An adaptive core of h≤6 host positions selects k outward vertices beside p, with p first and h≤2k+1. Left width is 2N_L−1, right width 2N_R−1+(2k−h+1). The right test uses exact occupied/inactive central positions and the true central-neighbor offset. As the core may vary with the median pattern, the solver requires common k and N_R to fix the exterior widths. Every remote inward job is checked against the uniform cost cap eleven before admitting such a core, so it and the left p-units fit. Negative branches need only their order and leaf-profile counts in the grouped right scan. Exact expansion uses only hidden negative branch spend through order eight; group weights and canonical rooted words are verified.

## Reproduction

Run `bash replay.sh`. Pass `arithmetic`, `multi`, `low`, or `sole`
to replay a single lane. This package verifies its source and archive
hashes. It needs Node.js 24, GNU coreutils, Python 3 and a C++20 compiler
for the sole literal replay. The [independent high-inward packet](https://github.com/derekblair/math-proofs/blob/eb7a1473a3b722f5ec7cc661720218882c7bda55/research/sumner-deficit16-order27-high-inward/PROOF.md)
has a separate executable mask replay of the two sharp small caps.
The [structural and transfer audit](AUDIT.md) checks the joining
arguments. All residual checks use actual order-51 host budgets:
they do not shrink larger-host certificates by monotonicity.
The low lane regenerates the exact outward roster and uses 22
bounded slices for stable replay. The sole archive contains both
an independent native-mask reclassification and the grouped solver,
as well as the eight actual host-51 literal shards.

## Host-51 verification receipts

| Disjoint residual set | Signed rooted words | Exact accepted pattern/tree comparisons | Open |
| --- | ---: | ---: | ---: |
| Positive low excess, e=2 through 6 | 350,842 | 728,850 | 0 |
| Structural tails at e=5 and 6 | 216 | 432 | 0 |
| Zero excess, multiple outward branches | 1,730 | 63,911 | 0 |
| Zero excess, sole order-14 outward branch | 100,879 | 544,807 | 0 |
| **Total** | **453,667** | **1,338,000** | **0** |

For the first row, the counts by e are 282,905, 37,310, 14,157, 8,160 and 8,310. The accepted widths 3, 4 and 5 have multiplicities 338,299, 12,383 and 160 respectively. For the multi-branch row, widths 3 through 7 have multiplicities 72, 1,131, 83, 436 and 8. The sole row at widths 3 through 6 closes 44,996, 40,462, 15,191 and 222 words, using 534,063 comparisons and checking rooted roster hash `a11ee6e0`. All eight remaining words close at width seven in 10,744 further exact comparisons.

The positive and structural proofs independently passed the 22
bounded shards; [audit and replay notes](LOW/audit.md) explain their
exact join. The 267 sole-branch groups match the full independent
literal reclassification byte-for-byte. The multibranch source
reproduces the exact 1,730 pinned rows. The root audit also regenerated
the arithmetic and exact canonical count.

Together with the incoming, outward and structural proofs above, this closes the order-27 bridge. The exact current count is 5,536,582,331 reversal classes and, with the already verified larger orders, the deficit-16 threshold holds throughout n≥27. This is a written/computer-assisted bridge with explicit finite coverage. The associated PR's Lean checks cover counting lemmas. [Existing order-28 join](https://github.com/derekblair/math-proofs/pull/234)
