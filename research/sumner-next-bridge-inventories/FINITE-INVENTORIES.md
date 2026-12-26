# Exact inventories for short finite Sumner bridges

Let k be the deficit of the opposite-degree leaf-parent condition, so the strict opposite degree at order n is d=n−k. Normalize at an eligible center p by making those d arcs incoming and reserve one outgoing singleton. At every order, the unconstrained rooted-word count is the coefficient F of excess k−2 obtained from signed rooted branch counts R_b, with incoming excess weight b−1 and outgoing added branch weight b. The stable n≥2k−1 family has no order-specific correction. The one-order-earlier correction is three. This note computes the next two orders exactly by separating slot truncation, overlap with the higher-degree sector and duplicate normalized words.

At n=2k−3, the d=k−3 slots discard k−1 words, all consisting of the d+1 nonsingleton rooted order-two branches. The exact exceptional census gives 6 words with higher eligibility and 15 duplicate strict words at deficits 14, 15 and 16. The total correction is k+20, agreeing with the proved order-27 bridge at k=15. See the [parametric normalization proof](../sumner-general-bridge-principles/NORMALIZATION.md) for the analytic treatment of the two-center cases. At n=2k−4, d=k−4 and the slot correction is 9d+12. The q=d+2 case has d+3 words, all order-two jobs. At q=d+1 there are d+2 words with one extra outgoing singleton and 7(d+1) words with one order-three job and all other inward jobs of order two. The exact exceptional census in this range gives 40 higher-eligibility words and 98 duplicate strict words for each of k=14,15,16.

## Exhaustive exceptional census

If the eligibility ambiguity is at one center, its degree is at least 2d. All but at most 2k−1−n of the excess vertices around it are automatic singletons. For the three-order gap, the only needed nonsingleton shapes are the rooted trees of orders at most four. Enumerating every incident and internal orientation and the possible signed counts of the remaining leaves covers both same-center sign ties and both-degree eligibility.

If two different centers are eligible, each degree is at least d+1. The sum of ordinary degrees at all other vertices above the one-leaf allowance is n−D₁−D₂≤2 at the three-order gap. Thus there are at most two other internal vertices. The internal skeleton is a tree and has at most four vertices. Enumerate it by Prüfer code, fill the leaf counts to meet prescribed degrees, and enumerate the skeleton arc orientations and inward-leaf counts for each core vertex. There cannot be three eligible centers for the tabulated k because three times d−1 exceeds the total degree excess n−2. The script normalizes each marked word on this exact roster and independently computes a canonical form across all root choices and both global signs. Higher-degree overlaps are removed before counting strict repeat words. The previously verified corrections at stable order, one below and order 27 are reproduced.

## Exact targets

| Deficit | Tree order | Newly strict classes | All qualifying classes |
|---|---:|---:|---:|
| 14 | 24 | 161,949,867 | 200,266,261 |
| 14 | 25 | 161,950,073 | 200,266,470 |
| 15 | 26 | 850,785,887 | **1,051,052,388** |
| 16 | 28 | 4,485,531,171 | **5,536,583,808** |
| 16 | 29 | 4,485,531,393 | **5,536,584,033** |
| 16 | 30 | 4,485,531,426 | **5,536,584,066** |
| 16 | ≥31 | 4,485,531,429 | **5,536,584,069** |

Totals add the appropriate higher-degree inventory at the given tree order. At k=14 and n=24 the n−13 inventory is the stable higher count less three. That is an inventory for this lower order. The [pinned Sumner PR](https://github.com/derekblair/math-proofs/blob/b53e30811167c036b42ec591a3de66dbe502528e/research/sumner-deficit15-order27-bridge/PROOF.md) contains the current order-27 embedding result. The new numbers in this note are census targets.

The k=16 branch of maximum order 15 has 676,398,395 signed rooted types. Using the published leaf-dependent seat upper bounds plus the known star/two-internal-vertex bound, the residual leaf window for 28 or 29 seats is exactly 6 through 12. Its 545,626,220 rooted weights come from the signed multiset leaf recurrence with state (child total order, sum of parent-attached leaves and child count capped at two). The free-root leaf count increments when the root has exactly one child. One verified 28-seat atlas for this window would suffice for the incoming single-branch cap both at order 30 and at stable orders from 31. A 27-seat proof at order 29 needs a wider scope, while the pure-star fallback already covers its pure stars. [Ai–Lian bound](https://arxiv.org/abs/2608.11667), [Dross–Havet bound](https://arxiv.org/html/1812.05167)