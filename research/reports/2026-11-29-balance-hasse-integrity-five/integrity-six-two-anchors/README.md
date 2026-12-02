# Two anchors and residual components of size at most four

**Restricted theorem.** Every finite nonchain poset whose Hasse graph becomes a union of components of order at most four after deleting two vertices has a 1/3–2/3 pair. This covers the two-anchor branch of vertex integrity six, without any bound on the order of the input. It does not solve every integrity-six branch, or the unrestricted conjecture.

## Catalogue and safe pruning

Fix named anchors 0 and 1. Their induced order is either 0<1 (rename if necessary) or incomparable. For each remaining Hasse component, keep the induced partial order on it and the anchors, including the true anchor comparison. Any external excursion returning to a component has to pass through anchors, and its intermediate anchor subpath can be replaced by the known comparison. Consequently this induced order reconstructs all comparisons involving the component, and the relevant outside-incident cover edges are preserved. The only possible new cover under restriction is one between the anchors themselves; it is not used for residual connectivity. Any family of these local orders with the same fixed anchor order assembles by taking the transitive closure of their union.

Enumerate all naturally labeled posets through order six by adding a last vertex above an ideal. Test every pair of anchor labels, require connected residual cover graph, then canonicalize over permutations of the residual labels. Every genuine attachment occurs. Repeated types are handled by the automorphism that exchanges their components and fixes both anchors, giving an exact-half pair.

Use [Zaguia's very-good-pair theorem](https://arxiv.org/abs/1610.00809): an incomparable pair with equal downsets and with each difference of upsets a chain (or the dual) implies balance. If the two vertices have identical signed comparisons to the anchors, a local very-good certificate persists after attachment of more components. Any exterior path to or from either vertex goes through an anchor, so both vertices receive exactly the same outside predecessor and successor sets, and interior comparisons do not change. Check this locally on single and paired components, and later globally. Global closure can be computed by unioning the anchor predecessor or successor sets at vertices related to each anchor.

For a fixed common anchor order, split a local linear extension into its three gap words. Fix the exterior order and the three local gap sizes. The number of full extensions obtained by shuffling is the product of three binomial coefficients and is constant over these local orders. Thus the minimum and maximum local orientation probabilities over each nonempty gap-size fiber bound the probability in every extension of the local configuration with the chosen anchor order. This is a discrete, exact weighted-average inequality. The code checks only some candidate pairs for pruning; missing a local witness does not remove that case.

If the anchors are incomparable and are not already balanced, rename so the probability w of 0<1 exceeds 2/3. A local lower-bound or upper-bound function has overall bounds w L0+(1−w)L1 and w U0+(1−w)U1. To certify balance under this majority hypothesis it is enough to check the two exact endpoints w=2/3 and w=1. A later exact check rejects a candidate under this orientation hypothesis if its anchor comparison actually has probability less than 1/3. Swapping the initial names makes every no-balanced-pair candidate fit the retained hypothesis.

These pruning tests leave a compatibility graph of attached types. Its subsets are enumerated in increasing type order, extending only by vertices adjacent to every already chosen one. The method does not assume that local pair consistency proves global realizability: a safe superfamily suffices. For sizes at most 14 use [Gupta's exhaustive result](https://arxiv.org/abs/2607.23926); every other candidate either has an already-proved very-good pair, fails the chosen majority hypothesis, or is tested directly.

## Exact terminal evaluation

The exact counts are discrete gap convolutions. For a fixed anchor order and vector of gap sizes, local topological-order DP counts linear extensions of one or two attachments with the anchor positions fixed. When combining gaps of two groups, multiply their counts by the three binomial shuffle factors. To count a specified pair orientation insert its comparison into the local part containing its endpoints (one or two attachments), compute that part's event gap counts, and combine with the unaffected parts. Sum over the applicable anchor orders. Floating-point values merely prioritize which candidate pair to check first; the target and every acceptance decision are integer counts.

The largest incomparable case has 36 vertices and at most nine outside components. A connected m-vertex poset has at most (m−1)! extensions: two different cyclic rotations of the same linear order cannot both be extensions because at their separation cut an edge of the connected cover graph would have its order reversed. For distinct residual components the internal comparisons in a uniform permutation are independent; hence the full count is at most n! divided by the product of the outside component sizes. At n=35 or 36 this product is at least 4^8 or 2·4^8 respectively. Below n=35 even n! fits unsigned 128-bit arithmetic. The count being accumulated always counts real labeled orders, so its nonnegative summands and partial sums are also bounded. The two inclusive third comparisons use division with remainder rather than multiplying those counts by three.

| Stage | Comparable anchors | Incomparable anchors |
|---|---:|---:|
| Topological families after local filters | 18,680,284 | 118,941,800 |
| Of order at most 14 | 1,848,391 | 5,194,803 |
| Larger, confirmed global very-good pair | 14,838,390 | 89,454,587 |
| Larger, balanced anchor comparison | 0 | 11,442,829 |
| Larger, opposite exact majority hypothesis | 0 | 1,224,886 |
| Larger, another balanced pair by exact convolution | 1,993,503 | 11,624,695 |
| Unresolved | **0** | **0** |

The independent exact gap-count replay checks 320 separate fixtures and 1,902 orientation counts against literal ideal DP. The Lean module checks the rational two-chamber endpoint/mixing inequalities and the natural-number overflow-free test for the thirds, using kernel reduction/the standard axioms; it does not establish the completeness of the graph classifier or formalize the entire census or theorem.

Run check.sh in this directory. It regenerates all inputs in a temporary directory and performs the complete exact scans. The larger scan may take several minutes; its fixed ordinal windows are disjoint and cover the entire deterministic enumeration. No pre-generated binary or count file is needed. Current indexed primary references and earlier case work were rechecked; direct Google results were unavailable, and no priority is asserted.
