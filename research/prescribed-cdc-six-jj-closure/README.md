# Single common edge with four five-support exterior arms

Fix six marks in a robust marked trivalent tree, in the normalized relative-flux problem of this PR. Robustness means that every cut separating a nonempty proper set of marks from its complement has size at least four. Suppose the intersection of the six mark Steiner subtrees is exactly one edge. At each endpoint the two exterior branches each support five distinct marks; the two supports together contain all six. Then this single-edge configuration admits a compatible flow. Equivalently it cannot be the common-core configuration of a robust no-flow counterexample in this reduction. The exteriors have arbitrary depth. This is the five-support J/J case, not the full six-mark problem.

## Exhaustive partition

The endpoint-pair flux calculation uses lower palettes of the original arms: if their recoded sums have a common load with the proper stem color, the palettes supply compatible actual flows on all four exteriors. At both ends the missing marks are distinct because their supports cover all six. The all-depth five-support catalogue gives a lower thin profile or a certified rich branch after the local absorption reductions. The cut-aware lanes use conservative upper bounds: if the actual robust cut passed, then so must its matching upper-bound screen. The cap-free lanes do not need this filtering.

1. **At least one rich arm.** See [the final rich-case dispatch](../prescribed-cdc-six-jj-v-lanes/README.md). A horizontal-rich arm is already sufficient, as are two rich arms at one end. Otherwise there is at most one vertical-only rich arm at each end. One such arm is handled directly; two have either equal missing labels or distinct missing labels. In the distinct case there are zero, one or two companions whose missing label is the other rich arm's missing label. The dispatch lists the terminal proofs for all of these cases.
2. **All four arms thin.** Let the two unordered pairs of missing labels have intersection size two, one or zero. The [size-two](../prescribed-cdc-six-jj-thin-matching-omissions/README.md) and [size-one](../prescribed-cdc-six-jj-thin-overlap-one/README.md) terminal checks are complete and use the cut-envelope screens. In size zero the four omissions can be named 0, 1, 2 and 3 by a simultaneous relabeling.
3. **Disjoint omissions.** The [mixed five-leaf stencil](../prescribed-cdc-six-jj-disjoint-mixed-five-leaf/README.md) eliminates any quartet having a dominated opposite-arm pairing. On the remainder form the bipartite two-by-two graph of [affine-good pairs](../prescribed-cdc-six-jj-affine-support-spectrum/README.md) between the two ends. A matching gives an actual color witness, since the two even support spaces together cancel every anchor mismatch in their two palette directions. A two-by-two bipartite graph with no perfect matching has an isolated vertex. By swapping the ends and orders, move it to role A. Both of A's candidate partners C and D must now be nondominated and affine-bad. Swapping roles C and D along with marks 2 and 3, and independently swapping common marks 4 and 5, preserves this selected-role statement. B may be enlarged conservatively in the terminal lanes, never shrunk below the domain of an actual B.
4. **Exhaust the isolated-A catalogue.** The normalized selected lower profiles have four disjoint strata: [at least 48](../prescribed-cdc-six-jj-disjoint-a-atleast48/README.md) (4,203 representatives, 183 empty by the exact graph screen), [31](../prescribed-cdc-six-jj-disjoint-a-size31/README.md) (76), [30](../prescribed-cdc-six-jj-disjoint-a-size30/README.md) (168), and [16](../prescribed-cdc-six-jj-disjoint-a-size16/README.md) (35). Each stratum eliminates all its candidates without cut caps, by exact inverse physical profiles and sound additional coverage tests. Thus no all-thin disjoint quartet can miss.

| Selected lower A size | A reps | Actual A/C/D triple decisions | Graph-projected quartets in same normalization | Terminal |
|---:|---:|---:|---:|---|
| 16 | 35 | 4,572,213,411 | 874,189,455,956 | Exact rank-six anchors plus inverse; no cut assumptions, including A0 |
| 30 | 168 | 652,432,727 | 609,133,242,600 | Exact inverse, tau/cardinality, missing support |
| 31 | 76 | 256,808,312 | 256,217,928,665 | Exact inverse and tau/cardinality alone |
| at least 48 | 4,203 (183 empty) | 144,226,841 | 469,519,118,798 | Exact inverse plus ten explicit deepest B-domain tests |
| Total | 4,482 | 5,625,681,291 | 2,209,059,746,019 | Zero unresolved |

The triplet decisions avoid iterating a separate B for each quartet; the
quartet column is exact projected accounting, not a number of physical
realizations constructed. In the earlier normalization with only the
common-mark swap, the same four strata exhaust all 8,871 A rows and
4,064,741,709,920 projected quartets. The four source packets reproduce
their exact inventory, finite terminal arithmetic and ordinary Lean
local controls. This is a computational combinatorial theorem under
the stated reduction, not a single kernel-elaborated graph theorem.

The disjoint-family counts classify lower profile representatives, not graphs or full six-mark cases. Full finite terminal replay is separate from ordinary Lean checking of the listed algebra and controls. This package neither claims a single end-to-end kernel proof of the result nor includes mixed exterior supports or common cores of more than one edge; it does not resolve the unrestricted cycle double cover conjecture.
