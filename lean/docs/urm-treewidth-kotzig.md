# Uniquely Restricted Matching on Bounded Treewidth (PR #145)

**[PROVED]** All 14 submodules in [`lean/MathProofs/URMTreewidth/`](../MathProofs/URMTreewidth/) and the umbrella [`lean/MathProofs/URMTreewidth.lean`](../MathProofs/URMTreewidth.lean) (15 files, 14,789 lines) are kernel-checked at Lean 4.35.0 + Mathlib `56a005855` with `-DwarningAsError=true`. Every declaration in `URMTreewidth.*` depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (`URMTreewidth.thresholdJoin` uses no axioms), with zero `sorry`, zero `native_decide`, zero `decide +kernel`, and zero `set_option maxHeartbeats` overrides.

## Headline statements

Every theorem below is proved unconditionally without external assumptions:

| Theorem | Statement |
|---|---|
| `URMTreewidth.kotzig_bridge` | Kotzig's bridge theorem: every nonempty finite simple graph with a unique perfect matching `M` contains a matched bridge `e ∈ M` (`IsBridgeIn G S e`). |
| `URMTreewidth.exists_rankCert_iff_isUniquelyRestricted` | A matching `M` of `G` is uniquely restricted if and only if there exists a rational bridge-peeling rank certificate `r : V → ℚ` (`IsRankCert G M r`). |
| `URMTreewidth.card_mmTable_le` | Sparse parent-forest bound: `Fintype.card (MMTable b L) ≤ (b * (L + 1)) ^ (b - 1)`. |
| `URMTreewidth.card_bagState_le` | Canonical bag state space bound: `Fintype.card (BagState B) ≤ 2 ^ ((B.card + 1) * (6 * Nat.log 2 (B.card + 1) + 15))`. |
| `URMTreewidth.dpWork_le` | Deterministic transition-work bound: for every valid width-`t` nice tree decomposition `td`, `dpWork td ≤ td.nodeCount * dpStepBound t`, where `dpStepBound t = 2 ^ ((t + 2) * (18 * Nat.log 2 (t + 2) + 72))`. |
| `URMTreewidth.urmOptimizer_eq_maxWeightURM` | Exact weighted URM optimizer: for every edge weight `w : Sym2 V → ℕ` and valid width-`t` nice tree decomposition `td` (`NiceTD.RootValid G t td`), `urmOptimizer w td = maxWeightURM G w`. |
| `URMTreewidth.urmOptimizer_eq_maxCardURM` | Exact unweighted URM optimizer: `urmOptimizer (fun _ => 1) td = maxCardURM G`. |
| `URMTreewidth.signed_sum_jointOrder2_pinned` | Pinned signed gluing identity over all pinned 2-way joint weak orders `JointOrder2 a b`: `∑ jo, (-1)^jo.L = (-1)^(a + b - c)`. |
| `URMTreewidth.signedGlue_weakOrder` | Sheet-level signed gluing identity over all consistent global weak orders `WeakOrder (A ∪ B)` extending fixed weak orders `ωA`, `ωB`. |
| `URMTreewidth.signedPeel_urm_indicator` | Signed bridge-peeling indicator: for every matching `M` of `G`, `peelSum G M = if IsUniquelyRestricted G M then 1 else 0`. |
| `URMTreewidth.urmCounter_eq_card_urm` | Companion exact total URM counter: `urmCounter td = ((urmFamily G).card : ℤ)`. |
| `URMTreewidth.urmSpectrum_eq_card_urm_size` | Companion exact `k`-edge URM spectrum counter: for every `k : ℕ`, `urmSpectrum td k = (((urmFamily G).filter (fun M => M.card = k)).card : ℤ)`. |
| `URMTreewidth.urmMaxCount_eq_card_max_urm` | Companion exact maximum-URM counter: `urmMaxCount td = (((urmFamily G).filter (fun M => M.card = maxCardURM G)).card : ℤ)`. |
| `URMTreewidth.gadgetGraph_bipartite` / `card_gadgetVert` | For every finite loopless digraph `D`, `gadgetGraph D` is bipartite (`isTop x ≠ isTop y`) with `2 * Fintype.card V + 2 * D.arcs.card` vertices. |
| `URMTreewidth.maxCardURM_gadgetGraph_eq` / `_add_dfvs` | Exact DFVS-to-bipartite-URM transfer: `maxCardURM (gadgetGraph D) = D.arcs.card + maxInducedDAG D` and `maxCardURM (gadgetGraph D) + dfvs D = D.arcs.card + Fintype.card V`. |
| `URMTreewidth.liftedTreeDecomp` / `liftedTreeDecomp_width_le` | Explicit lifted tree decomposition of `gadgetGraph D` from any width-`t` tree decomposition of `D.underlying`, with every lifted bag of size `≤ max (2 * t + 1) 2 + 1`. |
| `URMTreewidth.urm_treewidth_headline` | Bundled top-level headline combining weighted/unweighted exact optimization, exact total/spectrum/maximum counting, and `dpWork td ≤ td.nodeCount * dpStepBound t`. |
| `URMTreewidth.urm_dfvs_bipartite_reduction_headline` | Bundled top-level reduction headline combining bipartiteness, vertex count, exact DFVS transfer, and lifted treewidth bound. |

## Proof map

All modules live under `lean/MathProofs/URMTreewidth/` and are imported by the default target via `lean/MathProofs/URMTreewidth.lean` and `lean/Mathproofs.lean`.

| Module | Lines | Role |
|---|---:|---|
| `Basic` | 267 | Matchings (`IsMatching`), saturated vertices (`satVerts`), perfect matchings (`IsPerfectMatchingOn`), uniquely restricted matchings (`IsUniquelyRestricted`), `urmFamily`, `maxWeightURM`, `maxCardURM`. |
| `Kotzig` | 832 | Full proof of Kotzig's bridge theorem (`kotzig_bridge`) via alternating paths, odd-cycle deletion parity (`oddCycle_erase_perfectMatching`), and component parity splitting. |
| `Certificate` | 271 | Threshold reachability (`ReachAt`), rank certificates (`IsRankCert`), bridge forcing (`bridge_mem_every_perfectMatching`), and full equivalence (`exists_rankCert_iff_isUniquelyRestricted`). |
| `Boundary` | 762 | Axiom-free `thresholdJoin`, computable Floyd-Warshall max-min closure (`mmCloseList`, `mmJoinList`), rational bottleneck value (`bottleneckVal`), and exact union-join theorem (`bottleneckVal_union_eq_mmJoinList`). |
| `Forest` | 423 | Parent-forest extraction (`exists_parent_forest`), forest closure equivalence (`forest_closure_iff`), and sparse state-count bound (`card_mmTable_le`). |
| `Glue` | 206 | Finite rational weak-order amalgamation (`glue`) and strict-monotone rational extension (`extendFinite`). |
| `NiceTD` | 258 | Inductive empty-root/empty-leaf nice tree decompositions with explicit edge introduction (`NiceTD`, `SubtreeValid`, `CtxValid`, `RootValid`). |
| `State` | 750 | Canonical bag states (`BagState`), `2^{O(b log(b+1))}` bound (`card_bagState_le`), 2-way and 3-way joint weak orders (`JointOrder2`, `JointOrder3`, `card_jointOrder2_le`, `card_jointOrder3_le`), and local transitions (`IntroVStep`, `ForgetVStep`, `IntroEStep`, `JoinStep`). |
| `Realize` | 1,829 | Virtual outside-summary reachability (`VirtReach`), inductive subtree realization (`Realizes`, `realizes_introV`, `realizes_forgetV`, `realizes_introE`, `realizes_join`), and root soundness (`realizes_root_isUniquelyRestricted`). |
| `DP` | 1,430 | Computable weighted DP (`dpTable`, `urmOptimizer`), transition-work counter (`dpWork`, `dpStepBound`, `dpWork_le`), soundness (`dpTable_sound`), projection completeness (`projState_*Step`, `dpTable_complete`), and `urmOptimizer_eq_maxWeightURM` / `urmOptimizer_eq_maxCardURM`. |
| `Reduction` | 1,551 | Loopless digraphs (`Digraph`), `maxInducedDAG`, `dfvs`, bipartite 4-cycle gadget (`GadgetVert`, `gadgetGraph`), exact optimality transfer (`maxCardURM_gadgetGraph_eq`, `maxCardURM_gadgetGraph_add_dfvs`), and explicit lifted tree decomposition (`liftedTreeDecomp`, `liftedTreeDecomp_width_le`). |
| `Counting` | 2,045 | Signed Delannoy & peeling recurrences (`delannoyMass`, `signedPeelMass`), pinned 2-way signed gluing (`signed_sum_jointOrder2_pinned`), sheet-level weak-order gluing (`signedGlue_weakOrder`), and exact signed peeling indicator (`signedPeel_urm_indicator`, `sum_peelSum_eq_card_urm`, `sum_peelSum_size_eq_card_urm`). |
| `CountDP` | 4,030 | Computable signed treewidth counting DP (`dpCountTable`, `dpSpectrumTable`, `urmCounter`, `urmSpectrum`, `urmMaxCount`), derivation trees (`Deriv`), inductive pinned global order witnesses (`ordSpace`, `sum_ordWitness_eq_derivSign`), root bijection (`rootToPeeling`), and exact counting theorems (`urmSpectrum_eq_card_urm_size`, `urmCounter_eq_card_urm`, `urmMaxCount_eq_card_max_urm`). |
| `Main` | 121 | Bundled headline entry points (`urm_kotzig_certificate_headline`, `urm_optimizer_treewidth_headline`, `urm_counting_treewidth_headline`, `urm_treewidth_headline`, `urm_dfvs_bipartite_reduction_headline`). |
| `URMTreewidth` | 14 | Umbrella module importing all 14 submodules. |

## Scope and preserved dossier

- **What is formally proved in Lean:** All mathematical, structural, algorithmic-exactness, transition-count, exact-counting, and treewidth-preserving DFVS-reduction theorems of PR #145 hold unconditionally in Lean 4.35.0.
- **What remains outside Lean scope:** Complexity-theoretic hypotheses (ETH and the Bonamy–Kowalik–Nederlof–Pilipczuk–Socała–Wrochna DFVS lower bound), bit-level word-RAM/Turing runtime models (the formalized complexity metric is the exact transition-evaluation count `dpWork td ≤ td.nodeCount * dpStepBound t`), tree-decomposition construction/balancing algorithms (Korhonen's 2-approximation and Bodlaender–Hagerup logarithmic-depth balancing), fast Kronecker/polynomial-convolution arithmetic, the height-two poset jump-number phrasing, and forced/forbidden-edge restriction modes.
- **Preserved dossier:** All files under `research/reports/2026-11-29-urm-treewidth/` remain completely unmodified (`git diff --quiet a377d5c0c HEAD -- research/reports/2026-11-29-urm-treewidth`). All 11 dossier replay scripts and all 4 original dossier `.lean` files (`Boundary.lean`, `Forest.lean`, `Glue.lean`, `counting/Audit.lean`) were audited independently at the repo pin.
- **Preprint and verification receipt:** Accompanying pure-ASCII LaTeX preprint [`preprints/urm-treewidth-kotzig/paper.tex`](../../preprints/urm-treewidth-kotzig/paper.tex) (PDF pending build on a TeX-equipped host) and full verification receipt [`VERIFY-145.md`](../../VERIFY-145.md).
