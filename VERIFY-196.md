# PR #196 · Finding versus counting minimum-jump extensions at bounded Hasse treewidth

**Tranche 100 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [checks](#tranche-100-checks) cover sixteen modules adding 420 declarations and 249 theorems. The [first leaf decision](#tranche-100) now includes hidden pieces, shape generation, comparison and every feasible root bag. Executable witness reconstruction, the directional test, fast weighted counts and machine-time bounds remain unfinished. The unrestricted sharper simultaneous bound remains open.

**Historical checkpoint, tranche 99 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [checks](#tranche-99-checks) cover the global linked decomposition, recovery of both optima from a guide, forget counters and arbitrary positive repetitions in a given retained tree. Twelve modules add 309 declarations and 185 theorems. The complete leaf algorithms, fast weighted counts and machine-time proofs are unfinished. The unrestricted sharper simultaneous bound remains open.

**Historical checkpoint, tranche 98 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [checks](#tranche-98-checks) cover the residual minimum-cut search, guide construction from the graph, bounds on specified operations and both copies at a deficient root. The fifteen new modules contribute 409 declarations and 270 theorems. Lean proofs are still incomplete for the global linked decomposition, full leaf algorithms, fast counts and end-to-end time bounds. The unrestricted sharper simultaneous bound remains open.

**Historical checkpoint, tranche 97 · PARTIAL · Lean verified on nibbles, kernel replay passed.** The [checks](#tranche-97-checks) cover guide and layout recovery, first-test enumeration, the split-network cut criterion, trial and deletion-tree counts, and the numerical part of the linked-bag argument. The full audit swept 28,615 declarations in 1,303 project modules. The unrestricted sharper bound remains open.

**Historical checkpoint, tranche 95 · PARTIAL · Lean verified on nibbles; kernel replay passed.** The three [new modules](#tranche-95) prove the centroid argument of the guide construction of [Section 16.2](preprints/hasse-jump-treewidth/paper.pdf#page=211), the separation of the two open sides of a covered cut and the branching rule of the second guide test. They compiled afresh with `-M24576` inside the lane's 12 GiB limit, as did the changed umbrella and the full audit, which swept 28,235 declarations with only the three standard axioms. The kernel replayed every object of the library, the companion modules and the three audit roots: once over the imported external base, and once from an empty environment through `Init`, `Lean` and Mathlib, 10,976 external modules with 798,311 constants. The last kernel replay before this tranche was the one of [tranche 87](#tranche-87-checks). The [checks](#tranche-95-checks) cover 46 regressions and two byte-identical builds of the [218-page paper](preprints/hasse-jump-treewidth/paper.pdf). The unrestricted sharper bound remains open.

**Historical checkpoint, tranche 94 · PARTIAL · Lean verified on nibbles.** The fresh build compiled the whole library, the three audit roots and the 87 drafts of tranches 88–93 with `-M24576` inside the lane's 12 GiB limit, after 29 repairs. The [new module](#tranche-94) proves the disjoint-union identity behind the two counts of [Section 16.1](preprints/hasse-jump-treewidth/paper.pdf#page=210). The unrestricted sharper bound remains open. The [checks](#tranche-94-checks) cover 1,349 compiled modules, 8,103 paired requests of the full audit, one new replay, 45 regressions and two byte-identical builds of the [217-page paper](preprints/hasse-jump-treewidth/paper.pdf). No kernel replay was run at that checkpoint; the replay of [tranche 95](#tranche-95-checks) covers these objects.

**Historical checkpoint, tranche 93 · PARTIAL · Lean UNVERIFIED.** The [written result](#tranche-93) gives the sharper simultaneous bound for graphs with large leaf blocks and small crossing covers, including both earlier parallel-arm examples. The unrestricted sharper bound remains open. The [checks](#tranche-93-checks) cover 1,348 sources statically, seven paired replays, 37 regressions and two byte-identical builds of the [217-page paper](preprints/hasse-jump-treewidth/paper.pdf#page=208). The [last full Lean audit](#tranche-87-checks) remains tranche 87.

**Historical checkpoint, tranche 92 · PARTIAL · Lean UNVERIFIED.** The [written result](#tranche-92) obtains the sharper simultaneous bound under a cycle basis load condition with bounded exceptions, including examples with arbitrarily long induced cycles. The unrestricted sharper bound remains open. The [checks](#tranche-92-checks) cover 1,340 sources statically, eight paired replays, 29 regressions and two byte-identical builds of the [209-page paper](preprints/hasse-jump-treewidth/paper.pdf#page=201). The [last complete Lean audit](#tranche-87-checks) remains tranche 87.

**Historical checkpoint, tranche 91 · PARTIAL · Lean UNVERIFIED.** The [written argument](#tranche-91) reaches the sharper simultaneous bound for graphs with polynomially bounded induced cycle lengths after reductions. It also exhibits limits on both enumeration methods. The [checks](#tranche-91-checks) cover 1,333 sources statically, eight paired replays, 21 regressions and two byte-identical builds of the [202-page paper](preprints/hasse-jump-treewidth/paper.pdf). The [last full Lean audit](#tranche-87-checks) remains tranche 87.

**Historical checkpoint, tranche 90 · PARTIAL · Lean UNVERIFIED.** The [written results](#tranche-90) give an explicit graph width algorithm, direct recovery of both optima from one successful trial and a separate width optimality check. The [checks](#tranche-90-checks) cover 1,304 source files, five new finite replays, 16 regressions and two identical builds of the [195-page paper](preprints/hasse-jump-treewidth/paper.pdf). The last full Lean audit remains [tranche 87](#tranche-87-checks).

**Historical checkpoint, tranche 89 · PARTIAL · Lean UNVERIFIED.** The [written results](#tranche-89) give general FPT recovery of both optima using exact treewidth, reduce attached forests and show a 151 versus 152 gap for palette discovery at height two. The [checks](#tranche-89-checks) cover static sources, repeated finite replays, regressions and two identical builds of the then 190-page paper. The last full Lean audit remains [tranche 87](#tranche-87-checks). Earlier records refer to their own checkpoints.

**Historical checkpoint, tranche 88 · PARTIAL · Lean UNVERIFIED.** The [written arguments](#tranche-88) give exact FPT discovery on the varying grid examples and reduce simultaneous optimum recovery to decisions between consecutive widths. Both general algorithms were open at this checkpoint. The [checks](#tranche-88-checks) cover the source graph, finite replays and two identical builds of the then 182-page paper. The previous kernel replay ends at tranche 87.

**Tranche 87 · PARTIAL.** The [grid obstruction](#tranche-87) is proved in Lean. The new reduction needs hints on one phase of one optimum. No unrestricted FPT generator is known here. The [strict audit and kernel replay](#tranche-87-checks) covered all 1,199 library modules, including all 282 new theorems. Two builds of the [177-page paper](preprints/hasse-jump-treewidth/paper.pdf) agreed byte for byte. Earlier records refer to their own checkpoints.

**Tranche 86 · PARTIAL.** [Exact discovery](#tranche-86) reduces to generating partial membership information for one optimum. The general generator remains open. All 1,179 library modules compiled. The strict full audit covered 25,969 declarations with only standard axioms. Kernel replay over a shared imported base passed for all new theorems. See the [checks](#tranche-86-checks) and [174-page paper](preprints/hasse-jump-treewidth/paper.pdf). Earlier entries describe their own checkpoints.

**Tranche 85 · PARTIAL.** [Exact minimum-palette discovery](#tranche-85) reduces to approximating leaf positions on a smaller family of connected orders. The general case is open. All 1,159 local library modules compiled, and the strict full audit checked 25,614 declarations with standard axioms only. The new modules and full audit passed kernel replay from imports. See the [checks](#tranche-85-checks) and [169-page paper](preprints/hasse-jump-treewidth/paper.pdf). Earlier entries record their own checkpoints.

**Tranche 84 · PARTIAL.** The [fresh bakkie build](#tranche-84-checks) cleared all 15 modules from the failed snapshot and compiled all 1,145 local library modules. All three strict audits, axiom checks and fresh kernel replays passed. The [regenerated paper](preprints/hasse-jump-treewidth/paper.pdf) covers the [new results and open problems](#tranche-84). The earlier records below retain the status of their respective commits.

**PARTIAL, tranche 83. UNVERIFIED.** [Tranche 83](#tranche-83) charges the machine reduction to height-two decisions, removes deletion advice from the counting problems and extends exact palette search on residual profiles. [All 126 mathematical scripts and both offline preflights passed](#tranche-83-checks). The 38 earlier errors still need a fresh build. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 83. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains at tranche 42.

**PARTIAL, tranche 82. UNVERIFIED.** [Tranche 82](#tranche-82) supplies a numerical terminal rank routine and a bounded-palette search exact through two colours. It also charges untagged ordinary extension queries and their binary replies. All 120 mathematical replays and both offline preflights passed on nibbles. See the [evidence and coordinator handoff](#tranche-82-checks). The last completed library audit covers tranche 21. The TeX includes tranche 82 and the PDF remains at tranche 42. Fresh compilation, three audits, kernel checks and rendering are pending on bakkie.

**PARTIAL, tranche 81. UNVERIFIED.** The [new tranche](#tranche-81) addresses the named bakkie failures by inspection. It reduces minimum-width tape recovery to height-two decisions and gives count-preserving maps between private-pair inputs with a diameter-four forest deletion and ordinary orders with a deletion to uniformly oriented stars. All 116 mathematical replays and both offline preflights passed on nibbles. See the [checks and handoff](#tranche-81-checks). The last completed library audit covers tranche 21. The TeX includes tranche 81 and the PDF remains at tranche 42. The build, three audits, kernel replays and paper render are pending on bakkie.

**PARTIAL, tranche 80. UNVERIFIED.** [Tranche 80](#tranche-80) gives a written algorithm for general bounded-palette discovery. The Lean draft reduces the outstanding machine hypothesis to deciding a binary cut rank budget between prescribed terminals in polynomial time. All 112 mathematical replays and two source preflights passed on nibbles. See the [evidence and handoff](#tranche-80-checks). The fresh Lean build, three audits, kernel replays and paper render remain pending on bakkie. The last completed library audit covers tranche 21. The TeX includes tranche 80 and the PDF remains at tranche 42.

**PARTIAL, tranche 79. UNVERIFIED.** [Tranche 79](#tranche-79) drafts shortest minimum-palette synthesis with a binary support list, a polynomial test on arbitrary guides and a reduction to generating one permutation. [Finite and static checks](#tranche-79-checks) cover all 106 mathematical replays, the pinned joint preflight and the updated import graph. Unrestricted fixed-parameter discovery remains open. The fresh build, three audits, kernel replays and paper render are pending on bakkie. The last completed library audit covers tranche 21. TeX includes tranche 79 and the PDF remains at tranche 42.

**PARTIAL, tranche 78. UNVERIFIED.** [Tranche 78](#tranche-78) drafts exact minimum-palette search with one term per partial colouring, polynomial discovery on forest quotients and an explicit-list obstruction at palette three. [All 102 Python replays and the joint preflight passed](#tranche-78-checks). The fresh Lean build, three audits, kernel replays and paper render remain due on bakkie. The last completed library audit covers tranche 21. The TeX includes tranche 78 and the PDF remains at tranche 42.

**PARTIAL, tranche 77. UNVERIFIED.** [Tranche 77](#tranche-77) drafts incident covers for exact width search, numerical bounds on both Hasse palettes and a length-preserving orientation at height at most two. [All 98 Python replays passed](#tranche-77-checks). The fresh Lean build, audits and kernel checks remain due on bakkie. The last completed library audit covers tranche 21. TeX is at tranche 77 and the PDF remains at tranche 42.

**PARTIAL, tranche 76. UNVERIFIED.** [Tranche 76](#tranche-76) drafts a reduction from Clique to weighted queries at height two with both least Hasse palettes bounded in the source parameter. [Eleven Python replays passed](#tranche-76-checks). The [bakkie handoff](#tranche-76-checks) covers the fresh build, three audits, kernel checks and PDF regeneration. The last completed library audit covers tranche 21. TeX is at tranche 76 and the PDF remains at tranche 42.

**PARTIAL, tranche 75. UNVERIFIED.** [Tranche 75](#tranche-75) drafts signed bounds from strong components, a common expression from the vertex numbering and polynomial palette decisions through two. [Seven Python replays passed](#tranche-75-checks). The [bakkie handoff](#tranche-75-checks) covers the fresh build, three audits, kernel checks and PDF regeneration. The last completed library audit covers tranche 21. TeX is at tranche 75 and the PDF remains at tranche 42.

**PARTIAL, tranche 74. UNVERIFIED.** [Tranche 74](#tranche-74) adds exact width search across clique cuts, distinct decision questions, minimum palettes by component and signed queries preserving the original coordinates. [Eight Python replays passed](#tranche-74-checks). The [bakkie handoff](#tranche-74-checks) covers the fresh build, three audits, kernel checks and PDF regeneration. The last completed library audit covers tranche 21. TeX is at tranche 74 and the PDF remains at tranche 42.

**PARTIAL, tranche 73. UNVERIFIED.** [Tranche 73](#tranche-73) drafts exact width search by local vertex cover size, decision composition with separate written costs, shortest expressions by order profiles and signed batches by nonnegative endpoints. [Seven Python replays passed](#tranche-73-checks), including the four new ones. The [bakkie handoff](#tranche-73-checks) covers the fresh build, audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 73. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 72. UNVERIFIED.** [Tranche 72](#tranche-72) localizes the exact width search to pairs of words from one component, flattens counting queries and replies, and charges signed batches from the order using clique-width and biclique side. [All 81 Python replays passed](#tranche-72-checks). The [bakkie handoff](#tranche-72-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 72. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 71. UNVERIFIED.** [Tranche 71](#tranche-71) drafts exact width search by two boundaries, a recovery bound on arbitrary Boolean rows and a reusable program for cardinality queries. [All 78 Python replays passed](#tranche-71-checks). The [bakkie handoff](#tranche-71-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 71. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 70. UNVERIFIED.** [Tranche 70](#tranche-70) drafts a machine generating the palette directory, exact component search within the automatic solver’s time allowance and a nonadaptive reduction to individual binary digits. [All 75 Python replays passed](#tranche-70-checks). The [bakkie handoff](#tranche-70-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 70. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 69. UNVERIFIED.** [Tranche 69](#tranche-69) removes isolated vertices from the width search, charges exact binary output at both counting interfaces and gives a numerical interpreter with one polynomial degree across palettes. Uniform FPT evaluation still requires a machine generating the palette tables. [All 72 Python replays passed](#tranche-69-checks). The [bakkie handoff](#tranche-69-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 69. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 68. UNVERIFIED.** [Tranche 68](#tranche-68) characterizes fixed-parameter emission of the full ternary table on a family, bounds binary transcripts and runs the reduction under a binary counter hypothesis. For each fixed positive palette it drafts direct selection counting, indexing and optimum recovery from the named expression. [All 69 Python replays passed](#tranche-68-checks). The [bakkie handoff](#tranche-68-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 68. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 67. UNVERIFIED.** [Tranche 67](#tranche-67) drafts a cost criterion for the full ternary table, charges exact binary transcripts, generates both matrix lookup lists and rules out FPT emission of the full signed directory on the tree machine. [All 67 Python replays passed](#tranche-67-checks). The [bakkie handoff](#tranche-67-checks) covers fresh objects, three audits, kernel replays and the paper. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 67. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 66. UNVERIFIED.** [Tranche 66](#tranche-66) drafts signed optimum counts, both directions of matrix indexing and list recovery from supplied expressions. The machine costs start with the numerical packet and auxiliary lists prepared. [All 65 Python replays passed](#tranche-66-checks). The [bakkie handoff](#tranche-66-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 66. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 65. UNVERIFIED.** [Tranche 65](#tranche-65) characterizes the families on which one fixed power of the allowance always enables exact treewidth search. It drafts weighted optimization on supplied expressions and gives matching vertex exponents for the size of this table at fixed palette. [All 64 Python replays passed](#tranche-65-checks). The [bakkie handoff](#tranche-65-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 65. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 64. UNVERIFIED.** [Tranche 64](#tranche-64) drafts exact expression search in both interpretations of the Hasse diagram and charges jump queries starting from the order. The bound grows exponentially with the vertex count at fixed positive width. [All 63 Python replays passed](#tranche-64-checks). The [bakkie handoff](#tranche-64-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 64. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 63. UNVERIFIED.** [Tranche 63](#tranche-63) drafts exact Hasse treewidth search and a cutoff that retains the proposed parameterized time for the joint report. [All 62 Python replays passed](#tranche-63-checks). The [bakkie handoff](#tranche-63-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 63. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 62. UNVERIFIED.** [Tranche 62](#tranche-62) drafts exact recovery from input-prime residues and query costs on a shared annotation program. [All 61 Python replays passed](#tranche-62-checks). The [bakkie handoff](#tranche-62-checks) includes the updated joint module order, all three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 62. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 61. UNVERIFIED.** [Tranche 61](#tranche-61) drafts a polynomial check for arbitrary bag tapes, a full report verdict and short certificates for every permitted width. [All 59 Python replays passed](#tranche-61-checks). The [bakkie handoff](#tranche-61-checks) covers the fresh build, three audits, kernel replays and paper render. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 61. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 60. UNVERIFIED.** [Tranche 60](#tranche-60) pairs the numerical jump result and the tree decomposition, checks arbitrary reports and drafts costs for list and value checks. [All 57 Python replays passed](#tranche-60-checks). The [bakkie handoff](#tranche-60-checks) distinguishes the focused G1 audit, joint G2 audit and full library audit. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 60. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 59. UNVERIFIED.** [Tranche 59](#tranche-59) drafts finite verifier operations, grouped prefix histograms, binary indexing and a bound on candidate transitions. [All 56 Python replays passed](#tranche-59-checks). The library build, both audits and kernel replays await bakkie. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 59. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 58. UNVERIFIED.** [Tranche 58](#tranche-58) drafts a bijection between accepted annotations and feasible selections, prefix counts by size and binary indices in that order. [All 55 Python replays passed](#tranche-58-checks). A fresh library build, both audits and kernel replays await bakkie. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 58. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 57. UNVERIFIED.** [Tranche 57](#tranche-57) addresses the listed locations in the failed bakkie build by source inspection. The new G4 draft checks one annotated expression for a common realizing permutation. The [checks and handoff](#tranche-57-checks) distinguish static and Python evidence from the pending coordinator build, audits and kernel replays. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 57. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator’s 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 56. UNVERIFIED.** [Tranche 56](#tranche-56) drafts the implication from Boolean 3-SAT ETH to the thin Hitting Set premise. The coordinator reported a [failed build](#tranche-56-checks) at `3acf7a1ee548`.

**PARTIAL, tranche 55. UNVERIFIED.** [Tranche 55](#tranche-55) drafts parsimonious completeness of ordinary clique counting for the bounded-width weighted CNF definition of #W[1] in the library's cost model. It also drafts a nonadaptive reduction from each member of this class to counting minimum-jump extensions with diameter-four residual forests. The reduction assumes no efficient counter. [All 52 Python replays exited zero](#tranche-55-checks). The last completed library audit covers tranche 21. Bakkie still needs the build, both audits, kernel replays and rendering of the [tranche 55 TeX](preprints/hasse-jump-treewidth/paper.tex). The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 54. UNVERIFIED.** [Tranche 54](#tranche-54) drafts an unconditional polynomial bound on preparing the exact queries and recovering the clique count from genuine answers. It also gives a separate truth-table reduction from Clique to divisibility of the optimum count by an input prime. The proposed FPT algorithm for solving a unary batch assumes an exact counter and uses the anchor count alone as parameter. [All 51 Python replays exited zero](#tranche-54-checks). The last completed library audit covers tranche 21. Bakkie still needs the build, both audits, kernel replays and rendering of the [tranche 54 TeX](preprints/hasse-jump-treewidth/paper.tex). The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 53. UNVERIFIED.** [Tranche 53](#tranche-53) drafts the G2 costs from the graph matrix through the final quotient. In the joint check with PR #194 the proposed result is an FPT algorithm for counting cliques conditional on an FPT counter for the diameter-four instances. Both the four and five promises give the W[1] decision consequence. [All 50 Python replays exited zero](#tranche-53-checks). The four earlier repairs are present by inspection. The last completed library audit covers tranche 21. Bakkie still needs the fresh build, both audits, kernel replays and render of the [tranche 53 TeX](preprints/hasse-jump-treewidth/paper.tex). The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 52. UNVERIFIED.** [Tranche 52](#tranche-52) drafts the G2 label equivalence, an unconditional prime supply for every positive threshold and a machine bound for the tagged queries from unary items. A separate joint check with PR #194 recovers the ordinary clique count. The cost of generating the network input and of the final arithmetic remains open. The four earlier fixes are present by inspection. [All 48 Python replays exited zero](#tranche-52-checks). The last completed library audit covers tranche 21. The new build, both axiom checks, kernel replay and render of the [tranche 52 TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 51. UNVERIFIED.** [Tranche 51](#tranche-51) drafts the G2 forest equivalence, bounds the undirected feedback vertex number in both directions and constructs a height-two counting query from unary interval items. The doubled anchors leave components of diameter at most four. Source hardness from #194 remains open here. The four earlier repairs are present by inspection. [All 46 Python replays exited zero](#tranche-51-checks). The last completed library audit covers tranche 21. The fresh build, axiom audit, kernel replay and render of the [tranche 51 TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 50. UNVERIFIED.** [Tranche 50](#tranche-50) drafts a procedure returning a tree decomposition and its measured width. One thin Hitting Set premise now suffices for the conditional feedback number, treewidth, pathwidth and linear expression lower bounds. The path variant supplies every bag. The four earlier source repairs are present by inspection. [All 44 Python replays exited zero](#tranche-50-checks). The fresh build, axiom audit, kernel replay and paper render await bakkie. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 50. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 49. UNVERIFIED.** [Tranche 49](#tranche-49) drafts the cost of constructing a linear expression and deciding thin Hitting Set from the jump number or any optimal list. The transfer assumes source hardness in the same cost model. Directed tapes can omit the order matrix. All four previous repairs are present by inspection. [All 42 Python replays exited zero](#tranche-49-checks). The last completed library audit covers tranche 21. The fresh build, axiom audit, kernel replay and render of the [current TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 48. UNVERIFIED.** [Tranche 48](#tranche-48) drafts the cost of converting a supplied named DAG expression to the cover expression of its computed path order. It includes the histogram, jump number, indexing and optimal lists. A second presentation of the same numbered order can recover an index from the returned list's actual bumps. All four earlier source repairs are present by inspection. [All 41 Python replays exited zero](#tranche-48-checks). The last completed library audit covers tranche 21. A fresh build, axiom audit, kernel replay and render of the [current TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 47. UNVERIFIED.** [Tranche 47](#tranche-47) drafts a polynomial orientation pass for supplied undirected Hasse expressions. The proposed time bounds for the histogram, jump number, indexing and optimal list recovery now include this pass. The list at a valid index is independent of the expression for the same numbered order. Inspection confirmed all four earlier repairs. [All 40 Python replays exited zero](#tranche-47-checks). The last completed library audit covers tranche 21. A fresh build, axiom audit, kernel replay and render of the [current TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 46. UNVERIFIED.** [Tranche 46](#tranche-46) drafts the local machine cost and four time bounds for supplied directed expressions. All four earlier repairs are present by inspection. [All 38 Python replays exited zero](#tranche-46-checks). The last completed library audit covers tranche 21. The fresh build, axiom audit, kernel replay and render of the [updated TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 45. UNVERIFIED.** [Tranche 45](#tranche-45) constructs a numerical packet for one irredundant anonymous expression and bounds its size. The indexing time bound now assumes a machine bound for generating one local instruction block. Inspection confirmed all four prior source repairs. [All 37 Python replays exited zero](#tranche-45-checks). The last completed library audit covers tranche 21. A fresh build, axiom audit, kernel replay and render of the [updated TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 44. UNVERIFIED.** [Tranche 44](#tranche-44) generates the full grid of private-leaf expressions, removes repeated arc insertions and uses the zero-copy corner to select the optimal column. The cost of emitting a numerical packet for one irredundant expression remains open. Inspection found all four earlier source repairs in place. [All 36 Python replays exited zero](#tranche-44-checks). The last completed library audit covers tranche 21. A fresh build, axiom audit, kernel replay and render of the [updated TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 43. UNVERIFIED.** [Tranche 43](#tranche-43) addresses all four reported errors in CountOutput and SlotCorrect by inspection. The earlier ExtremaShadow error cleared on bakkie. The draft recovers every slot-conditioned size count from a prepared numeric grid by one exact division. The indexing bounds still assume a generator for each prefix. [All 35 Python replays exited zero](#tranche-43-checks). The last completed library audit covers tranche 21. A fresh build, axiom audit, kernel replay and render of the [updated TeX](preprints/hasse-jump-treewidth/paper.tex) await bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 56-page tranche 42 render at `498db6e48144`.

**PARTIAL, tranche 42. UNVERIFIED.** [Tranche 42](#tranche-42) addresses the sole reported failure in `ExtremaShadow` by inspection. The earlier `CountDistinct` and `ExtremaSides` errors cleared on bakkie. The draft compiles signed extrema tables for a supplied expression and bounds the size and evaluation time of prepared programs for the histogram, jump number and private-leaf grids. [All 34 Python replays exited zero](#tranche-42-checks). The last completed library audit covers tranche 21. A fresh build, axiom audit, kernel replay and render of the [updated TeX](preprints/hasse-jump-treewidth/paper.tex) are pending on bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 54-page tranche 41 render at `d8575eb3914c`.

**PARTIAL, tranche 41. UNVERIFIED.** [Tranche 41](#tranche-41) addresses both bakkie diagnostics in `CountDistinct` and `ExtremaSides` by inspection. The draft constructs the full signed program and bounds prefix histograms, ranking and recovery from binary input, including queries by cardinality from the order. [All 33 Python replays exited zero](#tranche-41-checks). The last completed library audit covers tranche 21. A fresh build, axiom audit, kernel replay and render of the [current TeX](preprints/hasse-jump-treewidth/paper.tex) are pending on bakkie. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 52-page tranche 40 render at `6f36414a4bec`.

**PARTIAL, tranche 40. UNVERIFIED.** [Tranche 40](#tranche-40) replaces the failing `RankCache` proof by inspection. The draft bounds generation of the minimal cover window, the ordered rows and all requested score flags from binary input. The time bound for full queries still depends on a signed arithmetic emitter. [All 32 Python replays exited zero](#tranche-40-checks). The last completed library audit covers tranche 21. The new Lean code and audit await a fresh build, axiom check and kernel replay on bakkie. The [TeX](preprints/hasse-jump-treewidth/paper.tex) is current. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator's 49-page tranche 39 render at `15a1e68fd49b`. A new render is pending.

**PARTIAL, tranche 39. UNVERIFIED.** [Tranche 39](#tranche-39) addresses all six named error sites in `CountTerms` and `ExtremaTable` by inspection. It drafts full score histograms, a least spanning set of scores and indexing within a requested score. The time bounds for these operations assume a prepared program. [All 30 Python replays exited zero](#tranche-39-checks). The last completed library audit covers tranche 21. A fresh coordinator build, axiom audit, kernel replay and [TeX](preprints/hasse-jump-treewidth/paper.tex) render are pending. The tracked [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the 48-page tranche 38 render at `da7306f56860`.

**PARTIAL, tranche 38. UNVERIFIED.** [Tranche 38](#tranche-38) addresses both reported `RankQueries` errors by inspection. It drafts a signed emitter and a time bound from the coded order and signed weights through prefix counts and indexing of distinct maximum-score feasible required subsets. [All 29 Python replays passed](#tranche-38-checks). The last completed library audit covers tranche 21. A fresh coordinator build, axiom audit, kernel replay and [TeX](preprints/hasse-jump-treewidth/paper.tex) render are pending. The tracked [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the 46-page tranche 37 render.

**PARTIAL, tranche 37. UNVERIFIED.** [Tranche 37](#tranche-37) addresses all four reported errors in the failed tranche 36 build by inspection. It drafts the generation of all numerical targets and root flags at Hasse treewidth and identifies a single candidate weak order per line. Emitting the signed instructions still needs a machine cost proof. [All 28 Python replays passed](#tranche-37-checks). The latest completed library audit covers tranche 21. A fresh coordinator build, axiom audit, kernel replay and [TeX](preprints/hasse-jump-treewidth/paper.tex) render are pending. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the 44-page tranche 36 render.

**PARTIAL, tranche 36. UNVERIFIED.** [Tranche 36](#tranche-36) addresses all five diagnostics from four targets in the failed tranche 35 build on bakkie. It drafts a reusable template for signed separator counts and bounds both directions of indexing from the prepared template. The cost of producing the template is open. [All 27 Python replays passed](#tranche-36-checks). The coordinator still needs to build the new head, check axioms, replay the kernel and render the [TeX](preprints/hasse-jump-treewidth/paper.tex). The last completed library audit covers tranche 21. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the 43-page tranche 35 render.

**PARTIAL, tranche 35. UNVERIFIED.** The tranche 34 build on bakkie failed at nine sites in five targets. [Tranche 35](#tranche-35) addresses all nine by inspection, then constructs signed programs for the pruned separator recurrence and bounds their encoded size. Generating the programs still needs a machine cost proof. [All 26 Python replays passed](#tranche-35-checks). A fresh build, axiom audit and kernel replay remain pending on bakkie. The latest completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 35. The tracked [PDF](preprints/hasse-jump-treewidth/paper.pdf) is the coordinator’s 41-page tranche 34 render.

**PARTIAL, tranche 34. UNVERIFIED.** The tranche 33 build on bakkie failed with 18 diagnostics across seven targets. [Tranche 34](#tranche-34) proposes source fixes for all 18 sites and drafts a cost bound for fixed-width arithmetic on supplied signed programs, including conditional indexing under integer weights. [All 25 Python replays passed](#tranche-34-checks). A fresh coordinator build, axiom audit and kernel replay remain pending. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 34. The tracked [PDF](preprints/hasse-jump-treewidth/paper.pdf) covers tranche 32.

**PARTIAL, tranche 33. UNVERIFIED.** The tranche 32 build on bakkie failed. [Tranche 33](#tranche-33) proposes repairs for all eight failed targets and bounds binary indexing and vertex recovery in terms of the cost of each prefix count. [All 24 Python replays passed](#tranche-33-checks). A fresh coordinator build, axiom audit and kernel replay remain necessary. The latest completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) includes tranche 33. The coordinator's [PDF](preprints/hasse-jump-treewidth/paper.pdf) covers tranche 32.

**PARTIAL, tranche 32. UNVERIFIED.** The coordinator's tranche 31 build failed. [Tranche 32](#tranche-32) addresses the reported sites by inspection and drafts a polynomial time bound for recovering a vertex list from a supplied slot word. [All 23 Python replays passed](#tranche-32-checks). The coordinator still needs to build and audit the new head on bakkie. The last completed library audit on record covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) is at tranche 32. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains at tranche 30.

**PARTIAL, tranche 31. UNVERIFIED.** [Tranche 31](#tranche-31) drafts a conversion from general directed DAG expressions to exact covers, indexing of feasible subsets by size and recovery of an optimal vertex list. All 22 Python replays passed. A fresh build and kernel audit on bakkie remain pending for the six-cycle repairs and tranches 23 through 31. The last completed library audit on record covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) is at tranche 31. The coordinator's [PDF](preprints/hasse-jump-treewidth/paper.pdf) is at tranche 30.

**PARTIAL, tranche 30. UNVERIFIED.** [Tranche 30](#tranche-30) drafts signed extrema tables on supplied Hasse expressions for cardinality counts and the jump value. All 20 Python replays passed. The cost bound is written only. The six-cycle repairs and tranches 23 through 30 await a fresh coordinator build and kernel audit on bakkie. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) is current. The PDF remains at tranche 22.

**PARTIAL, tranche 29. UNVERIFIED.** [Tranche 29](#tranche-29) drafts signed tables on the automatically selected separator schedule for conditioned size histograms and indexing optimal required subsets with integer weights. All 19 Python replays passed. The signed machine costs remain open. The earlier six-cycle repairs and tranches 23 through 29 await a fresh build and kernel audit on bakkie. The latest completed library audit is tranche 21. The TeX is current and the tracked PDF is still tranche 22.

**PARTIAL, tranche 28. UNVERIFIED.** [Tranche 28](#tranche-28) drafts a direct reduction from thin Hitting Set to a height-two order with a supplied linear expression on 8q+7 labels. It decodes a hitting assignment from an optimal extension on a yes-instance. All 18 Python replays passed. The previously reported six-cycle failure still needs a fresh check on bakkie, along with the full build and audit of tranches 23 through 28. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) awaits rendering. The PDF remains at tranche 22.

**PARTIAL, tranche 27. UNVERIFIED.** The coordinator reported a failed bakkie build at the tranche 25 head in `SixCycle.lean`. [Tranche 27](#tranche-27) addresses those sites, tightens the proposed width to 2t+1 and extends the conditional lower bound to finding an optimal list. The new projection recovers a minimum feedback vertex set. All 17 Python replays passed. Tranches 23 through 27 still need a fresh Lean build and audit. The last completed library audit covers tranche 21. The [TeX](preprints/hasse-jump-treewidth/paper.tex) awaits rendering and the PDF remains at tranche 22.

**PARTIAL, tranche 26. UNVERIFIED.** [Tranche 26](#tranche-26) drafts a conversion from an undirected Hasse expression to directed syntax on 4k labels, with a length bound, port capacity and indexing by label decisions. All 16 finite Python replays passed. Tranches 23 through 26 await Lean verification on bakkie. Tranche 21 remains the latest completed library audit. The TeX awaits rendering and the tracked PDF is from tranche 22.

**PARTIAL, tranche 25. UNVERIFIED.** [Tranche 25](#tranche-25) drafts a parsimonious transfer with a supplied deletion list and known optimum, signed counts and indexing of optimal required subsets, and a costed six-cycle reduction conditional on a directed feedback vertex set lower bound. All 15 Python replays passed. Tranches 23 through 25 await Lean verification on bakkie. Tranche 21 is the latest completed library audit. The current TeX awaits rendering and the tracked PDF is from tranche 22.

**PARTIAL, tranche 24. UNVERIFIED.** [Tranche 24](#tranche-24) adds a draft time bound for the complete weighted solver at actual Hasse treewidth, including all failed and successful guesses. The unweighted version returns the jump number and an optimal extension. Tranches 23 and 24 await verification on bakkie. The last completed library audit covers tranche 21. The TeX is current and the PDF remains at tranche 22.

**PARTIAL, tranche 23. UNVERIFIED.** [Tranche 23](#tranche-23) adds draft proofs for checking terminal splits, automatic schedule selection, the cost of the final weighted traversal, local signed transitions and the six-cycle objective and width. Guess testing still needs a cost proof. The last completed library audit is tranche 21. The current TeX is ahead of the tranche 22 PDF.

**Tranche 22.** [Tranche 22](#tranche-22) gives a written stack implementation and budget calculation. The Lean results are unchanged.

**Tranche 21.** [Tranche 21](#tranche-21) costs the region and interface updates at a padded fork and bounds the tables returned by recursive evaluation. The cost of the complete traversals remains open.

**Tranche 20.** [Tranche 20](#tranche-20) proves that the binary solver returns an optimal vertex list from a coded order, binary weights and a valid Hasse treewidth bound. It costs routing, padded leaves, padded child transfers and vertex output separately. The combined running time remains open.

**Tranche 19.** [Tranche 19](#tranche-19) proves the cost of a single separator search on natural indices, including padding and repeated augmentation. Recursive scheduling and the full treewidth time bound remain open.

**Tranche 18.** [Tranche 18](#tranche-18) verifies ordered mark generation, terminal lists, cut decoding, split checking and first-success selection. Polynomial cost of selection assumes a polynomial cut routine. The treewidth time bound remains open.

**Tranche 17.** [Tranche 17](#tranche-17) costs padded pattern generation, side screening, network construction and individual residual operations. The time bound for the complete treewidth algorithm remains open.

**Tranche 16.** [Tranche 16](#tranche-16) constructs a weighted recovery schedule by terminal cuts. The number of patterns per fork now depends only on width. The coded running time remains open.

**Tranche 15.** [Tranche 15](#tranche-15) constructs a binary schedule from a width bound and vertex listing and recovers an optimal weighted extension. The separator search still has a width-dependent exponent in n.

**Tranche 14.** [Tranche 14](#tranche-14) proves weighted vertex recovery on a binary schedule with at most n forks and bags of size at most 5(t+1)+1. Efficient construction and the width-only time bound remain open.

**Tranche 13.** [Tranche 13](#tranche-13) proves balanced separators, reduces exact search to parent choices and costs both certificate checkers. The full width-only algorithm remains open.

**Tranche 12.** [Tranche 12](#tranche-12) verifies width certificates, finds them by exhaustive search and proves a weighted join across different bags. The full width-only algorithm remains open.

**Tranche 11 (22 December 2026 UTC, Lean inputs at `a29a4b05fb`).** [Tranche 11](#tranche-11) recovers an optimal vertex list, costs schedule validation and constructs the forest and schedule from supplied highest bags and bag parents. The running time still depends on height.

**Tranche 10 (22 December 2026 UTC, Lean inputs at `db426e5a7b`).** [Tranche 10](#tranche-10) proves a full binary time bound for recovering an optimal bump vector on a supplied schedule. Its parameter is the schedule depth. Efficient vertex-list realization, validation cost and the headline treewidth algorithm remain open.

**Tranche 9 (22 December 2026 UTC, Lean inputs at `e08c71c7d4`).** [Tranche 9](#tranche-9) proves the weighted scheduled recurrence, recovers an optimal bump set, bounds the bit cost of scoring filtered candidates, tests optimum-family membership and costs the coded deletion list. The headline treewidth algorithm remains open.

**Tranche 8 (22 December 2026 UTC, Lean inputs at `e848b28ce4`).** [Tranche 8](#tranche-8) adds weighted exhaustive witness search, a binary accumulator bound, a costed automatic chain schedule, a certificate validator, source-batch cancellation, conditioned ranking, the pathwidth bound and the star-modulator construction. The headline algorithm remains open.

**Tranche 7 (22 December 2026 UTC, Lean inputs at `1f00963fc7`).** [Tranche 7](#tranche-7) includes cover construction in the time bound from the order matrix and replaces coded input size by vertex count. The result includes empty orders. The unweighted programme still requires a valid schedule.

**Tranche 6 (22 December 2026 UTC, Lean inputs at `bb07be42ad`).** [Tranche 6](#tranche-6) proves the path-block lemma in all three forms, including contraction, and equality of the nonnegative integer weighted objectives. The algorithm still computes an unweighted value. The height factor and uncosted preprocessing remain.

**Tranche 5 (22 December 2026 UTC, Lean inputs at `fe65f69389`).** Tranche 5 proves that a rooted decomposition of width at most `t` and height at most `h` gives a schedule with at most `h(t+1)` positions per bag. The execution bound on the resulting input still depends on height and excludes preprocessing (`run_of_decomposition`). Doubling bags proves the direct lift bound `2t+1` (`tw_liftCode`). The counting hardness implication now holds in Lean for Hasse treewidth in every cost model. See [Tranche 5](#tranche-5).

**Tranche 4 (22 December 2026 UTC, Lean inputs at `5609cb8d79`).** The bound on the number of states and a running time in a cost model are proved. A bag of `b` positions has at most `b^b 4^b` states (`HasseJump.length_allStates_le`), and every table of the programme on a schedule with at most `d` ancestors per vertex has at most `(d+1)^(d+1) 4^(d+1)` entries (`length_store_le`). The programme on coded inputs, with its universes of states computed, is the greatest number of bumps (`runSched_eq_maxBumps`), and in every cost model it runs in at most `C ((Q (d+2) + 1)(s+1))^E` steps, `Q (d+2) = (d+6)^(2d+8)`, so `2^{O(d log d)} · poly(s)`, where `d` is the depth of the elimination-forest schedule given with the input and `s` the size of the input (`runSched_time`); it is `FPTComputable` with that depth as parameter (`fpt_runSched`). The parameter is the depth of a supplied schedule, not the treewidth. Four modules, 280 declarations, 232 theorems; with the family 61 modules, 6,297 declarations, 4,582 theorems; fresh trust-zero build, audit and kernel replay pass. **Not yet proved:** the running time `2^{O(t log t)} poly(n)` in the treewidth `t` (the library has no tree decomposition), the nonnegative-weight variant, and the contraction form of the path-block lemma. See [Tranche 4](#tranche-4-the-number-of-states-and-the-running-time).

**Tranche 3 (head `36ebe13ee5`).** The programme is proved correct as a procedure. The four steps of its recurrence preserve the invariant of the tables (`HasseJump.init_correct`, `forgetTab_correct`, `arcStep_correct`, `join_correct`); the table at every position of a schedule of an elimination forest is correct for the arcs introduced in its tree (`store_correct`); and the programme's value on such a schedule of the covers of a finite strict order is the greatest number of bumps of a linear extension (`HasseJump.run_eq_maxBumps`: `run allStates (coversB lt) v0 S = maxBumps (R := lt) univ`). Two modules, 304 declarations, 248 theorems; with the family 57 modules, 6,017 declarations, 4,350 theorems; fresh trust-zero build, audit and kernel replay pass. **Not yet proved:** the bound `b^b 4^b` on the number of states, the running time `2^{O(t log t)} poly(n)` in a cost model, the nonnegative-weight variant, the contraction form of the path-block lemma, and the passage from a tree decomposition to a schedule (no tree decomposition in Lean). See [Tranche 3](#tranche-3-the-correctness-of-the-programme).

**Tranche 2 (head `74c483557f`).** The algorithm half was begun: the objective of the note's preorder dynamic programme is proved (the bump arcs of a dense position map are exactly a feasible selection; every feasible selection is below the bumps of a linear extension; the greatest size of a feasible selection is the greatest number of bumps), two labelings that agree on a bag glue (the join step of the recurrence), and the states and the recurrence of the programme are defined with the bridge between its positions and the elements. Four modules, 340 declarations, 259 theorems (the tranche-2 record below said 319; its per-module counts sum to 259, as its totals require); with the family 55 modules, 5,713 declarations, 4,102 theorems; fresh trust-zero build, audit and kernel replay passed. See [Tranche 2](#tranche-2-the-algorithm-side).

**Tranche 1.** The note's five Lean files pass a fresh trust-zero build and a kernel replay with the three standard axioms only, and its seven Python replays pass with the counts the PR body states. The note's counting direction is now proved end to end in the project library: for every finite strict order, the minimum-jump extensions of its two-level lift are as many as its linear extensions (`HasseJump.minJumpCount_lift`); the lift has height two, a known optimum (one jump fewer than elements) and a unique optimal bump set; its Hasse diagram has treedepth at most twice the original; the lift of a coded poset is computed in polynomial time in every cost model. Hence, in every cost model, counting the minimum-jump extensions of height-two posets in FPT time in the Hasse treedepth makes every problem of W[1] FPT, on the tree machine as well (`HasseJump.fpt_of_w1_of_minJump`, `fpt_of_w1_of_minJump_tree`), with no input besides the counting algorithm. The cost model and W[1] are those of [VERIFY-191.md](VERIFY-191.md) and gain no law. **Written only at the end of tranche 1:** the note's dynamic programme for the jump number and its running time, the width `2t+1` and the forest-modulator structure of the lift, the signed counting of feasible required-bump sets, the clique-width extensions and both ETH lower bounds. The Lean statement is parameterized by the treedepth; the treewidth formulation follows by `tw ≤ td`, a step not in Lean. See [Remaining gaps](#remaining-gaps).

[Paper](preprints/hasse-jump-treewidth/paper.pdf) · [TeX](preprints/hasse-jump-treewidth/paper.tex) · [Lean proof map](lean/docs/hasse-jump.md) · [Theorem](lean/MathProofs/HasseJump/Hardness.lean) · [The lift](lean/MathProofs/HasseJump/PairLift.lean) · [Parsimony](lean/MathProofs/HasseJump/Counting.lean) · [Covers](lean/MathProofs/HasseJump/Covers.lean) · [Treedepth](lean/MathProofs/HasseJump/Treedepth.lean) · [Codes](lean/MathProofs/HasseJump/Codes.lean) · [Bumps and positions](lean/MathProofs/HasseJump/Basic.lean) · [The steps](lean/MathProofs/HasseJump/Steps.lean) · [The schedule](lean/MathProofs/HasseJump/Run.lean) · [Audit](lean/HasseJumpAudit.lean) · [Research note](research/reports/2026-11-29-hasse-jump-treewidth/README.md)

## Statement check of the PR body

| Claim of the PR body | Status | Evidence |
|---|---|---|
| Deterministic $2^{O(t\log(t+2))}\operatorname{poly}(n)$ preorder dynamic programme finds an optimal linear extension for a poset of Hasse treewidth $t$, also with nonnegative binary bump weights | **Partly proved (tranches 2 to 21).** The objective is proved: the bump arcs of a position map are a feasible selection (`HasseJump.selOf_feasible`), every feasible selection is below the bumps of a linear extension (`feasible_realized`), and the greatest size of a feasible selection is the greatest number of bumps (`exists_feasible_of_maxBumps`, `cardRel_le_maxBumps`) — the path-block lemma in its labeling form. Gluing two labelings along a bag is proved (`exists_glue`). The states and the recurrence are defined (`State`, `allStates`, `init`, `forgetTab`, `join`, `arcStep`, `nodeTab`, `run`) with the position–element bridge (`cnt_codeL`, `stateOf_mem_allStates`, `codeL_mono`). The four steps preserve the invariant of the tables (`init_correct`, `forgetTab_correct`, `arcStep_correct`, `join_correct`), the table at every position of a schedule is correct for the arcs of its tree (`store_correct`), and without weights the programme computes the greatest number of bumps on a schedule of an elimination forest of the covers (`run_eq_maxBumps`). Tranche 4: at most `b^b 4^b` states on a bag of `b` positions (`length_allStates_le`); on coded inputs with the universes computed, the programme is the greatest number of bumps (`runSched_eq_maxBumps`) and runs in every cost model in `C ((d+6)^(2d+8) + 1)^E (s+1)^E` steps, FPT in the depth `d` of the supplied elimination-forest schedule (`runSched_time`, `fpt_runSched`). Tranche 6 proves the contraction form and weighted objective. Tranche 7 costs cover extraction and proves the value and time from the order matrix (`runOrder_correct`, `runOrder_time`). Tranche 8 adds a validator, a costed chain schedule and an exhaustive weighted witness search. Tranche 9 proves weighted value and exact bump-set recovery from the tables. Tranche 10 proves binary recovery in the same depth dependence, with weights included in the coded size (`Binary.answer_correct`, `Binary.answer_time`). Tranche 11 proves efficient vertex-list reconstruction, polynomial certificate checking and optimization from supplied decomposition data (`ForestSchedule.solve_correct`, `solve_time`). Tranche 12 adds exact exhaustive width search and a weighted join across different bags. Tranche 13 proves balanced separators and polynomial verification for matrix and pointer inputs. Tranche 14 proves width-bounded binary schedules with weighted recovery (`Frontier.width_recovery`). Tranche 15 implements the schedule and proves weighted recovery without a supplied decomposition (`Frontier.construct_recovery`). Tranche 16 removes the binomial search factor with bounded terminal cuts (`Frontier.terminalSchedule_recovery`). Tranche 17 costs padded screening and individual network and residual operations. Tranche 18 costs mark selection and split checking and reduces selection cost to residual cut cost. Tranche 19 discharges the residual cost hypothesis and costs the padding for one fork. Tranche 20 proves indexed schedule construction, binary evaluation and optimal recovery from the width promise, with local costs (Theorem 11.16). Tranche 21 costs ordered region updates and bounds retained tables (Theorem 11.17). The unverified drafts in tranches 23 and 24 target the width-only running time for automatic selection, traversal and output together (`automatic_time`, `jumpResult_bound`). The earlier costed schedule from a decomposition retains a height factor (`run_of_decomposition`). The audit runs the programme on six elimination-forest schedules and proves that each is a schedule to which the theorem applies, so that its values there are the greatest numbers of bumps. | Replay `jump-dp-replay.py`: 2,280 DP objectives against literal enumeration, 70 gadget cases, 76 pair-lift counts — passes. Audit `#eval`: three-chain 2, antichain 0, V 1, three-star 1, diamond 2, four-chain 3; coded four-chain with universes computed 3; `allStates 3` has 832 states ≤ 1,728. |
| Counting optimal extensions is #W[1]-hard under FPT Turing reductions at height two | **Proved**, in every cost model, with W[1] of #191; the reduction is a many-one reduction of the counting functions, so hardness under Turing reductions follows. | `fpt_of_w1_of_minJump`, `fpt_of_w1_of_minJump_tree` |
| … even with a known optimum | **Proved.** Every minimum-jump extension of the lift has $\lvert V\rvert-1$ jumps. | `jumps_minJumpExts_lift` |
| … and a unique optimal bump set | **Proved.** In every minimum-jump extension of the lift each lower copy is followed by its own upper copy. | `nextOf_minJumpExts_lift` |
| Two-level split is parsimonious | **Proved.** `minJumpCount (LiftRel (Covers lt)) univ = extCount lt univ`; on codes `minJumpCountCode (liftCode P) = P.count`. | `minJumpCount_lift`, `minJumpCountCode_lift`, `minJumpCount_map` |
| Preserves bounded Hasse treedepth | **Proved**: at most twice. | `treedepthLE_lift`, `td_liftCode` |
| Preserves bounded Hasse treewidth | **Proved** for the coded lift, at most `2t+1`. | `tw_liftCode` |
| Preserves bounded pathwidth and forest modulators | **Proved** for pathwidth and deletion to stars. The lift has pathwidth at most `2t+1` and deleting both copies leaves trees of diameter at most five. Tranche 25 adds an **UNVERIFIED** transfer from counting with supplied star deletion, including the optimum as input. The source hardness theorem from #194 remains open. | `pw_liftCode`, `star_modulator_lift`, `coded_modulator`, `pts_liftWithDeletion`. Draft `Modulator.extensions_of_minJump` and 127,329 finite queries. |
| Bipartite ETH lower bound attributed to Philip–Vågset and separate six-cycle derivation | **PARTIAL, UNVERIFIED.** Tranche 27 revises the objective and width proofs after the failed tranche 25 build. The proposed reduction costs either output and assumes the source lower bound in the same cost model. The formal ETH implication for the source remains open. | `SixCycle.width`, `optimal_image`, `Instance.recover`, `runs_feedback`, `runs_extract`, `fast_iff_binary`, `binary_lower`. The four six-cycle replays include 127 direct jump optima and 1,561 projections. |
| ETH lower bound with supplied linear expressions | **PARTIAL, UNVERIFIED.** [Tranche 28](#tranche-28) drafts the direct thin-set construction, height, objective, decoder and both readings of the expression. The cost calculation assumes polynomial overhead. The formal source hardness and machine costs remain open. | `Thin.reduction`, `hits_iff_jumps`, `hits_iff_assignment`, `expression_spec`, `one_call`. The replay checked 920 inputs and 1,840 expressions. |
| Lean checks rational join gluing | **Verified.** | `JumpPreorderGlue.lean`, 4 theorem queries, standard axioms |
| Full exact height-two optimal-order bijection | **Verified.** `JumpPairLift.orderEquiv` is a bijection between dense position maps respecting `P` and dense maximum-bump orders of the lift. It speaks about position maps; new in the library: position maps and list extensions are inverse readings of the same extensions (`extPosEquiv`, `card_extPos`, `bumpPosEquiv`). | `JumpPairLift.lean`, `JumpPairLift.Dense` |
| Triple lift | **Verified, but it proves no bijection and no counting theorem**: bump bound, packed equivalences and the order reading only. The PR body's "triple lift" is not used by any headline claim. | `JumpCountingLift.lean` |
| Replays 2280 DP objectives, 5450 required-edge subsets, 76 pair-lift counts, C6 checks | **Run, all pass**, and the counts are as stated: 2,280; 5,450 on 408 posets (and 456 triple lifts); 76; 70. | 20 December 2026, 07:28–07:31 UTC |
| Signed rank projection counts feasible required-bump subsets | **PARTIAL, UNVERIFIED.** [Tranche 38](#tranche-38) drafts signed preparation, maximum-score prefix counts and both directions of indexing, including schedule search. Full score-window generation remains open. | `Targets.template_eq`, `count_template`, `indexed_spec`, `template_time`, `prefix_time`, `indexed_time`. The [finite checks](#tranche-38-checks) cover 107,228 prefix counts and 4,713 valid indices. |
| Clique-width extension | **PARTIAL, UNVERIFIED.** [Tranche 26](#tranche-26) drafts the directed 4k construction with the original cuts, at most L(4k+1)² instructions, port bounds and separation and indexing by expression decisions. The earlier standalone checks cover the two-profile and port lemmas and the extrema tests. Efficient optimization and counting remain open. | `Clique.orient_correct`, `convert_cuts`, `dag_ports`, `questions_separate`, `annotation_inverse`. The new replay checked 817 conversions and 1,100 directed presentations. |

One repair to the note: `JumpCountingLift.lean`, line 155 (`packedPos`), used `tac1 <;> tac2` where `;` suffices, which the `unnecessarySeqFocus` linter reports; under `-DwarningAsError=true` the file failed to build. The `<;>` was replaced by `;`; no proof changed. The note's own `check.sh` does not use that flag and passed before. The note's `check.sh` builds with `lake env lean` without `--trust=0`; the build below adds it.

The replays were read before running: none writes files, opens network connections or starts processes. They were run once, in the note's directory, with `timeout 1200 python3 <script>`; the slowest took 2 min 39 s (`jump-clique-extrema-replay.py`), the others under 15 s.

## What the kernel checked

```lean
HasseJump.fpt_of_w1_of_minJump (M : CostModel)
    (hmin : FPTComputable M heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    FPTComputable M posets (fun P : Poset => P.code.count)

HasseJump.fpt_of_w1_of_minJump_tree
    (hmin : FPTComputable treeModel heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    ∀ P, W1 treeModel P → FPT treeModel P
```

The [audit](lean/HasseJumpAudit.lean) restates the definitions by `rfl` and `Iff.rfl`: bumps of a list, jumps, dense position maps, the lift, packed orders, the bump set, the greatest number of bumps, the minimum-jump extensions and their count, covers, `minJumpCountCode`, the code of the lift, the problem `heightTwoTd`, and `FPTComputable` with its bound written out. It restates the parsimonious lift, the known optimum, the unique bump set, the height and treedepth bounds, the polynomial-time construction and the corollary with its conclusion `∀ P, W1 M P → FPT M P`.

* **Bumps and jumps** ([Basic.lean](lean/MathProofs/HasseJump/Basic.lean)). `bumps lt w` counts the consecutive pairs `a, b` of `w` with `lt a b`. `jumps lt w = w.length - 1 - bumps lt w`. The minimum-jump extensions of a set are its extensions with the most bumps; this is the set of extensions with the fewest jumps (`mem_minJumpExts_iff_jumps`).
* **Two readings of an extension.** The library counts extensions as lists. A list without repetitions gives its index map (`posUnder`); a dense position map places a list (`listUnder`). The two are inverse on extensions, so the dense position maps respecting `lt` are as many as the extensions (`card_extPos`). The bumps of a list without repetitions are counted by the elements whose successor is above them (`bumps_eq_card_filter`), which for an extension of the whole type is the size of its bump set, the object the note's files count (`bumps_eq_card`). Extensions with `k` bumps are in bijection with the dense position maps with `k` bumps (`bumpPosEquiv`).
* **The lift** ([PairLift.lean](lean/MathProofs/HasseJump/PairLift.lean)). `LiftRel P` relates `(a, false)` to `(b, true)` when `a = b` or `P a b`. It is a strict order of height at most two for every `P` (`liftIsStrictOrder`, `liftHeightTwo`, `heightLE_lift`) and its covers are its steps (`covers_lift`). The note's `orderEquiv` is re-proved with the rank of a vertex taken as its number of predecessors, so that no order instance is needed (`packedOfMaxOrder`).
* **Parsimony** ([Counting.lean](lean/MathProofs/HasseJump/Counting.lean)). `maxBumps_lift`: the lift of the covers of a strict order has at most `|V|` bumps and some extension attains them, so the minimum-jump extensions are exactly the orders with `|V|` bumps; `minJumpCount_lift` composes the three bijections. `jumps_minJumpExts_lift` and `nextOf_minJumpExts_lift` give the two extra properties of the headline.
* **Covers** ([Covers.lean](lean/MathProofs/HasseJump/Covers.lean)). In a finite strict order every comparison is a chain of covers (`transGen_covers`, by induction on the number of elements in between), so a list of the whole type without repetitions places every smaller element before every larger one as soon as it places every cover before the element it covers (`pairwise_covers_iff`), and the extensions of the order and of its cover relation coincide (`exts_covers`, `extCount_covers`). This is what lets the reduction lift the cover relation and keep the Hasse diagram small.
* **Treedepth** ([Treedepth.lean](lean/MathProofs/HasseJump/Treedepth.lean)). `liftForest` turns an elimination forest of depth `d` for a graph into one of depth `2d` for the lift of every relation inside the graph. Each path from a root visits the lower copy before the upper copy of the same vertex. A nonroot lower copy has the upper copy of the original parent as its parent. Thus the ancestor chains follow those of the original forest (`anc_lift_true`). Every graph on a finite type has treedepth at most its number of vertices (`treedepthLE_card`, by the forest that links each index to its predecessor), so `td_liftCode` bounds the treedepth of the coded lift by twice the treedepth of the coded order.
* **Codes** ([Codes.lean](lean/MathProofs/HasseJump/Codes.lean)). `liftCode P` has `2N` elements, the copies of `v` being `2v` and `2v + 1` (`copy`, `copyE`), and its entries are decided by the parities of the indices and a cover bit read from the matrix (`liftCode_eq_ofRows`, `isCoverB_eq`). Minimum-jump counts commute with relabeling (`minJumpCount_map`), so the coded lift is parsimonious (`minJumpCountCode_lift`), a poset (`liftCode_isPoset`), of height at most two (`height_liftCode`) and of Hasse treedepth at most twice the original (`td_liftCode`). `pts_liftCode` and `pts_liftPoset` prove the construction polynomial in every cost model from the laws of the cost model, which gain no law: entries are read from the rows with defaults (`pts_entry`), a cover bit is a conjunction with the negation of a disjunction over a range (`pts_anyB`), the rows are two mapped ranges, and a code is assembled from a list of rows (`pts_ofRows`).
* **The corollary** ([Hardness.lean](lean/MathProofs/HasseJump/Hardness.lean)). `heightTwoTd` is the parameterized problem of the posets of height at most two, with the Hasse treedepth as parameter and the number of elements as size. `fpt_of_w1_of_minJump` composes: the lift in polynomial time (`pts_liftPoset`), its parameter at most `2 (td + h)` (`heightTwoTd_param`), its size at most twice the original (`heightTwoTd_size`), the count of the order equal to the count of the lift, and the time bound carried along a map with polynomial time, bounded parameter and bounded size, with the monotone majorant `sup f` of the bound in place of the bound. The resulting bound is `(C' + sup f (2k) · 3^c) · (|P| + 1)^(c' + c)` with `k = td + h`. Composing with `HasseTreedepth.Param.fpt_of_w1`, whose only input is the counting algorithm, gives `∀ P, W1 M P → FPT M P`.

## Remaining gaps

**G1 (draft complete for the solver, verification pending). The algorithm.** The [tranche 23 drafts](#tranche-23) cover schedule selection and the final call on accepted inputs. The [tranche 24 drafts](#tranche-24) charge that selection, including partial failures, and compose both time bounds. The proposed functions take only the coded order and, for the weighted case, a matrix of binary weights. Proved in tranches 2 to 4: the path-block lemma in its labeling form (the objective), gluing along a bag (the join step), the states and the recurrence as definitions, the bridge between the programme's positions and the elements, the preservation of the invariant `Correct` by `init`, `forgetTab`, `join` and `arcStep`, `run = maxBumps` on a schedule of an elimination forest of the cover graph, without weights; the bound `b^b 4^b` on the number of states (`length_allStates_le`) and on the tables (`length_store_le`); and, in every cost model, the time `C ((d+6)^(2d+8) + 1)^E (s+1)^E` of the programme on coded inputs with its universes computed, FPT in the depth `d` of the supplied schedule (`runSched_time`, `fpt_runSched`), with its value the greatest number of bumps (`runSched_eq_maxBumps`). The audited schedule bound still depends on depth. The new solver searches and evaluates a schedule internally. [Tranche 50](#tranche-50) drafts explicit tree decomposition output and its measured width within the proposed time. [Tranche 60](#tranche-60) checks received extensions and postorder bags and charges production of both reports. [Tranche 61](#tranche-61) drafts a polynomial machine bound for checking an arbitrary bag tape, a bound for checking both reports and short witnesses attaining the least width. [Tranche 63](#tranche-63) drafts exact minimum width in time polynomial in $3^n+n$ and a cutoff preserving the parameterized bound. Obtaining exact width within that bound on every input remains open. Tranche 21 bounds returned table sizes and costs the padded fork through child interface construction. Tranche 20 proves correctness of the recursive coded solver and costs the individual routing and table operations and final output. Tranche 19 costs the entire natural-index split search at one fork. Tranche 18 adds ordered marks, terminal lists, split checking and conditional first-success search. Tranche 17 costs padded generation and screening, network construction and individual search operations. Tranche 16 reduces each split to 3^(4(t+1)+1) terminal patterns with bounded cut search. Tranche 15 constructs these schedules by searching for separators and flooding from marks. Tranche 14 proves the full weighted recurrence and vertex recovery on existentially supplied binary schedules with a width-only bag bound. Tranche 13 gives balanced separators from a witness, exhaustive parent search and costed verification. Tranche 12 gives exhaustive search, width validation via an ancestor matrix and a local weighted transfer between bags. Tranche 11 includes the forest and schedule from supplied highest bags and bag parents, binary optimization through vertex-list output, and a separately costed schedule validator. Tranche 10 proves the binary runtime through bump-vector output on a supplied valid schedule. Tranche 9 proves the scheduled weighted programme, recovery of an optimal bump set and bit costs for the arithmetic on filtered candidates. Tranche 6 proves contraction and the weighted objective. Tranche 7 includes cover preprocessing and bounds the input size by 12(n+1)³.

**G2 (PARTIAL, tranches 51–55 and 62 UNVERIFIED).** The two-level lift doubles bag sizes for treewidth and pathwidth. The earlier structural result takes a list of $K$ deletions to stars to a list of $2K$ deletions to forests of component diameter at most five. [Tranche 25](#tranche-25) drafts the parameterized counting implication including the numerical optimum and forced private pairs. [Tranche 51](#tranche-51) generalizes the forest proof, gives diameter four for consistently oriented stars and builds the query from item data. [Tranche 52](#tranche-52) identifies the labelled oracle and recovers clique counts using PR #194. [Tranche 53](#tranche-53) drafts the machine costs from the matrix to exact division. [Tranche 54](#tranche-54) bounds all work outside the exact counter independently of its running time and uses just divisibility bits for decision. [Tranche 55](#tranche-55) drafts the classification of counting cliques via bounded-width weighted CNF and extends the exact oracle reduction to that class. The class uses the parameter bounds of PR #191. The reductions to the jump problems still need the joint check against the pinned companion. [Tranche 60](#tranche-60-checks) extends that audit to the 118 local imports used by the joint proof. [Tranche 62](#tranche-62) adds exact transcript costs and a reduction to residues modulo input primes. The joint audit now covers 121 local imports, 30 companion imports and 20 joint proofs.

**G3 (closed).** `tw_le_td` and `fpt_of_w1_of_minJump_tw` give the treewidth implication for counting in every cost model.

**G4 (partial).** Signed cancellation, optimum membership and ranking on supplied filtered families are proved. Tranche 23 drafts local signed transitions and the six-cycle objective and width. [Tranche 25](#tranche-25) drafts signed reference counts for arbitrary partial assignments, query-based indexing and the coded six-cycle time transfer. [Tranche 26](#tranche-26) drafts the 4k orientation lemma, expression size and cut preservation, port capacity and separation and indexing of feasible selections by flags and label pairs. [Tranche 27](#tranche-27) revises the failed six-cycle draft, projects witnesses onto maximum induced DAGs, sharpens the width to 2t+1 and states the conditional time bounds for both output formats with an explicit binary exponent. [Tranche 28](#tranche-28) gives the direct thin Hitting Set construction, supplied linear expressions and decoding. These drafts await verification. [Tranche 56](#tranche-56) drafts the implication from ETH to thin Hitting Set hardness in the formal model. [Tranche 57](#tranche-57) drafts the finite-state verifier for one annotated expression. [Tranche 58](#tranche-58) drafts the bijection, counting and indexing in named annotation order. [Tranche 59](#tranche-59) drafts finite operations, grouped histograms and a bound on candidate transitions. [Tranche 62](#tranche-62) drafts a shared numerical program, bounds its size and charges its histogram, optimum and indexing queries after preparation. [Tranche 64](#tranche-64) drafts minimum-palette expression finding, shortest tapes and machine costs for jump queries from the order. Remaining work includes verification of these drafts and the signed and clique-width algorithms, a machine bound for generating the shared annotation program, fixed-parameter expression finding and fast arbitrary-weight queries for the DAG route. The #194 dependency of the separate modulator route is in G2.

[Tranche 29](#tranche-29) drafts signed separator tables for conditioned counts and integer-weight optima. [Tranches 30](#tranche-30) and [31](#tranche-31) draft signed extrema tables, conversion of directed DAGs to covers and indexing by slot queries. [Tranche 32](#tranche-32) costs decoding a supplied word through vertex output. [Tranche 33](#tranche-33) conditions binary indexing and vertex recovery on the cost of a prefix count. [Tranche 34](#tranche-34) costs evaluation of supplied signed count programs and gives an indexing bound conditional on their generation for each prefix. [Tranche 35](#tranche-35) constructs the pruned separator programs and bounds their encoded size. [Tranche 36](#tranche-36) shares a template across all prefixes and bounds the indexing time after preparation. [Tranche 37](#tranche-37) costs the numerical traversal, target lists and root fields and reduces the weak-order scan to one candidate per row. [Tranche 38](#tranche-38) adds the signed score tests, local masks, paired instructions and end-to-end time bounds for the pruned separator algorithm. [Tranche 39](#tranche-39) generates shared full-window programs and the least spanning score set, with histogram and indexing bounds after preparation. [Tranche 40](#tranche-40) generates the cover window, rows and flags. [Tranche 41](#tranche-41) drafts the remaining signed instruction costs and derives end-to-end bounds for score and size queries. [Tranche 42](#tranche-42) compiles extrema tables on a supplied clique-width expression and bounds the evaluation of prepared packets for size histograms, jump optimization and private-leaf grids. [Tranche 43](#tranche-43) drafts binary extraction of all conditioned counts and reduces slot indexing and optimal vertex output to generating a grid with the requested size at each prefix. [Tranche 44](#tranche-44) generates and normalizes the expression grid and selects the optimal size from the first cell. [Tranche 45](#tranche-45) compiles a single anonymous tape into a numerical packet. [Tranche 46](#tranche-46) drafts the local generation bound and the resulting bounds for supplied directed expressions. [Tranche 47](#tranche-47) charges orientation of an undirected expression and reads the index back from the actual bumps of the returned list across presentations. [Tranche 48](#tranche-48) computes strict paths from a supplied DAG expression and charges conversion, counting, indexing and optimal list recovery in its original palette bound. [Tranche 49](#tranche-49) charges the thin Hitting Set query and decoders for supplied linear expressions. [Tranche 50](#tranche-50) derives the feedback number premise and transfers the same source assumption to both jump tasks, including orders supplied with a path decomposition. All these drafts await verification.

[Tranche 66](#tranche-66) adds signed optimum indexing to the [weighted expression tables](#tranche-65). The draft [query costs](lean/MathProofs/HasseJump/WeightedPacketTime.lean) depend on the supplied numerical packet. Generation time and fixed-parameter guarantees for general weights remain open.

**G5 (closed). Counting minimum-jump extensions is hard at height two, with the known optimum and the unique optimal bump set.** `fpt_of_w1_of_minJump`, `jumps_minJumpExts_lift`, `nextOf_minJumpExts_lift`.

Outside the headline and not checked: the running time of the replays as evidence for the written algorithms (they are enumerated checks on small inputs), and the novelty of the two-level lift, for which no firstness is claimed. Prior art found on 20 December 2026 by two web searches: Dittmer and Pak, counting linear extensions of posets of height two is #P-complete (arXiv:1802.06312); Eiben, Ganian, Kangas and Ordyniak, counting linear extensions is fixed-parameter intractable in the treewidth of the cover graph (ESA 2016); the arboreal jump number (arXiv:2209.01270) is a different problem. Both are cited in the paper.

## Provenance and integration

Incoming draft [#196](https://github.com/derekblair/math-proofs/pull/196) at `828b529b1b` adds one directory, [research/reports/2026-11-29-hasse-jump-treewidth](research/reports/2026-11-29-hasse-jump-treewidth/), with the note (`README.md` and four Markdown files), five Lean files, `check.sh` and seven Python replays. Merge `59ad56754c` first brought in master `0129199622` without conflicts. The note's Markdown, `check.sh` and replays are unchanged; its `README.md` gains Section 8 (verified status) and two corrected sentences; `JumpCountingLift.lean` has the linter repair; `Jump196Audit.lean` is added to the directory as the audit of the five files.

Tranche 1 added seven modules under [lean/MathProofs/HasseJump/](lean/MathProofs/HasseJump/), the umbrella [HasseJump.lean](lean/MathProofs/HasseJump.lean), one import in `lean/Mathproofs.lean`, the audit [HasseJumpAudit.lean](lean/HasseJumpAudit.lean), the proof map [hasse-jump.md](lean/docs/hasse-jump.md), the paper with its README under [preprints/hasse-jump-treewidth/](preprints/hasse-jump-treewidth/), one entry in `CONTENTS.md`, and this record.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Basic` | 427 | 88 | 70 | bumps, jumps, successors, dense position maps; lists and position maps as inverse readings of extensions; bumps as a bump set |
| `PairLift` | 391 | 68 | 59 | the two-level lift: strict order of height two, covers are steps, bump bound, packed orders, the bijection |
| `Covers` | 129 | 17 | 15 | comparisons are chains of covers; extensions of the order and of its covers coincide |
| `Counting` | 267 | 45 | 39 | minimum-jump extensions, the parsimonious lift, known optimum, unique optimal bump set |
| `Treedepth` | 181 | 29 | 24 | the lift of an elimination forest, height of the lift |
| `Codes` | 522 | 76 | 61 | relabeling, `treedepthLE_card`, the coded lift and its properties, the polynomial-time construction |
| `Hardness` | 113 | 17 | 13 | the problem `heightTwoTd`, the lift in polynomial time, the corollary and its tree-machine form |
| `HasseJump` (umbrella) | 7 | 0 | 0 | imports |

Every declaration of the seven modules is inside `namespace HasseJump`, including the `Fintype` instances of `Basic.lean` (`extPosFintype`, `bumpPosFintype`) and the `DecidableRel` instances of `Covers.lean` and `Codes.lean`, so the tranche adds no root-level name and no name to a namespace of Mathlib. The development compiles, one process at a time, ran before the final build without the lock: the 44 `HasseTreedepth` modules into scratch (19 December 2026, 19:02–19:06 UTC), then the seven new modules and the audit as they were written, then the note's six modules.

## Fresh build, audit and replay

Verified on nibbles, 20 December 2026 UTC, from 09:27:34 to 10:13:35, on the sources at head `9d75bddad631b727f682a507822b503417028662`; the commits made after the run change no Lean input. **Lock.** The global `/tmp/math-lean-build.lock` was held by another lane when the run was ready at 08:27:05 UTC. The run waited for it, without a private fallback, and acquired it at 09:27:34 UTC, after 60 minutes 29 seconds. The fresh builds, the audits and the two replays held it from 09:27:34 to 10:13:35 UTC and released it; it was free at the next probe. Before each step this run waited for at least 8 GiB of available memory, since other lanes hold swap full and available memory is the guard. The smallest sample of available memory at a check was 21,916,296 kB; the gate never waited. The free space on the root filesystem was 160,106,082,304 bytes when the lock was acquired and 160,199,761,920 bytes at the end, above the 100 GiB floor. Build outputs went to session scratch under `~/projects/math/working/scratch-196/`. The note's `check.sh` was not run as a script; its steps were, with `--trust=0` and `-DwarningAsError=true`, from fresh copies. Local verification was independent of GitHub Actions.

Earlier uses of the lock by this lane, for the record: on 19 December 2026 a first invocation acquired the lock at 18:58:33 UTC and released it at 19:00:15 UTC without compiling anything (a units error in the memory gate of the first version of the build script); a second acquired it at 19:17:41 UTC and built the note's five files until 19:31:59 UTC, which is when `JumpCountingLift.lean` failed under `-DwarningAsError=true` (the linter repair above). The paper was built twice with Tectonic 0.17.0 outside the lock; it is not a Lean build.

1. Used elan Lean 4.35.0 (`leanprover--lean4---v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on nibbles. All nine of its dependency checkouts matched `lean/lake-manifest.json` and were clean. They hold 9,049 dependency `.olean` files; the SHA-256 of the sorted list of their per-file SHA-256, taken relative to the packages directory, was `5ee8ada5ce03c010a5a3df1e98cd3ad61f0bed5d1634413713ea0fcf7878acb4`.
2. Copied the 51 library modules and the audit, and the note's five files and their audit, into fresh directories. Compiled the library from an empty output tree in import order, in 52 invocations, with only that tree added to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R SRC -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. The 52 module logs were empty except the audit's two lines; the 52 modules took 124.0 seconds in total. The slowest module, `BuildGadget`, took 8.80 s; the largest peak memory was that of `BuildGadget`, 3,340,172 kB. The new modules took 1.33 s (`Basic`), 1.28 s (`PairLift`), 0.85 s (`Covers`), 1.01 s (`Counting`), 0.86 s (`Treedepth`), 1.48 s (`Codes`) and 1.32 s (`Hardness`), with peaks of 1,883,832 kB, 1,885,984 kB, 1,869,496 kB, 1,882,068 kB, 1,880,248 kB, 2,006,680 kB and 3,227,748 kB; the audit took 1.52 s with a peak of 3,227,528 kB. Every copied input was compared byte for byte with the worktree after the run.
3. Compiled the note's five files and their audit from an empty output tree, in 6 invocations, with the same flags, each file as a module under the note's directory as root. They took 704.7 seconds in total, since each imports all of Mathlib: `JumpPreorderGlue` 117.8 s, `JumpPairLift` 135.0 s, `JumpCountingLift` 110.5 s, `HasseTwoProfiles` 106.5 s, `JumpCliqueExtrema` 112.6 s, `Jump196Audit` 122.2 s; the largest peak was that of `HasseTwoProfiles`, 3,984,704 kB. The five files' logs contain their 29 `#print axioms` lines only; all name subsets of `[propext, Classical.choice, Quot.sound]`.
4. Ran `lean --trust=0 -s 65536 -DwarningAsError=true` on the library audit (as the module `HasseJumpAudit`). It passed at 09:29:39 UTC. The library modules make no explicit `#print axioms` queries; the audit makes one `collectAxioms` sweep over every declaration of the 51 modules, private ones included, rejecting any axiom outside `[propext, Classical.choice, Quot.sound]` and counting modules, declarations and theorems per module. Its computability check printed `bumps [1,2,3] = 2, [2,1,3] = 1, [3,2,1] = 0; lift rows of 0 < 1: 4 rows of 4; cover bits of 0 < 1 < 2: true true false`.
5. Ran `leanchecker --fresh -v HasseJumpAudit`. It imports the umbrella and the Hasse-treedepth family and replays every constant of its import closure, Mathlib included, into an empty kernel environment. The replay passed at 09:45:32 UTC with exit 0, after 248.7 seconds. A replay of the nonexistent module `MathProofs.HasseJump.Missing` was refused with exit 1.
6. Ran `leanchecker --fresh -v Jump196Audit`. It imports the note's five files and replays their import closure, which is all of Mathlib. The replay passed at 10:13:33 UTC with exit 0, after 1,681 seconds (28 minutes). A development replay of the same audit, on the same sources, had passed outside the lock between 08:25:36 and 09:02:49 UTC (37 minutes, beside other lanes' builds).

| Note modules (import closure: all of Mathlib) | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| `JumpPreorderGlue`, `JumpPairLift`, `JumpCountingLift`, `HasseTwoProfiles`, `JumpCliqueExtrema` | 5 | 135 | 112 |

```text
modules=5 declarations=135 theorems=112 axioms=#[propext, Classical.choice, Quot.sound]
```

| Project modules in the import graph of `HasseJumpAudit` | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| The seven `HasseJump` modules | 7 | 340 | 281 |
| The 43 `HasseTreedepth` modules they import (unchanged from #191) | 43 | 5,033 | 3,562 |
| With the `HasseJump` umbrella | 51 | 5,373 | 3,843 |

```text
modules=51 declarations=5373 theorems=3843 axioms=#[propext, Classical.choice, Quot.sound]
```

The seven modules, the umbrella and the audit (2,245 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration; the word `axiom` occurs in the audit's sweep and in docstrings. The note's five files (896 lines) likewise; the word `admit` occurs in a docstring of `JumpCliqueExtrema.lean` ("the three remaining rectangles admit independent empty-safe extremum tests"). The verification changes pass `git diff --check`.

## Tranche 2: the algorithm side

Four modules under [lean/MathProofs/HasseJump/](lean/MathProofs/HasseJump/), all in `namespace HasseJump`, imported by the umbrella [MathProofs/HasseJump.lean](lean/MathProofs/HasseJump.lean) (`Selection` and `Glue` before `PairLift`; `Program` and `Correct` after it). They add no law to the cost model and no name to a namespace of Mathlib.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Selection` | 899 | 117 | 106 | selections, labelings, feasibility; `selOf_feasible`, `feasible_realized`, `exists_feasible_of_maxBumps`, `cardRel_le_maxBumps` |
| `Glue` | 297 | 54 | 47 | `lvl`, `base`, `off`; `exists_glue` |
| `Program` | 383 | 99 | 48 | `State`, `Table`, `Schedule`, `vecs`, `allCodes`, `allStates`, `forgetTab`, `join`, `arcStep`, `arcsFold`, `nodeTab`, `isChild`, `store`, `run` |
| `Correct` | 372 | 70 | 58 | `codeL`, `inBits`, `outBits`, `stateOf`; `cnt_codeL`, `cnt_codeL_append`, `codeL_mono`, `stateOf_mem_allStates`; `Real`, `Correct` |
| Total | 1,951 | 340 | 259 | |

The code of a *state* on a bag of `b` positions is a self-consistent list `g` (`g p` counts the positions weakly below `p`) with one selected incoming and one selected outgoing bit per position; `allStates b` is their universe (`(b+1) ^ b` candidate codes, `4 ^ b` bit pairs). A *schedule* lists every vertex with its ancestor chain from the root, children before parents; `nodeTab` joins the forgotten tables of the children and introduces the arcs between the vertex and its ancestors; `run` folds over the schedule and sums the maxima at the roots.

**What is proved.**
* *The objective* ([Selection.lean](lean/MathProofs/HasseJump/Selection.lean)). A selection `S` is feasible for `cov` when `S ⊆ cov`, at most one selected arc enters and one leaves every element, and some `lam` is equal on the selected arcs and strictly increasing on the others (`Feasible`, `LabelOk`). For the covers of a strict order, the bump arcs of a dense position map respecting the order are feasible (`selOf_feasible`): the labeling subtracts from every position the number of bump arcs ending at or before it, and along an unselected cover the positions grow by more than that number, since otherwise the cover would contain an intermediate element or would itself be a bump. A feasible selection is below the bumps of a linear extension (`feasible_realized`): the extension lists the levels of a labeling in increasing order, each level by `chainList`, which puts a minimal element first, alone or with its successor, each selected arc consecutive. So the greatest size of a feasible selection is the greatest number of bumps (`exists_feasible_of_maxBumps`, `cardRel_le_maxBumps`).
* *Gluing* ([Glue.lean](lean/MathProofs/HasseJump/Glue.lean)). Two labelings with the same levels on a bag `B`, on regions meeting only in `B`, glue to a labeling that orders each region as its own labeling does, ties included (`exists_glue`): every value `v` moves to `M · lvl v + off v`, the second side shifted by `N + 1` when its offset is positive.
* *The bridge* ([Correct.lean](lean/MathProofs/HasseJump/Correct.lean)). On a bag without repetitions the code of a labeling counts itself (`cnt_codeL`) and is one of the programme's codes, so the state of a selection with a labeling is one of the programme's states (`stateOf_mem_allStates`); the code orders the bag elements as the labeling does (`codeL_mono`); a code recomputed below a position is the code of the shorter bag (`cnt_codeL_append`, the `forgetTab` step); the selected bits are the selected arcs (`inBits_getD`, `outBits_getD`). `Real` and `Correct` state the invariant of the tables.

**What is not proved.** The four preservation lemmas (`init` for no arcs, `forgetTab`, `join` with `exists_glue`, `arcStep`), the composition over a schedule (`run = maxBumps` for a schedule that is an elimination forest of the cover graph), the bound `b^b 4^b` on the number of states and the running time in a cost model. During development the programme was run on elimination-forest schedules of the three-chain (2 bumps), the antichain (0), the V (1), the three-star (1), the diamond (2) and the four-chain (3), all as expected; these are enumerated checks, now in the audit, not a correctness proof. (Tranche 3 proves that each of the six schedules is a schedule to which `run_eq_maxBumps` applies.)

### Fresh build, audit and replay (tranche 2)

Verified on nibbles, 20 December 2026 UTC, from 18:23:07 to 18:34:18, on the sources at head `74c483557f374234d6104cb4c753c249c32d6224` (the record written after the run changes no Lean input). **Lock.** The global `/tmp/math-lean-build.lock` was free; the run acquired it at 18:23:07 UTC and released it at 18:34:18 UTC. A first invocation at 18:22:28 UTC copied the Hasse-treedepth modules into the wrong directory, failed on the first import and released the lock after compiling nothing. Before each step the run waited for at least 8 GiB of available memory; the smallest sample at a check was 21,400,664 kB; the gate never waited. The free space on the root filesystem was 158,319,161,344 bytes at the start and 158,119,419,904 bytes at the end, above the 100 GiB floor. Build outputs went to session scratch (`~/projects/math/working/scratch-196/f2/`). Local verification was independent of GitHub Actions.

1. Same toolchain (Lean 4.35.0) and Mathlib as tranche 1; the dependency checkouts are the same read-only ones: all nine at the revisions of `lean/lake-manifest.json` and clean. They hold 9,049 dependency `.olean` files; the SHA-256 of the sorted list of their per-file SHA-256, with paths as `packages/<name>/.lake/build/lib/lean/...` resolved relative to the packages directory, is `f9b770e2c57287256e4e11712eb850c7dbf0621ae2ceadaec586ec56badc84f0` in this run's convention (the tranche-1 record gives `5ee8ada5…` for the same files under its own listing; the two conventions were not reconciled, and the revisions above are the check that matters).
2. Copied the 55 library modules and the audit into a fresh directory. Compiled from an empty output tree in import order, in 56 invocations, with the flags of tranche 1. All 56 logs were empty except the audit's 15 output lines. The 55 modules took 161.5 seconds and the audit 16.1 seconds. The slowest modules were `WeftReduction` (10.74 s), `BuildGadget` (10.34 s) and `BuildWeftClique` (9.89 s); the largest peak memory was that of `BuildGadget`, 3,362,432 kB. The new modules took 2.57 s (`Selection`), 1.29 s (`Glue`), 1.20 s (`Program`), 1.23 s (`Correct`) and 1.19 s (umbrella), with peaks of 1,950,952 kB, 1,890,960 kB, 1,896,136 kB, 1,894,748 kB and 3,212,532 kB; the audit took 16.1 s with a peak of 3,252,036 kB. The copied inputs were compared byte for byte with the worktree after the run (56 files identical).
3. Ran the audit with `--trust=0 -DwarningAsError=true`: it passed at 18:26:20 UTC; its `collectAxioms` sweep found no axiom outside `[propext, Classical.choice, Quot.sound]` in any declaration of the 55 modules, private ones included, and its computable checks passed.

| Project modules in the import graph of `HasseJumpAudit` | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| The four tranche-2 modules | 4 | 340 | 259 |
| The seven tranche-1 `HasseJump` modules and the umbrella | 8 | 340 | 281 |
| The 43 `HasseTreedepth` modules (unchanged from #191) | 43 | 5,033 | 3,562 |
| Total | 55 | 5,713 | 4,102 |

```text
modules=55 declarations=5713 theorems=4102 axioms=#[propext, Classical.choice, Quot.sound]
programme: three-chain 2, antichain 0, V 1, star 1, diamond 2, four-chain 3; states 1: 4, 2: 48; codes 2: 3
```

4. Ran `leanchecker --fresh -v HasseJumpAudit`: it replayed the import closure into an empty kernel environment and passed at 18:34:18 UTC with exit 0, after 478.0 seconds (beside other lanes' builds).

The four new modules, the umbrella and the audit (1,960 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration; the word `axiom` occurs in the audit's sweep and in docstrings. The note's five Lean files are unchanged since tranche 1 and keep that tranche's verification (their audit `Jump196Audit.lean` is also unchanged, SHA-256 `2fde5d6a…`); they were not rebuilt in tranche 2.

### The paper (tranche 2; superseded by the 8-page tranche-3 paper)

[paper.pdf](preprints/hasse-jump-treewidth/paper.pdf): 7 pages, letter, with a new Section 8 on the objective, gluing, the states and the recurrence, and the written-only list updated. Built twice from [paper.tex](preprints/hasse-jump-treewidth/paper.tex) as in tranche 1 (Tectonic 0.17.0, `--only-cached --untrusted --keep-logs`, `SOURCE_DATE_EPOCH=1797907200`, an empty `fontconfig` file) in fresh scratch directories; the two PDFs are identical and equal to the committed one. One TeX warning, an underfull box in a paragraph of the unchanged note section (present in the tranche-1 build as well).

| File | SHA-256 |
|---|---|
| `paper.tex` | `2c3458278c7fb07169d3d2788200d4c7d265faca87df35077cf971bb2e281227` |
| `paper.pdf` | `88fdeedff3acf0c9fed5a686041c632769cc6e479462c85b2cd0195d60d64939` |
| `lean/HasseJumpAudit.lean` | `f30aa4b7b100c7b54f9eaa43a69f5880b68d49b35afd0ecee7a2b4acda7b150e` |

## Tranche 3: the correctness of the programme

Two modules under [lean/MathProofs/HasseJump/](lean/MathProofs/HasseJump/), both in `namespace HasseJump`, imported by the umbrella [MathProofs/HasseJump.lean](lean/MathProofs/HasseJump.lean) (`Steps` after `Correct`; `Run` after `Steps`). They import nothing new from the Hasse-treedepth family beyond what tranche 1 already imports (`Run` uses `Anc`, the ancestor relation of an elimination forest, through `Treedepth`). No definition of the programme changes: the four tranche-2 modules are unchanged except for the docstring of `Correct`, which no longer says that the preservation of the invariant is unproved. They add no law to the cost model and no name to a namespace of Mathlib.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `Steps` | 1,248 | 114 | 98 | `noArcs`, `unionR`, `addArc`, `endsOf`, `Apart`; `real_of_sub`, `real_addArc`, `real_removeArc`; `exists_glue_real`, `merge_stateOf`; `init_correct`, `forgetTab_correct`, `arcStep_correct`, `join_correct` |
| `Run` | 1,939 | 190 | 150 | `Chain`, `IsSched`; `vtx`, `anc`, `bagp`, `tree`, `kids`, `arcsAt`, `arcsTree`, `arcsTo`; `joinFold_correct`, `arcsFold_correct`; `store_correct`; `roots`, `maxSel`; `cardRel_split`, `cardRel_le_run`, `run_le_maxSel`, `run_eq_maxSel`, `coversB_asym`, `coversB_labelable`, `maxSel_coversB`, `run_eq_maxBumps` |
| Total | 3,187 | 304 | 248 | |

**What is proved.**
* *The steps* ([Steps.lean](lean/MathProofs/HasseJump/Steps.lean)). Two relations of arcs are *apart* with respect to a bag `B` (`Apart`) when no arc is in both and every element that carries arcs of both is in `B`; their selections glue along the bag. The empty table is correct for the relation with no arcs (`init_correct`). If `T` is correct for `E` on `B ++ [c]`, then `forgetTab T` is correct for `E` on `B` (`forgetTab_correct`): restricting the state of a selection to the first positions of the bag gives its state on the shorter bag (`forget_stateOf`). If `T` is correct for `E` on `B`, where `B[pa] = u`, `B[pb] = v` and `E u v = false`, then `arcStep U pa pb T` is correct for the relation with the arc added (`arcStep_correct`). An entry of the step for a state `s` is either the value of an entry of `T` of state `s`, whose code is strict on the arc, so that the labeling of the entry is strict on the new arc and its selection stays realized with the arc unselected (`real_of_sub`); or one more than the value of an entry of `T` whose state is that of `s` with the two slots of the arc cleared and whose code ties the two positions, so that the labeling ties `u` and `v`, the slots are free, and the selection with the arc added is realized (`real_addArc`). A selection that does not use the new arc is covered as before; one that uses it is covered through the selection without it (`exists_removeArc`, `real_removeArc`). If `T₁` is correct for `E₁` and `T₂` for `E₂` on `B`, and `E₁` and `E₂` are apart, then `join U T₁ T₂` is correct for their union (`join_correct`): two realized selections whose states are compatible (equal codes, no slot used twice) are jointly realized for the union of the relations by the glued labeling of tranche 2, with the code of the first (`exists_glue_real`), and the state of the union is the merge of the two states (`merge_stateOf`).
* *Schedules* ([Run.lean](lean/MathProofs/HasseJump/Run.lean)). `Chain parent x a` says that `a` is the chain of ancestors of `x` from the root; a vertex has one chain (`chain_unique`). `IsSched parent S` says of a schedule that no vertex is scheduled twice, every entry carries the chain of its vertex, every vertex is scheduled, and a vertex comes before each of its ancestors. The bag of a position is its chain then its vertex (`bagp`); its *tree* is the set of positions whose bag extends its bag (`tree`); its *children* are the earlier positions whose chain is its bag (`kids`); the arcs introduced at a position join its vertex to its ancestors (`arcsAt`), and the arcs of its tree are those introduced in it (`arcsTree`). On a schedule the trees of two children are disjoint (`tree_kids_disjoint`) and their arcs are apart with respect to the parent's bag (`apart_arcsTree_kids`); the arcs of a tree are the arcs introduced at the position or in the tree of a child (`arcsTree_eq`).
* *The folds.* A fold of joins over the forgotten tables of the children, each correct for its relation on the parent's bag extended by its own vertex, the relations pairwise apart, is correct for the union of the relations (`joinFold_correct`). A fold of arc steps that introduces the arcs between a vertex and its ancestors (`arcsTo`) is correct for the arcs it introduces (`arcsFold_correct`), when the vertex carries none of the earlier arcs towards its ancestors.
* *The invariant along the schedule.* The table at a position is the node table of its vertex with the tables of its children (`store_nth`). By induction on the position, the table at every position of a schedule is correct for the arcs of its tree on its bag (`store_correct`).
* *The value.* `maxSel cov` is the greatest size of a selection realized for `cov`. Every realized selection is at most the programme (`cardRel_le_run`): its pieces along the trees of the roots are realized for the arcs of their trees, since every arc of the relation is introduced in the tree of a root (`arcsTree_cov`, `cardRel_split_roots`), and the table of each root covers its piece. The programme is at most `maxSel cov` (`run_le_maxSel`): the selections attaining the maxima of the roots' tables are united and every vertex is labeled by the labeling of its own tree, which is well defined since the trees of distinct roots are disjoint (`tree_roots_disjoint`); the union is realized because every arc of the relation lies in a single tree. Both directions need that the relation is asymmetric and that the two ends of every arc are ancestor and descendant; the second also needs a labeling of the vertices that is strictly increasing on every arc. So `run U cov v0 S = maxSel cov` for every universe `U` of states (`run_eq_maxSel`).
* *The covers of a strict order.* The covers are asymmetric (`coversB_asym`), and the positions in a linear extension label them strictly (`coversB_labelable`). The greatest size of a selection realized for the covers is the greatest number of bumps (`maxSel_coversB`): a realized selection is feasible and so below the greatest number of bumps (`cardRel_le_maxBumps`), and a feasible selection of that size is realized (`exists_feasible_of_maxBumps`). Hence `run_eq_maxBumps`.

**The statement.**

```lean
theorem HasseJump.run_eq_maxBumps {V : Type*} [DecidableEq V] [Fintype V] {lt : V → V → Prop}
    [DecidableRel lt] [IsStrictOrder V lt] {parent : V → Option V} {S : Schedule V}
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S) (v0 : V) :
    run allStates (coversB lt) v0 S = maxBumps (R := lt) univ
```

`hcomp` says that the two ends of every cover of `lt` are ancestor and descendant in the forest `parent`: the forest is an elimination forest of the cover graph.

The audit restates `store_correct`, `run_eq_maxSel` and `run_eq_maxBumps`, and proves the hypotheses of the last on six small schedules, on `Fin 3` and `Fin 4`: the three-chain, the antichain, the V, the three-star, the diamond and the four-chain. For each, the schedule of the tranche-2 check is proved to be an `IsSched` of a forest in which the ends of every cover are ancestor and descendant (the covers are enumerated by `decide`, as are the order laws), and the covers of the order, decided from the order, are proved equal to the relation of arcs of the check. So the values that the programme computes on those schedules in the audit — 2, 0, 1, 1, 2 and 3 — are the greatest numbers of bumps of those six orders: the hypotheses are satisfiable, and the computable checks of tranche 2 are instances of the theorem.

**What is not proved.** The bound `b^b 4^b` on the number of states on a bag of `b` positions, the running time $2^{O(t\log t)}\operatorname{poly}(n)$ in a cost model (the library has no law for the programme), the variant with nonnegative binary bump weights, the contraction form of the path-block lemma, and the passage from a tree decomposition of the Hasse diagram to a schedule of an elimination forest (the library has no tree decomposition). The theorem is about the value of the programme on a schedule; it is not a statement about the time or the space of a computation, so it adds nothing to the corollary of tranche 1, which stands on the counting side.

### Fresh build, audit and replay (tranche 3)

Verified on nibbles, 21 December 2026 UTC (the evening of 20 December, local time), from 01:07:59 to 01:15:20, on the sources at head `36ebe13ee581ed454b601afee0c3f0306fdde42d` (the record written after the run changes no Lean input). **Lock.** A first invocation started at 00:52:12 UTC, copied the inputs, found the global `/tmp/math-lean-build.lock` held by another lane and waited for it; it was withdrawn at about 00:57 UTC, before acquiring the lock and without compiling anything, because the audit gained the six instances above in the meantime. The second invocation requested the lock at 01:07:58 UTC, acquired it at 01:07:59 UTC and released it at 01:15:20 UTC; another lane held it at the next probe. Before each step the run waited for at least 8 GiB of available memory; the smallest sample at a check was 21,927,520 kB; the gate never waited. The free space on the root filesystem was 150,034,563,072 bytes at the start and 149,885,513,728 bytes at the end, above the 100 GiB floor. Build outputs went to session scratch (`~/projects/math/working/scratch-196/f3/`). Local verification was independent of GitHub Actions.

1. Same toolchain (Lean 4.35.0) and Mathlib as tranches 1 and 2; the dependency checkouts are the same read-only ones: all nine at the revisions of `lean/lake-manifest.json` and clean. They hold 9,049 dependency `.olean` files; the SHA-256 of the sorted list of their per-file SHA-256, with paths `<package>/.lake/build/lib/lean/...` relative to the packages directory, is `f9b770e2c57287256e4e11712eb850c7dbf0621ae2ceadaec586ec56badc84f0`, the value of the tranche-2 record (taken with the paths relative to `.lake` instead, it is `03930ea326e6d0fb1e2351e980fd444c5b0bb5ff818767e02c871db272f8f6ed`; this settles the convention the tranche-2 record left open).
2. Copied the 57 library modules of the import closure, the `HasseTreedepth` umbrella (not in the closure and not compiled) and the audit into a fresh directory (59 files). Compiled the 57 modules from an empty output tree in import order, in 57 invocations, with the flags of tranche 1. All 57 logs were empty. The 57 modules took 137.5 seconds in total. The slowest modules were `BuildGadget` (10.59 s), `BuildWeftClique` (8.80 s), `WeftReduction` (8.38 s), `BuildFellows` (8.34 s) and `WeftReductionWide` (7.78 s); the largest peak memory was that of `BuildGadget`, 3,369,512 kB. The new modules took 1.62 s (`Steps`) and 2.47 s (`Run`), with peaks of 1,969,932 kB and 2,040,544 kB. The copied inputs were compared byte for byte with the worktree after the run and again with the worktree at `36ebe13ee5` when this record was written (59 files identical, both times).
3. Ran the audit with `--trust=0 -DwarningAsError=true`: it passed at 01:11:00 UTC after 21.9 seconds, with a peak of 3,287,284 kB. Its `collectAxioms` sweep found no axiom outside `[propext, Classical.choice, Quot.sound]` in any declaration of the 57 modules, private ones included. Its six instances of the main theorem type-checked, and its computable checks passed, among them the programme on the six schedules.

| Project modules in the import graph of `HasseJumpAudit` | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| The two tranche-3 modules | 2 | 304 | 248 |
| The four tranche-2 modules | 4 | 340 | 259 |
| The seven tranche-1 `HasseJump` modules and the umbrella | 8 | 340 | 281 |
| The 43 `HasseTreedepth` modules (unchanged from #191) | 43 | 5,033 | 3,562 |
| Total | 57 | 6,017 | 4,350 |

```text
modules=57 declarations=6017 theorems=4350 axioms=#[propext, Classical.choice, Quot.sound]
theorem on six schedules (values = greatest numbers of bumps): three-chain 2, antichain 0, V 1, star 1, diamond 2, four-chain 3
programme: three-chain 2, antichain 0, V 1, star 1, diamond 2, four-chain 3; states 1: 4, 2: 48; codes 2: 3
```

4. Ran `leanchecker --fresh -v HasseJumpAudit`: it replayed the import closure into an empty kernel environment and passed at 01:15:20 UTC with exit 0, after 260.2 seconds, beside other lanes' builds.

The two new modules and the audit (3,811 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration; the word `axiom` occurs in the audit's sweep and in docstrings. The note's five Lean files are unchanged since tranche 1 and keep that tranche's verification; they were not rebuilt in tranche 3.

### The paper (tranche 3)

[paper.pdf](preprints/hasse-jump-treewidth/paper.pdf): 8 pages, letter, with a new Section 8 on the steps, the schedules and `run = maxBumps` (Theorems 8.1 and 8.3, Definition 8.2), its last paragraph on the audit's six instances, and the written-only list reduced to what remains (Section 9, first item). Built twice from [paper.tex](preprints/hasse-jump-treewidth/paper.tex) as in tranches 1 and 2 (Tectonic 0.17.0, `--only-cached --untrusted --keep-logs`, `SOURCE_DATE_EPOCH=1797907200`, an empty `fontconfig` file) in fresh scratch directories, outside the lock; the two PDFs are identical and equal to the committed one. One TeX warning, the underfull box in a paragraph of the unchanged note section, present in the earlier builds as well. The paper claims only what is proved: the abstract, the introduction and Section 9 say that the bound on the number of states, the running time, the weighted variant, the contraction form and the passage from a tree decomposition are not in Lean.

| File | SHA-256 |
|---|---|
| `paper.tex` | `2bce6d884efdf2784c048d4d3ef6e7536cc2bbf25819c5b97cd0699c6749315e` |
| `paper.pdf` | `096153e4750bdc77bf49ae01dac69dacd54a62192cd61846cded796e0c72fb29` |
| `lean/HasseJumpAudit.lean` | `80766c61fda202bdf127130673a80f5bba17cc3d6d4d53e838b0d5e82011f354` |
| `lean/MathProofs/HasseJump/Steps.lean` | `e585cba4edb514cbadbdaafe9bcbf49f0eeb41c8b08030d35cee1b1b4fb53a9a` |
| `lean/MathProofs/HasseJump/Run.lean` | `425c1dd833bba3dbe12439bf2d5eb3408c9aba6a96f7266c3a2868e05b727dde` |

## Tranche 4: the number of states and the running time

Four modules under [lean/MathProofs/HasseJump/](lean/MathProofs/HasseJump/), all in `namespace HasseJump`, imported by the umbrella [MathProofs/HasseJump.lean](lean/MathProofs/HasseJump.lean) after `Run` (`Bound`, `Cost`, `Coded`, `Universe`, in that order). `Cost` imports `Codes` (tranche 1) for the codes of the cost model; nothing outside the family and the Hasse-treedepth development is imported. No definition of the programme changes, and no law is added to the cost model. The proof map is [lean/docs/hasse-jump.md](lean/docs/hasse-jump.md#the-number-of-states-and-the-running-time-tranche-4).

* *The number of states* ([Bound.lean](lean/MathProofs/HasseJump/Bound.lean), 38 declarations, 31 theorems). The self-consistent codes on `b` positions are at most `b^b` (`length_allCodes_le`): a code is a vector of `b` entries at most `b` that counts itself, so every entry counts at least its own position and is at least 1, and the vectors of `b` entries in `1..b` are `b^b`. The states are the codes times the `2^b · 2^b` bit vectors (`length_allStates`), so `(allStates b).length ≤ b^b * 4^b` (`length_allStates_le`). No step creates two entries of one state, so every table of the programme on a schedule whose vertices have at most `d` ancestors has at most `(d+1)^(d+1) * 4^(d+1)` entries (`length_store_le`).
* *The steps in a cost model* ([Cost.lean](lean/MathProofs/HasseJump/Cost.lean), 102 declarations, 87 theorems). A code for `State` (triples of lists); each primitive of the programme (`forget`, `merge`, `compat`, `clearBit`, `bestEntry`, …) is polynomial-time with polynomially bounded output (`PTS`). The values in a table grow along the folds, so the inductive invariant of `PT.foldl` does not bound them; a new fold lemma bounds the time along the actual accumulators, with an explicit time (`runs_foldl_bound`), and the general fold rule `pts_foldl_gen` is derived from it. Tables *good* for a universe and a bound (`TabGood`: states in the universe, values at most the bound) stay good under every step, and on good tables every step and the node table run in polynomial time (`pts_arcStep`, `pts_join`, `pts_arcsFold`, `pts_joinsFold`, `pts_nodeTab`, `pts_storeStep`).
* *Coded inputs* ([Coded.lean](lean/MathProofs/HasseJump/Coded.lean), 56 declarations, 45 theorems). `runIn (universes, rows, schedule)` runs the programme over numbers: the universe of a bag of `b` positions is the `b`-th list and the arcs are read from the rows (`entry`). The programme commutes with renaming the vertices by an injection (`store_map`, `run_map`), so a schedule on `Fin n` and its image as numbers give the same value. A *valid* input (`ValidIn`) carries a schedule of a forest on `Fin n` read as numbers, rows whose relation is asymmetric on `Fin n`, universes `allStates b` for every `b` below their number, and bags shorter than that number. On valid inputs every value of a table is at most the length of the schedule (`storeIn_values_le`, from `store_correct`); the programme is the greatest number of bumps when the rows are the covers of a strict order and the ends of every cover are ancestor and descendant (`runIn_eq_maxBumps`); and it runs in polynomial time in the size of the whole input, universes included (`pts_runIn`). The universes of all bags of fewer than `D` positions have size at most `univBound D = D (D^D 4^D ((D+4)^2+1) + 1) + D + 1` (`csize_univ`), so the time is at most `C (univBound D + 2)^e (s+1)^e` with `s` the size of the rows and the schedule (`runIn_time`), FPT in the number of universes (`fpt_runIn`).
* *The universes computed* ([Universe.lean](lean/MathProofs/HasseJump/Universe.lean), 84 declarations, 69 theorems). `Q b = (b+4)^(2b+4)`. On inputs padded by `N ≥ Q b`, the vectors, the states on `b` positions and the universes of all bags of fewer than `b` positions are computed in polynomial time (`pts_vecsP`, `pts_statesP`, `pts_univP`); the padding is computed by repeated multiplication, whose time is within an explicit polynomial of `m^k + m + k` (`runs_powF`). `runSched` takes a valid input without universes (`ValidS`), computes the depth `d` of its schedule (the largest number of ancestors of a vertex), the padding `Q (d+2)` and the universes of bags of fewer than `d+2` positions, and runs `runIn`. Its value is the greatest number of bumps (`runSched_eq_maxBumps`), and **in every cost model it runs in at most `C ((Q (d+2) + 1)(s+1))^E` steps** (`runSched_time`); since `univBound D ≤ Q D`, the computed universes cost no more than the bound of `runIn_time`. `fpt_runSched`: the programme is `FPTComputable` with the depth of the schedule as parameter and `f(d) = C (Q (d+2) + 1)^E`, which is `2^{O(d log d)}`.

**Scope.** The parameter is the depth of the elimination-forest schedule given with the input, and the rows given with the input are the covers. The note's bound $2^{O(t\log t)}\operatorname{poly}(n)$ is in the treewidth `t` of the Hasse diagram; treedepth can exceed treewidth by a factor `log n`, so the depth bound proved here does not imply it, and the passage from a tree decomposition to the programme is not in Lean. Computing an elimination forest of small depth, or the covers from an order, is not part of the time bound. The constants `C` and `E` are existential: they depend on the cost model and are not computed.

The audit restates `length_allCodes_le`, `length_allStates_le`, `length_store_le`, `pts_runIn`, `runIn_time`, `runSched_time`, `fpt_runSched` and `runSched_eq_maxBumps`, checks `Q`, `univBound`, `depth`, `univOf`, `runIn`, `runSched`, `ValidS` and `schedProblem` by `rfl` and `Iff.rfl`, and proves an instance of `runSched_eq_maxBumps` on the coded four-chain (its cover rows, proved equal to `coversB` by `decide`, and its tranche-3 schedule read as numbers); the audit evaluates its value to 3, `allStates 3` to 832 states (at most `3^3 4^3 = 1,728`), and `powF 3 4` to 81. No `#eval` runs a programme at a size where the universes are large.

### Fresh build, audit and replay (tranche 4)

Run on 22 December 2026 UTC, on nibbles, from the Lean inputs at `5609cb8d79` (unchanged at the final head; later commits touch only records, the paper and `lean/docs`), with `~/projects/math/working/scratch-196/f4/final.sh`, under `/tmp/math-lean-build.lock`. The script asked for the lock at 08:48:53 and waited behind other lanes until 09:43:20, then held it until 09:53:28.

1. Same toolchain (Lean 4.35.0) and Mathlib as tranches 1 to 3. The dependency checkouts are the same read-only ones, all nine at the revisions of `lean/lake-manifest.json` and clean. They hold 9,049 dependency `.olean` files with fingerprint `f9b770e2c57287256e4e11712eb850c7dbf0621ae2ceadaec586ec56badc84f0`, computed in the tranche-3 convention and equal to the earlier tranches.
2. Copied into a fresh directory: the 61 library modules of the import closure, the `HasseTreedepth` umbrella (not in the closure and not compiled) and the audit, 63 files in all. Compiled the 61 modules and the audit from an empty output tree in import order, in 62 invocations, each `lean --trust=0 -DwarningAsError=true`. All 61 library logs were empty, and the audit's held only its `#eval` output.
   * The 61 modules took 232.1 seconds in total. The slowest were `BuildGadget` (17.95 s), `BuildFellows` (15.25 s), `WeftReduction` (11.27 s) and `BuildWeftClique` (11.21 s). The largest peak memory was that of `BuildGadget`, 3,348,288 kB.
   * The new modules took 1.59 s (`Bound`), 3.04 s (`Cost`), 2.68 s (`Coded`) and 4.73 s (`Universe`), with peaks of 1,898,204 kB, 2,014,256 kB, 2,004,064 kB and 2,037,340 kB.
   * The audit took 26.5 s with a peak of 3,266,688 kB.
   * The memory gate (8 GiB available) never waited; the lowest sample was 20,519,332 kB. Free disk went from 142.9 GB to 136.2 GB, above the 100 GB floor.
3. A second, standalone run of the audit (`lean --trust=0 -DwarningAsError=true HasseJumpAudit.lean`) exited with code 0 and printed 23 lines, among them `modules=61 declarations=6297 theorems=4582 axioms=#[propext, Classical.choice, Quot.sound]`. Its `collectAxioms` sweep found no nonstandard dependency in any declaration of the 61 modules, private ones included.
4. `leanchecker --fresh -v HasseJumpAudit` exited with code 0 after 318.1 s.
5. The copied inputs were unchanged by the run. Compared file by file with the worktree when this record was written, all 63 were byte-identical. The script's own worktree comparison reported a mismatch only because its listing omitted the `HasseTreedepth` umbrella and wrote paths differently.

| Part | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| The four tranche-4 modules | 4 | 280 | 232 |
| The family (61 project modules) | 61 | 6,297 | 4,582 |

These are the umbrella `HasseJump`, its 17 modules and the 43 `HasseTreedepth` modules of its import closure. The new modules contribute `Bound` 38/31, `Cost` 102/87, `Coded` 56/45 and `Universe` 84/69 (declarations/theorems).

The four new modules, the umbrella and the audit contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration. Every new name lies in `namespace HasseJump`, and a check against the environment of the umbrella's imports found no clash with a name of the root, `HasseTreedepth`, `HasseTreedepth.Param`, `Finset`, `List` or `Nat`. The note's five Lean files are unchanged since tranche 1 and were not rebuilt.

### The paper (tranche 4)

[paper.pdf](preprints/hasse-jump-treewidth/paper.pdf): 9 pages, letter, with a new Section 9 on the number of states and the running time (Theorems 9.1 and 9.2, with the scope paragraph: the parameter is the depth of a supplied schedule, not the treewidth), the abstract and the introduction extended by one sentence each, and the written-only list (now Section 10, first item) reduced to the running time in the treewidth, the weighted variant and the contraction form. Built twice from [paper.tex](preprints/hasse-jump-treewidth/paper.tex) as in tranches 1 to 3 (Tectonic 0.17.0, `--only-cached --untrusted --keep-logs`, `SOURCE_DATE_EPOCH=1797907200`, an empty `fontconfig` file) in fresh scratch directories, outside the lock; the two PDFs are identical and equal to the committed one (SHA-256 of `paper.tex` `39186579fe29b139fa5f9357b4c65253d5f2c90c31251e25a9f3b4cbad545945`, of `paper.pdf` `fe757209a889ea1f1352c740ca639e3f6a664de0778ca97c1427c1e3fbf55b79`). One TeX warning in both passes of both builds, the underfull box in a paragraph of the unchanged note section, present in the earlier builds as well. Pages 8 and 9 were rendered and read: the new section ends on page 8 and the written-only list runs onto page 9 with the acknowledgements. The `§` of the attribution item renders as `ğ` under the T1 encoding; the line is unchanged since tranche 1.

## Tranche 5

[Treewidth.lean](lean/MathProofs/HasseJump/Treewidth.lean) adds rooted decompositions with a highest occurrence for each vertex. The bags containing that vertex include every node between any occurrence and the highest one. The empty graph has width zero. The ancestor bags of an elimination forest of depth d have width at most d−1 with truncated subtraction (`treewidthLE_of_treedepth`). The counting implication uses the monotone majorant in `FPTComputable.withParam`. A separate construction doubles every bag of a minimum-width decomposition, preserving the occurrences of each copy and covering both private and lifted edges.

For the algorithm, `forest_of_order` realizes a finite forest order by parent pointers. Each strict ancestor with maximal ancestor count has precisely the original ancestor set minus the vertex. Ordering vertices by their highest bags along each path, breaking ties by index, gives `forest_of_decomposition`. Edge endpoints have comparable homes because they occur together. Each chain lies in the union of at most h bags of size at most t+1. Sorting by decreasing depth gives `schedule_of_decomposition` and the strict ancestor count is at most B−1 for B = h(t+1).

For a nonempty strict order with cover rows supplied, `run_of_decomposition` gives a scheduled input with those rows, the correct maximum bump count, and execution time at most `C ((Q (B+1) + 1)(s+1))^E` in every cost model. The constants are existential. The input size s includes the schedule. The theorem proves existence and excludes computing the decomposition, forest, schedule and cover rows. It gives no height-independent bound or witness reconstruction algorithm.

### Tranche 5 verification

On nibbles, 22 December 2026 UTC, the fresh run on Lean inputs at `fe65f69389` acquired `/tmp/math-lean-build.lock` at 11:31:50 and released it at 11:39:15. The build used Lean 4.35.0, the existing tranche-4 dependency libraries and an empty project output tree. All 62 library modules compiled with `--trust=0 -DwarningAsError=true` and empty logs. The audit compiled, then passed again standalone. It counted 6,367 declarations and 4,628 theorems, including 70 declarations and 46 theorems in the new 425-line module. Its axiom sweep reported only `propext`, `Classical.choice` and `Quot.sound`. The HasseJump sources and audit have zero matches for `sorry`, `admit`, `native_decide` or `unsafe`. Fresh kernel replay with `leanchecker --fresh -v HasseJumpAudit` exited 0 in 259.3 seconds. All 64 copied sources matched the worktree byte for byte, including the unused HasseTreedepth umbrella. The separate note files and Python replays retain their earlier checks.

The updated 10-page paper adds Section 10 and revises the treewidth remark and remaining claims. Two cached Tectonic 0.17.0 builds gave identical PDFs. The underfull box at line 104 remains. PDF SHA-256 `bf4a4f7605bb66204de9fd7290873250ba93652d96a30b15199c5118e5cf344a`.

## Replays

Run once, 20 December 2026 UTC, 07:28–07:31, from the note's directory with Python 3.12.3, each under `timeout 1200`, all with exit 0:

| Script | Result line | Seconds |
|---|---|---:|
| `jump-dp-replay.py` | 2280 weighted/unweighted DP-to-literal checks; 70 height-two gadget checks; 76 literal pair-lift count checks | 1 |
| `jump-hasse-witness-replay.py` | verified 5450 required adjacency subsets on 408 posets; 456 triple lifts; malformed cycles/loops rejected | 14 |
| `jump_has_tw_eth_c6_replay.py` | 70 directed graphs checked by exhaustive matching and subset search | < 1 |
| `jump-signed-selection-replay.py` | 1172 exact feasible-subset and weighted-optimum histograms vs all literal orders | 1 |
| `jump_required_subsets_signed_replay.py` | 408 Hasse graphs through order 5 passed signed ranks vs direct linear orders; a genuine two-child join passed | < 1 |
| `directed_hasse_profile_replay.py` | 481 directed terms verified, 480 randomized Hasse DAGs, 359 two-profile fibers | < 1 |
| `jump-clique-extrema-replay.py` | 88 explicit clique-extrema DP histograms match literal linear extensions/subsets | 159 |

## The paper (tranche 1)

[paper.pdf](preprints/hasse-jump-treewidth/paper.pdf): 6 pages, letter (tranche 1; superseded by the tranche-2 and tranche-3 papers above). Built twice from [paper.tex](preprints/hasse-jump-treewidth/paper.tex) with Tectonic 0.17.0 (`--only-cached --untrusted --keep-logs`, `SOURCE_DATE_EPOCH=1797907200`, an empty `fontconfig` file) in fresh scratch directories; the two PDFs are identical and equal to the committed one. No LaTeX warnings.

| File | SHA-256 |
|---|---|
| `paper.tex` | `747cbd9a4a317eb784238030e876acb8d1757e7546de39f50b23ccd6fd4d5963` |
| `paper.pdf` | `a455259689f110c9bdeee9e7680f92aaff1f1e076ee36cf4e0a8324cfc01c18e` |
| `lean/HasseJumpAudit.lean` | `58b2031cf792c556b85041d354617a68b14cdf9529232be83444276c1a63657c` |
| `Jump196Audit.lean` (note directory) | `2fde5d6af0c3f9df0b06b1a5c8656829d4b3c52055199f5e17c4f16190dda430` |

The tranche-1 paper claimed only what was proved: its Section 7 listed the seven written-only items. Section 12 of the current paper lists the remaining claims. The Lean statements are quoted with their names.

## Tranche 6

[Selection.lean](lean/MathProofs/HasseJump/Selection.lean) generalizes the position argument to any subset of actual bumps (`subset_selOf_feasible`). Counting only selected arcs makes even an omitted adjacent cover strict. In the other direction `feasible_witness` retains the adjacency of every selected pair in the same extension, including the vacuous case of the empty order. The original counting inequalities follow as before.

[Contraction.lean](lean/MathProofs/HasseJump/Contraction.lean) takes the quotient by selected arcs. The degree bounds make reachability comparable within a block (`block_comparable`). An unselected cover cannot connect a vertex to another in its own block (`blockEdge_irrefl`). The definition keeps all unselected arcs, so it cannot hide a loop. Labels descend through the quotient, and acyclicity gives ranks by counting strict predecessors in the transitive closure (`dag_iff_rank`, `labels_iff_block_dag`). Together `feasible_iff_realized`, `path_block` and `labels_iff_rat` give the three equivalent conditions in the note. `weighted_optimum` proves a common maximizer for the actual and feasible objectives with natural weights. It uses a maximum over the finite set of extensions. No time bound for finding this witness follows.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), 10 pages, Theorems 7.2 and 7.3. Two cached Tectonic renders were byte-identical. The existing underfull box at line 104 remains. PDF SHA-256 `8a636d528e28b7ed849e661a59f40ad381ab68c214a1e24247bf6b9182a59b2e`.

### Tranche 6 verification

On nibbles on 22 December 2026 UTC the build held `/tmp/math-lean-build.lock` from 12:37:47 to 12:45:43. Starting from an empty project output tree and the tranche-5 dependency libraries, Lean 4.35.0 compiled all 63 library modules and HasseJumpAudit with `--trust=0 -DwarningAsError=true`. The standalone audit passed again with 6,381 declarations and 4,638 theorems. Selection accounts for 118 declarations and 107 theorems, Contraction for 13 and 9. The sweep found only `propext`, `Classical.choice` and `Quot.sound`. The HasseJump family and audit have zero matches for `sorry`, `admit`, `native_decide` or `unsafe`. Kernel replay with `leanchecker --fresh -v HasseJumpAudit` exited 0 in 273.8 seconds. All 65 source copies matched the worktree, including the unused HasseTreedepth umbrella. The separate note files and Python replays retain their earlier checks.

## Tranche 7

[Preprocess.lean](lean/MathProofs/HasseJump/Preprocess.lean) takes a coded strict order and a valid schedule whose ancestor relation compares the endpoints of every cover. The input type carries that promise. There is no charge for verifying it. The shared test `pts_isCoverB` from Codes checks a comparison and excludes intermediate vertices. Mapping it over all pairs gives `pts_coverRows`. The equality `entry_coverRows` identifies every resulting bit, and `pts_prepareOrder` constructs the input to the existing programme in polynomial time. The schedule of the empty order has length zero, so the sum over roots and the optimum both vanish. Thus `runOrder_correct` holds without a positivity hypothesis.

A schedule has at most n entries, and its ancestor lists have no repetitions. In the library encoding each index costs at most n. The schedule costs at most 4(n+1)³ in encoded size (`csize_schedule`), and the entire order and schedule at most 12(n+1)³ (`csize_orderIn`). Composing preprocessing with the earlier execution theorem gives **C ((Q(d+2)+1)(n+1))^E** in every cost model, including the cost of generating universes (`runOrder_time`, `fpt_runOrder`). Here n counts vertices, d is the supplied schedule depth and C,E are existential. For a rooted decomposition of height h and width t there exists such an input with d bounded by max(h(t+1)−1,0) (`depth_of_decomposition`, `runOrder_of_decomposition`). The height factor remains. Construction of the decomposition, forest and schedule, optimal extension recovery, the weighted recurrence and binary weight costs remain open.

The audit checks the computed matrix against all sixteen expected bits on the four-chain and evaluates the full programme on that chain and the empty order. The results are 3 and 0.

### Tranche 7 verification

On nibbles on 22 December 2026 UTC the run requested the global build lock at 13:32:56 and held it from 13:44:35 to 13:55:13. Lean 4.35.0 compiled 64 library modules and HasseJumpAudit from an empty project output tree with the existing dependency libraries, `--trust=0 -DwarningAsError=true`. All library logs were empty. The audit passed again standalone and counted 6,412 declarations and 4,661 theorems. Preprocess accounts for 29 declarations and 21 theorems in 172 lines. Codes and Treewidth each gained one theorem. The sweep found only `propext`, `Classical.choice` and `Quot.sound`. The HasseJump modules, umbrella and audit have zero matches for `sorry`, `admit`, `native_decide` or `unsafe`. Kernel replay with `leanchecker --fresh -v HasseJumpAudit` exited 0 in 386.1 seconds. All 66 source copies matched the worktree, including the unused HasseTreedepth umbrella. The separate note and Python replays retain their earlier checks.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), 11 pages. Section 10 includes cover extraction in the bound. Two cached Tectonic builds produced identical PDFs. The existing underfull box at line 104 remains. PDF SHA-256 `9a394a902346be6ef7b5bd6577c6178b510f9167b2c2398b7cf17a0b2885248e`.

## Tranche 8

[Witness](lean/MathProofs/HasseJump/Witness.lean) filters permutations of a complete listing, then takes the first maximum of the sum over actual bump arcs. The result is an extension attaining the greatest feasible weight (`weightedWitness_correct`). Outdegree at most one bounds the number of arcs by the vertex count. If n < 2^k and each natural weight is below 2^b, the sum is below 2^(k+b) (`selectionWeight_bits`). This proves a size bound. The search is factorial and separate from the scheduled tables.

[Automatic](lean/MathProofs/HasseJump/Automatic.lean) uses the predecessor forest. Row j lists vertex n−1−j and its smaller indices in increasing order. Subtraction, range and map give polynomial-time construction (`pts_automaticInput`). The complete run, including cover and schedule generation, has the right value and time polynomial in (Q(max(n−1,0)+2)+1)(n+1) in every cost model (`runAutomatic_correct`, `runAutomatic_time`). This has no promise on schedules and includes the empty order. Its parameter can be as large as n−1 even at treewidth zero.

[Validation](lean/MathProofs/HasseJump/Validation.lean) checks a supplied parent map and typed schedule by walking each ancestor list backwards, checking coverage, uniqueness and order, and testing comparability for each cover. The test is equivalent to the schedule and comparability hypotheses (`validate_iff`). Given a vertex, `checkedRun` returns the optimum on acceptance and no value on rejection. Validation is separate from the automatic runtime theorem.

[Cancellation](lean/MathProofs/HasseJump/Cancellation.lean) proves a signed sum over nonempty source batches by induction on an upper bound for the vertex count. A batch preserves rankability in both directions. If ranks exist on a nonempty remainder, a minimum rank gives a source, and expanding the product of factors 1−1 gives the cancellation. This includes the zero contribution on cyclic digraphs. Applying the identity on contracted blocks gives `signed_count` for any finite family, including restrictions by size or weight. The quotient sum is noncomputable in Lean.

[Ranking](lean/MathProofs/HasseJump/Ranking.lean) splits an explicit family by each decision. When the tests separate the family, every member has an in-range rank that unpacks to its singleton, and every in-range index occurs (`decision_inverse`). Cover bits suffice for any family of feasible selections (`cover_separates`). Constructing the optimal family efficiently and computing conditioned counts by a signed preorder programme remain open.

[Treewidth](lean/MathProofs/HasseJump/Treewidth.lean) shares the doubled bags between treewidth and pathwidth. A single bag gives existence and a chain of bag nodes stays a chain (`pw_liftCode`).

[StarLift](lean/MathProofs/HasseJump/StarLift.lean) uses a supplied centre map for the residual stars. In a nonempty induced subset of minimum degree two, every copy would need a nonprivate neighbour. A leaf has only one copy incident to its lifted spoke, so its other copy cannot belong to the subset. The first then has degree at most one, a contradiction. This proves the leaf characterization of forests. Two connected survivors have the same projected centre and each is at most two steps from one of its copies. The private centre pair supplies the fifth step (`star_modulator_lift`).

The [paper](preprints/hasse-jump-treewidth/paper.pdf) has 12 pages. Two cached Tectonic runs gave identical PDFs, SHA-256 `45907a7ec338adc7b013a6762c6de882fa02b63cba8cbd505476c47477430b9d`. The existing underfull box at line 104 remains.

### Tranche 8 verification

On nibbles, 22 December 2026 UTC, the final build requested the lock at 14:44:26 and held it from 14:54:37 to 15:07:20. An earlier request was withdrawn before compilation to include StarLift. Starting with empty project output and the existing dependency libraries, Lean 4.35.0 compiled the 70 library modules and HasseJumpAudit with `--trust=0 -DwarningAsError=true`. All library logs were empty. The standalone audit exited 0 and reported 6,581 declarations, 4,770 theorems and only `propext`, `Classical.choice`, `Quot.sound`. It evaluated the weighted three-chain at 18 and the automatic four-chain at 3, accepted the valid schedule, rejected its reversal and checked the two Boolean decisions. Kernel replay with `leanchecker --fresh -v HasseJumpAudit` exited 0 after 439.6 seconds. All 72 copied files matched the worktree, including the unused HasseTreedepth umbrella. The Lean files changed since ba5b2cb4f6 have zero matches for `sorry`, `admit`, `native_decide` or `unsafe`. Earlier checks of the separate note and Python replays stand.

The incremental module counts (declarations/theorems) are Witness 7/4, Automatic 22/18, Validation 31/21, Cancellation 27/19, Ranking 37/22 and StarLift 39/22. The revised Treewidth module totals 77/50.

## Tranche 9

[Program](lean/MathProofs/HasseJump/Program.lean), [Correct](lean/MathProofs/HasseJump/Correct.lean), [Steps](lean/MathProofs/HasseJump/Steps.lean) and [Run](lean/MathProofs/HasseJump/Run.lean) now share one weighted implementation and proof. The selected branch adds the directed weight. Disjoint union and insertion of a fresh arc give exact score identities. The two inequalities of the table invariant survive forgetting, introducing arcs, joining and summing root maxima. For a finite strict order with a vertex and a valid comparable schedule, `weightedRun_optimal` gives equality with the greatest actual bump weight. Unit weights specialize to the original programme, including its coded runtime theorems.

[Recovery](lean/MathProofs/HasseJump/Recovery.lean) appends one tie-breaking bit per ordered pair by doubling all weights and incrementing the designated weight. Every selection gains at most one at each refinement. The original objective retains priority, and repeated division by two reads the exact bump relation of an optimal extension from a single refined run (`recoverBumps_correct`). The listing need only cover the vertex set. With m decisions, b bits per original weight and n < 2^k, the stored scores are below 2^(k+b+m) by `refineWeights_bits` and `weightedStore_bits`. The extension is existential here. The earlier permutation search still gives an executable vertex list.

[ScoreCost](lean/MathProofs/HasseJump/ScoreCost.lean) proves `runs_bestSum_bits` using the cost model's arithmetic, map and fold laws. On r already filtered pairs, addition and maximization cost O((r+1)(L+1)²), where L is the bit length of the greatest pair sum. Every operand and running maximum is at most that sum. The value agrees with the score used by both join and arc introduction (`bestSum_join`, `bestSum_arc`). The result excludes generating compatible pairs, the remaining table operations, weight encoding and decoding, and constructing a vertex order.

[OptimalFamily](lean/MathProofs/HasseJump/OptimalFamily.lean) tests a request T by maximizing its intersection with actual bumps. The maximum equals |T| exactly for feasible requests (`meetsAll_iff`). Comparing the weight of T with the weighted optimum then tests membership among maximum-weight feasible selections (`optimalTest_iff`). Zero weights can allow strict subsets of actual bump sets. Restricting the signed sum to the target weight counts the accepted members of any supplied family (`signed_optimal`), and testing covers ranks and unranks them (`rank_optimal`). These tests do not implement the signed bag transitions or avoid enumeration for family counts.

[Modulator](lean/MathProofs/HasseJump/Modulator.lean) computes the lifted matrix and deletion list in polynomial time (`pts_liftWithDeletion`). Each listed index i contributes 2i and 2i+1. Decoding uses set membership on the vertex type. The copy equivalence transports covers, the leaf condition and the surviving walks of length at most five (`coded_modulator`). The input must supply a deletion set leaving designated stars.

The [paper](preprints/hasse-jump-treewidth/paper.pdf) has 13 pages. Two cached Tectonic runs produced identical PDFs, SHA-256 `9bde863fb57808335743d3253ea77313205321651ec28cef5f4074998c8cabf4`. The existing underfull box at line 104 remains.

### Tranche 9 verification

On nibbles on 22 December 2026 UTC, the final run held `/tmp/math-lean-build.lock` from 15:39:08 to 15:46:43. A preliminary build had stopped on the empty-order proof in Preprocess. After fixing that proof and adding the remaining modules, the final run started with empty project output and existing dependency libraries. Lean 4.35.0 compiled 74 project modules plus HasseJumpAudit with `--trust=0 -DwarningAsError=true`. The standalone audit passed and printed the same results as the build. It reported 6,689 declarations, 4,852 theorems and only `propext`, `Classical.choice` and `Quot.sound`. New module counts in declarations/theorems were Recovery 41/28, ScoreCost 18/15, OptimalFamily 16/13 and Modulator 17/15.

The audit computed 18 on the weighted chain, decoded the arc of weight 23 on a fork whose competing arc had weight zero, accepted that optimum, rejected the pair of incompatible arcs and checked the doubled deletion list. The prior unit-weight examples still passed. Kernel replay with `leanchecker --fresh -v HasseJumpAudit` exited 0 in 247.2 seconds. All 76 input copies, including the unused HasseTreedepth umbrella, matched the worktree byte for byte. Free disk stayed above 100 GB. The 13 Lean files changed from tranche 8 contain no `sorry`, `admit`, `native_decide` or `unsafe`. Across the PR the only matching word is English prose in the note's JumpCliqueExtrema. The earlier separate note verification and Python replays stand.


## Tranche 10

The same executable function `HasseJump.Binary.answer` appears in [answer_correct](lean/MathProofs/HasseJump/BinaryCorrect.lean) and [answer_time](lean/MathProofs/HasseJump/BinaryOrder.lean). The input is an order matrix with a valid comparable schedule and a matrix of nonnegative weights represented by little-endian Boolean lists. Missing cells default to zero. The output lists the n² bump bits of a single optimal extension in row-major order, including an empty vector for the empty order. The time in every cost model is at most **C ((Q(d+2)+1)(s+1))^E**, where Q(b) = (b+4)^(2b+4), d counts strict ancestors at a deepest vertex and s includes the binary weights. This bound includes extracting the covers, computing universes, tagging every weight, generating compatible candidates, executing all tables, summing the root maxima and extracting the vector.

* [Binary](lean/MathProofs/HasseJump/Binary.lean) and [BinaryCost](lean/MathProofs/HasseJump/BinaryCost.lean) prove the sum and comparison invariants for a scan with a carry bit, with polynomial cost in list sizes. High zero padding is permitted.
* [BinaryTable](lean/MathProofs/HasseJump/BinaryTable.lean) costs all four transitions. [BinaryRun](lean/MathProofs/HasseJump/BinaryRun.lean) proves that decoding the result gives the natural-weight recurrence. [BinaryRecovery](lean/MathProofs/HasseJump/BinaryRecovery.lean) prefixes one indicator per decision and reads the low bits with zero padding.
* [BinaryBounds](lean/MathProofs/HasseJump/BinaryBounds.lean), [BinaryNode](lean/MathProofs/HasseJump/BinaryNode.lean) and [BinarySchedule](lean/MathProofs/HasseJump/BinarySchedule.lean) control actual list lengths, including zeros. With N the coded input size including explicit universes, after j schedule rows every stored score has length at most N+2+j(2N+3). A maximum returns an operand and each addition extends the longer word by just one. This bounds the fold accumulators and gives `pts_execute` even before imposing schedule validity.
* The final two modules compose this machine with the coded order and padding construction, and transfer it back to finite vertices. The schedule promise is erased. The output records arcs only. No cost for checking the promise or producing an actual vertex order is included. The chain schedule can have depth n−1. G4 is unchanged.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.3, page 12 of 14. Two cached Tectonic renders agreed byte for byte. SHA-256 `b769831d3cbef8a79322dbd83e3635a63ebbccdde10a6c204ee14794d28301eb`. The existing underfull box at line 104 remains.

### Tranche 10 verification

On nibbles, 22 December 2026 UTC, an earlier lock request was withdrawn before compilation to include the schedule cost and coded correctness proofs. The final request at 16:11:37 acquired the shared lock at 16:30:24 and released it at 16:41:14. Lean 4.35.0 compiled 84 library modules and HasseJumpAudit with fresh project output, existing dependency libraries, `--trust=0 -DwarningAsError=true` and bounded memory and time. All library logs were empty. The standalone audit exited 0 with byte-identical output. It counted 6,882 declarations and 4,991 theorems and found only `propext`, `Classical.choice` and `Quot.sound`. The ten new modules contribute 193 declarations and 139 theorems. Fresh kernel replay with `leanchecker --fresh -v HasseJumpAudit` exited 0 in 303.18 seconds. All 86 copied inputs matched the worktree, including the unused HasseTreedepth umbrella. Free disk remained above 100 GB. The 12 changed Lean files since bbf6eafb8a have zero matches for `sorry`, `admit`, `native_decide` or `unsafe`.

The audit checks the binary fork vector and the carry from 7+1. Separate scratch evaluations checked addition and maximum on all 4,096 pairs of six-bit values and ran the coded answer on chains of sizes zero through three, including a 100-bit weight on the two-chain. Earlier checks of the note and Python replays stand.


## Tranche 11

[Refinement](lean/MathProofs/HasseJump/Refinement.lean) proves that stable partitions order a list by the last distinguishing test and make each class of identical answers contiguous. The reachability scan terminates after at most one round per listed vertex by strict growth until closure. [Realization](lean/MathProofs/HasseJump/Realization.lean) first partitions by strict predecessor sets, then by reachability to each vertex after reversing selected covers while keeping the originals. Mutual reachability forces equality of feasible labels, hence uses only selected edges. Each class is a chain, so no vertex can separate the ends of a selected cover. This realizes every feasible request, even if extra bumps occur.

[RealizationCost](lean/MathProofs/HasseJump/RealizationCost.lean) costs the scans and sorts by bounding accumulators by sublists and permutations. [VertexOrder](lean/MathProofs/HasseJump/VertexOrder.lean) proves that reading bit i·n+j and mapping indices back to vertices agrees with this construction. Nonnegative weights preserve optimality. `Binary.vertices_correct` and `vertices_time` give an actual optimum extension, including for the empty order, within the tranche-10 form of time bound. [BinaryOrder](lean/MathProofs/HasseJump/BinaryOrder.lean) shares the padding argument between both outputs.

[Certificate](lean/MathProofs/HasseJump/Certificate.lean) and [CertificateCost](lean/MathProofs/HasseJump/CertificateCost.lean) give `test_eq` on encodings of typed parent maps and schedules and `pts_test` on arbitrary coded lists. The forward scan checks parents, occurrence counts check coverage and uniqueness, and a first-index scan checks the order. All cover comparisons are checked. The cost includes rejection. This is a separate schedule check. It does not validate the highest-bag promise or claim soundness for arbitrary out-of-range indices.

[Treewidth](lean/MathProofs/HasseJump/Treewidth.lean) exposes the precise ancestor order for any injective numbering. [ForestSchedule](lean/MathProofs/HasseJump/ForestSchedule.lean) and [BuildSchedule](lean/MathProofs/HasseJump/BuildSchedule.lean) use stable partitions in both directions. One ordering schedules descendants first, the other yields each ancestor list by filtering. Its last entry supplies the parent. [ScheduleCost](lean/MathProofs/HasseJump/ScheduleCost.lean) costs this construction including ancestry from a child-to-parent matrix. [FromBags](lean/MathProofs/HasseJump/FromBags.lean) composes it with binary optimization. Given valid highest bags, the matrix and a complete list of bag identifiers, `ForestSchedule.solve` returns an optimal vertex list in every cost model within **C ((Q(max(h(t+1)−1,0)+2)+1)(s+1))^E**, with s including these data, the order and the weights. This excludes finding a decomposition. The existing tables carry full ancestor chains, so eliminating the height dependence requires a different schedule and table invariant. G4 is unchanged.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorems 11.4 and 11.5, pages 12–13 of 15. Two cached Tectonic renders agreed byte for byte. PDF SHA-256 `9aa6873d93d813c3f66ca74bba9304c8929b4a88fa9b2f59d75a903c26c798cd`. The existing underfull box at line 104 remains.

### Tranche 11 verification

On nibbles on 22 December 2026 UTC the fresh run requested the global build lock at 17:45:59 and held it from 17:56:51 to 18:05:56. Lean 4.35.0 built 94 project library modules plus HasseJumpAudit from empty project output and existing dependency libraries with bounded memory and time, `--trust=0 -DwarningAsError=true`. All library logs were empty. The standalone audit and preliminary audit matched the build audit byte for byte. It counted 7,028 declarations and 5,097 theorems (net increases of 146 and 106), with only `propext`, `Classical.choice` and `Quot.sound`. Fresh kernel replay with `leanchecker --fresh -v HasseJumpAudit` exited 0 after 286.12 seconds. All 96 copied inputs matched the worktree, including the unused HasseTreedepth umbrella. Disk remained above 100 GB. The 14 Lean files changed since ed65f55df4 have zero matches for `sorry`, `admit`, `native_decide` or `unsafe`.

The new checks construct a forest and schedule from one bag, validate the result, accept the four-chain schedule and reject its reversal, return the empty and four-chain vertex lists, and realize a fork with the required arc from 0 to 2 as [0,2,1]. The separate note checks and Python replays retain their earlier verification.

## Tranche 12

[Frontier](lean/MathProofs/HasseJump/Frontier.lean) checks a typed Boolean ancestor matrix for a decidable graph, including directed inputs. The bag at x contains x and the ancestors adjacent in either direction to some descendant of x. `sound` constructs a decomposition witness with one node per vertex. For `complete`, order vertices by their highest bags with ties broken by index. Every retained ancestor lies in the original highest bag of x by running intersection along the path from an edge witness. This bounds the new bags by t+1 independently of height.

`search_some` certifies any returned matrix. For a complete vertex list `search_none` proves rejection equivalent to failure of TreewidthLE. The enumeration doubles per ordered pair (`matrices_length`), giving 2^(n²) candidates on a list of length n. This is a different certificate from the raw highest-bag input of tranche 11. It does not validate that encoding or give a cost-model bound for the new checker.

`separator` proves child boundary containment. `absorb_correct` transfers a weighted child table through its intersection with the parent bag and joins it to the partial parent table. Projection recomputes ranks and reindexes bits. Extension tries parent preorders, fills unused bits with zeros and checks agreement by projecting back. Gluing preserves the realized score. The output has at most b^b 4^b entries for parent size b (`absorb_length`). This uses the disjointness and endpoint hypotheses stated in Theorem 11.7.

G1 still needs decomposition search within the target time, a scheduled induction assigning arcs and proving those endpoint hypotheses at each join, and binary implementation, recovery and costs on width-bounded bags. The earlier end-to-end solver retains its height factor. G4 and the separate forest-modulator hardness reduction remain open as above.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorems 11.6 and 11.7, 15 pages. Two cached Tectonic renders agreed byte for byte. SHA-256 `fdf40f35e0f18b85a4501b727be2af1db803ce3329f9a8b7c6bfeb5acfd1db25`. The existing underfull box at line 104 remains.

### Tranche 12 verification

On nibbles on 22 December 2026 UTC, the build requested the lock at 18:36:26 and held it from 18:54:42 to 19:03:31. The script retained the queue-time head label 3cedbd76f1. Before compilation, at 18:39:35, the Frontier source and input manifest were refreshed to a5e89380db with unchanged dependency order. All 97 files matched the final worktree and its Lean inputs at a5e89380db. Lean 4.35.0 built 95 library modules and HasseJumpAudit with empty project output, existing dependencies, bounded time and memory, `--trust=0 -DwarningAsError=true`. All library logs were empty. Build and standalone audits matched byte for byte, with 7,072 declarations and 5,124 theorems (Frontier 44 and 27), depending only on propext, Classical.choice and Quot.sound. The audit accepts the empty graph at width zero, rejects the three-vertex path at zero and accepts it at one. Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) exited 0 after 257.57 seconds. Free disk stayed above 100 GB. The three Lean files changed since 52e30665a2 contain no sorry, admit, native_decide or unsafe. Earlier checks of the separate research note and Python replays stand.

## Tranche 13

[Frontier](lean/MathProofs/HasseJump/Frontier.lean) proves that a nonempty connected set has a vertex above all its members (`top_connected`). Given any terminal set W and a valid width witness, `balanced_bag` gives a separator of size at most t+1 leaving at most half the terminals in every connected set. Choose a minimum-size subtree holding more than half the terminals. An edge crossing out of it ends in its root bag. If there is no heavy subtree the empty separator suffices. This argument needs an existing witness.

[ParentSearch](lean/MathProofs/HasseJump/ParentSearch.lean) enumerates one optional parent per listed vertex and computes reflexive transitive closures by flooding. The list has length (n+1)^n, including repeated candidates (`candidates_length`), compared with 2^(n²) arbitrary matrices. Every accepted forest order is a closure of this form. On a complete listing, `parentSearch_some` and `parentSearch_none` verify exact recognition, including the empty graph.

[WidthCheck](lean/MathProofs/HasseJump/WidthCheck.lean) proves `checkWidth_iff` on the leading n by n squares of arbitrary Boolean row lists with missing bits false. The filtered row lengths equal the exact bag cardinalities. For one-based parent indices with zero for roots, `expandPointers_encode` proves agreement with typed reachability. The two existence theorems characterize treewidth at most t on the decoded graph. In every cost model, `pts_checkWidth` and `pts_checkParentsWidth` give polynomial cost in the coded size, including rejection. They check the induced relation. Self pointers and redundant cells can be accepted.

G1 still needs a decomposition algorithm within the target time, validation of the separate raw highest-bag format if retained, a full schedule on width-bounded bags with arc assignment and endpoint induction, binary transfer, recovery and runtime. The parent search is exponential in n and the scheduled solver still depends on height. G4 still needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness route remains open.

The [paper](preprints/hasse-jump-treewidth/paper.pdf) has 16 pages. Two cached Tectonic renders agreed byte for byte. SHA-256 `68028084d511f4197e925ed0dd3ac02c861e6a1290d53c10db9c54f6b12a3678`. The existing underfull box at line 104 remains.

### Tranche 13 verification

On nibbles, 22 December 2026 UTC, the first build compiled all library modules but the audit still expected 95 modules. After updating that check to 97, the final run at Lean head `2b033de449` requested the lock at 20:01:10 and held it from 20:04:06 to 20:12:41. Lean 4.35.0 compiled 97 project modules plus HasseJumpAudit with empty project output, existing dependencies, memory and time limits, `--trust=0 -DwarningAsError=true`. All library logs were empty. The build and standalone audits matched byte for byte. They reported 7,153 declarations and 5,180 theorems (+81 and +56), with only propext, Classical.choice and Quot.sound. Frontier totals 57/37, ParentSearch 24/15 and WidthCheck 44/31. The audit covers the empty graph, both thresholds on the three-vertex path, a parent cycle, absent matrix entries and failed transitivity. Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) exited 0 in 253.36 seconds. All 99 copied inputs matched the worktree. Disk stayed above 100 GB. The five Lean files changed since 8c384c6c53 contain no sorry, admit, native_decide or unsafe.

## Tranche 14

[Split](lean/MathProofs/HasseJump/Split.lean) proves a binary schedule exists for every width-t decomposition of the cover graph. It works simultaneously for every nonnegative integer weight function and every complete vertex list without repetitions. The proof includes empty orders.

* `group_components` partitions the surviving vertices into two sides without crossing edges. Maximize one closed side under a three-quarter mark bound. If the remainder violates the bound, any component of it fits on the first side by half balance.
* `plan_exists` pads the interface B to 4(t+1)+1 marks when the region D is large. The parent bag adds the separator within D. Each child inherits at most 4(t+1) vertices. The two child interiors partition the portion outside the parent bag, so their sizes sum to strictly less than |D ∖ B|. This bounds forks by n and bag size by 5(t+1)+1 independently of height.
* `Schedule.eval` sends an arc left whenever both endpoints are in the left region and right otherwise. The routing list can be larger than the bag. `tip_correct` handles the filtered Cartesian square at a leaf. `compile_plan` proves that child arcs partition the incoming relation, shared endpoints lie in the parent bag and child endpoints on that bag occur in the child root. Two applications of `absorb_correct` suffice at each fork.
* `score_eq` and `width_optimal` give the optimum. `width_recovery` reads the ordered-pair bits of a refined optimum and realizes an optimal vertex list. The executable evaluator and recovery use natural scores. Schedule construction is existential.

G1 still needs a decomposition and schedule constructor within the target time. The separator argument uses a witness and the exact parent enumeration still has (n+1)^n candidates. The new evaluator needs coded binary transfer, score and recovery costs and an end-to-end runtime proof. The older costed solver retains height dependence and its separate raw highest-bag format needs validation if retained. G4 still needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness route remains open.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.10, 17 pages. Two cached Tectonic renders agreed byte for byte. SHA-256 `d375b0fc748c6477a597c7ded163143f4d6554fb99a7391f8ffabb7ce1106032`. The existing underfull box at line 104 remains.

### Tranche 14 verification

On nibbles, 22 December 2026 UTC, the build was queued at `49da2703c3`. While waiting for the lock, the staged Split file and manifest were refreshed at 20:44:27 for recovery commit `0c2e3675fd`. The script retained its original queue label. All 100 manifest hashes were independently compared with Git at `0c2e3675fd` and matched. The build held the lock from 20:49:32 to 20:58:31. With empty project output, existing dependencies, memory and time bounds, Lean 4.35.0 built 98 library modules and HasseJumpAudit using `--trust=0 -DwarningAsError=true`. All library logs were empty. The standalone audit matched the build audit byte for byte. It reported 7,253 declarations and 5,230 theorems (Split adds 100 and 50), with only propext, Classical.choice and Quot.sound. Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) exited 0 in 256.03 seconds. The inputs remained unchanged and matched the worktree. Disk checks stayed above 100 GB. The three Lean files changed since 07a6696f2cf6 contain no sorry, admit, native_decide or unsafe.

## Tranche 15

[Construct](lean/MathProofs/HasseJump/Construct.lean) gives an executable alternative to searching over parent maps. For a complete listing without repetitions and a valid upper bound t on Hasse treewidth, `construct_recovery` proves that the computed schedule has at most n forks and bags of size at most 5(t+1)+1. On this schedule `recover` returns an optimal vertex list for every natural weight function. The width hypothesis is a promise. The constructor neither takes a decomposition as input nor certifies a failed width guess.

* At a fork put k = t+1. Pad the interface with the first available vertices to 4k+1 marks. Enumerate k-element sublists of the full listing paired with sublists of the marks. There are exactly choose(n,k) times 2^(4k+1) entries (`guesses_size`, `marks_spec`).
* For completeness enlarge a balanced separator to size k. Group the components outside it, and guess the marks on the first side. Flooding in the surviving region reaches only vertices of that side and includes all its marks. Each side therefore retains its mark count even if unmarked components change sides (`side_spec`, `chooseCut_good`).
* The first passing pair suffices. The shared [Split](lean/MathProofs/HasseJump/Split.lean) lemmas `split_bounds` and `fork_correct` establish the decrease of the interior size and the two weighted joins. Induction on fuel in `build_spec` gives table correctness for every supported arc relation. The optimum and vertex recovery arguments now apply to both the existential and the computed schedules.

G1 still needs a decomposition and schedule search within the target time. The binomial factor has a width-dependent exponent in n. The candidate count excludes generation and testing costs. Coded binary transfer, score and recovery costs and an end-to-end runtime proof on these schedules remain open. The older costed solver retains height dependence and its separate raw highest-bag format needs validation if retained. G4 still needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness route remains open.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.11, 17 pages. Two cached Tectonic renders agreed byte for byte. SHA-256 `1177cb2a1bac9697d34e7056ea7837e709bc4c59467afb59051af2f9466c10e8`. The existing underfull box at line 104 remains.

### Tranche 15 verification

On nibbles, 22 December 2026 UTC, the fresh build requested the shared lock at 21:38:09 and held it from 21:38:42 to 21:48:50. All 101 manifest hashes matched Git at Lean checkpoint `50b91ee56a`. With empty project output, existing dependencies and time and memory limits, Lean 4.35.0 built 99 library modules plus HasseJumpAudit with `--trust=0 -DwarningAsError=true`. Library logs were empty. The build and standalone audit outputs matched byte for byte. They reported 7,304 declarations and 5,266 theorems (+51 and +36), depending only on propext, Classical.choice and Quot.sound. Construct contributes 50/35 and Split totals 101/51. New evaluations check a fork and its two leaves on seven isolated vertices and weighted recovery on a three-chain. Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) exited 0 after 335.39 seconds. All inputs remained unchanged and matched the worktree. Disk stayed above 100 GB. The four Lean files changed since 68def72d48f1 contain no sorry, admit, native_decide or unsafe. Earlier checks of the separate note and replays stand.

## Tranche 16

[Residual](lean/MathProofs/HasseJump/Residual.lean) searches a directed multigraph from a list of sources. Removing one crossing arc at each recursive call bounds the search by the length of the arc list plus one. Unwinding either preserves a closed set or reverses a path to a sink. The capacity difference across every separating cut is then exactly one (`grow_spec`). For a cut of capacity at most k, fuel k+1 suffices to return a minimum cut (`cut_spec`). There is no guarantee for a failed budget guess.

[Terminal](lean/MathProofs/HasseJump/Terminal.lean) uses two disjoint sublists of the marks at a fork. For k = t+1 there are 3^(4k+1) patterns (`patterns_length`, `marks_spec`). Each trial uses at most n+(k+1)n² directed arcs (`network_length`). Sources are inputs of marks outside the guessed right side and sinks are outputs of marks outside the guessed left side. A mark guessed on neither side must be deleted. For the pattern from a balanced split, the cut capacity is at most k, so the k+1 copies of each adjacency force closure. The computed sides retain only marks allowed by the guesses (`terminalTrial_good`). Discarding oversized sides before cut search and stopping at the first success gives `terminalCut_good`.

[Construct](lean/MathProofs/HasseJump/Construct.lean) now shares the schedule induction between both search procedures. With a complete listing without repetitions and a valid width bound, `terminalSchedule_recovery` gives at most n forks, bags of size at most 5(t+1)+1 and an optimal vertex list for every natural weight function. The witness enters only the proof.

**Remaining gaps.** G1 needs coded generation and testing of patterns, network construction and residual search, recursive schedule construction and routing, binary bag transfer, scoring and recovery costs, and the combined treewidth running time. The separate height-dependent solver still assumes valid highest bags. G4 needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness reduction remains open.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.12, 18 pages. Two cached Tectonic renders agreed byte for byte. SHA-256 `fdfd3f34cb04d4e95015b820f7418c158acb831f4efe64ef541d78874677b97f`. The existing underfull box at line 104 remains.

### Tranche 16 verification

On nibbles, 22 December 2026 UTC, the bounded fresh build held the shared lock from 22:04:32 to 22:13:19. The script kept its initial head label b144a438fc. At 22:07:11 the staged Terminal and HasseJumpAudit sources and manifest were refreshed to Lean checkpoint `72badcd902` before their compilation at 22:07:53 and 22:07:56. All 103 manifest hashes independently matched Git at that checkpoint, and the final inputs matched the worktree. Disk remained above 100 GB.

Lean 4.35.0 built 101 project modules plus HasseJumpAudit with empty project output, existing dependency libraries and `--trust=0 -DwarningAsError=true`. Library logs were empty. Build and standalone audits agreed byte for byte on 7,428 declarations and 5,349 theorems (+124 and +83), with only propext, Classical.choice and Quot.sound. Residual contributes 58/35 and Terminal 65/48. Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) exited 0 in 250.26 seconds. The five Lean files changed since 46599ea76387 contain no sorry, admit, native_decide or unsafe.

An early scratch evaluation of the twelve-vertex path reached the 100-second timeout with eager evaluation of all pairs of subsets. The final audit passes the full path schedule, a prescribed middle deletion and a network requiring a reversed arc on the second augmentation. The separate research note and Python replays retain earlier verification.

## Tranche 17

[PatternCost](lean/MathProofs/HasseJump/PatternCost.lean) uses the existing cost models without adding laws.

* For a mark list l of length m, every pair has code size at most csize(l)+2. The list of assignments has code size at most 3^m (csize(l)+3)+1. A fold over the reversed marks generates assignments in the original order. Each intermediate result comes from a suffix. The proof of `pts_assignments` needs a polynomial bound on 3^m in the input size. In `pts_trials` a supplied unary N ≥ 3^m pays for generation and screening. With m = |W|, `tryPattern_filter` proves that removing oversized sides preserves the first successful trial.
* On natural indices with a Boolean adjacency matrix, vertex and region lists and unary k, `pts_network` costs the exact ordered multigraph including repeated arcs. On pairs of a natural number and a bit, `pts_sink` and `pts_crossing` return a presence flag and the first match with a default. `pts_eraseArc` removes just the first copy, preserving order.
* `descent_size` bounds the combined size of the remaining arcs and reached list by strict decrease. `grow_size` proves exact conservation of network code size on augmentation. The two bounds apply to arbitrary coded vertices with decidable equality.

**Remaining gaps.** G1 still needs integration of padding and mark lists with the typed schedule, the full coded trial including terminal sets and the final split predicate, residual recursion and repeated augmentation costs, first-success search, recursive construction and routing, binary bag transfer, scoring and vertex recovery costs and the combined treewidth running time. The height-dependent route still assumes valid highest bags. G4 needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness reduction remains open.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.13, 18 pages. Two cached Tectonic renders agreed byte for byte. SHA-256 `7548ca67759b807b8295ff30fae89b27b5f0499113a78f4283e1b3e63ebdd839`. The existing underfull box at line 104 remains.

### Tranche 17 verification

**Incomplete.** On nibbles, 22 December 2026 UTC, Lean 4.35.0 compiled the final PatternCost module with `--trust=0 -DwarningAsError=true` against the preceding verified library outputs. The three changed Lean files have no matches for sorry, admit, native_decide or unsafe. The audit source adds four-mark screening and ordered adjacency copies on a two-vertex graph with a missing row entry.

The fresh build queued at 22:38:36 with label f494b31b75. Before lock acquisition, PatternCost and the manifest were refreshed for the erasure proof. All 104 staged input hashes matched Git at 74f0288b66. The build held the lock from 22:55:37 to 23:00:43. It compiled 88 of 102 library modules with empty logs and exit zero through Certificate. The disk guard stopped the build before the next module when free space fell below 110 billion bytes. The new module was not reached in this fresh run. The aggregate audit, standard-axiom check and fresh kernel replay have not run for tranche 17. The last verified counts of 7,428 declarations and 5,349 theorems belong to tranche 16 only.


### Tranche 17 verification completed in the successor lane

On nibbles on 23 December 2026 UTC at head `161e52a00d`, the disk guard allowed a changed-scope build only. All 101 unchanged source hashes matched the verified tranche 16 manifest. With those outputs and cached dependencies, Lean 4.35.0 rebuilt PatternCost, the aggregate import and HasseJumpAudit using `--trust=0 -DwarningAsError=true`. The standalone audit matched byte for byte, reporting 102 modules, 7,484 declarations and 5,394 theorems, including 56/45 in PatternCost. Dependencies were propext, Classical.choice and Quot.sound only. Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) exited 0 at 00:13:37 UTC. This supersedes the outstanding audit and replay above. The full clean rebuild remains deferred.

## Tranche 18

[MarkCost](lean/MathProofs/HasseJump/MarkCost.lean) restores the original vertex order after adjoining the prefix of fresh marks to a repetition-free interface list. This matters because assignment order can change which split succeeds first. `markList_eq` identifies the exact list, `markList_length` proves its length is 4k+1 under the fork hypotheses, and `screened_cut` preserves the typed terminal search result. On natural indices, `pts_screenedMarks` composes prefix selection and screening given the length bound and an available unary N ≥ 3^(4k+1).

[TrialCost](lean/MathProofs/HasseJump/TrialCost.lean) costs ordered sources, sink lists and decoding of a supplied list of reached ports. `trial_spec` relates decoding to the typed trial under equality of the represented cut. For repetition-free lists `checkSplit_spec` identifies the Boolean test with the full split predicate, including closure in both edge directions and both balance inequalities. `pts_checkSplit` costs the test. For a repetition-free region and marks listed in vertex order, `chooseSplit_terminalCut` proves that mapping a correct residual routine across screened patterns and filtering returns the same first success or empty default. `pts_chooseSplit` assumes polynomial cost of that routine and the pattern list. It costs an eager scan, with no short-circuit speedup claimed.

**Remaining gaps.** G1 still needs a costed implementation of residual descent, unwinding and repeated augmentation, construction of the padding within the target time, and end-to-end composition of the natural-index and typed schedule representations. Recursive schedule construction and routing, binary bag transfer, scoring and vertex recovery costs and the combined treewidth running time remain open. The height-dependent solver assumes valid highest bags. G4 still needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness reduction remains open.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.14, 19 pages. Two cached Tectonic renders matched byte for byte. SHA-256 `15993311ecf55fe1452416f08006350efccda6b92b76e15882f60d0d02696f66`. The pre-existing underfull box at line 104 remains.

### Tranche 18 verification

On nibbles on 23 December 2026 UTC at Lean head `16b06d625e`, a bounded, locked build reused the preceding outputs and rebuilt MarkCost, TrialCost, the aggregate import and HasseJumpAudit with Lean 4.35.0, `--trust=0 -DwarningAsError=true`. Library logs were empty. The audit exercises out-of-order interface input, sink and cut lists, valid and invalid splits including a reverse crossing, and the first of two passing trials after a rejection. The four changed Lean files contain no sorry, admit, native_decide or unsafe. Across the PR the only textual match is ordinary prose in a research doc comment.

Build and standalone audits matched byte for byte on 104 modules, 7,526 declarations and 5,428 theorems (+42 and +34). MarkCost contributes 14/12 and TrialCost 28/22. The only axioms were propext, Classical.choice and Quot.sound. Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) exited 0 at 00:21:42 UTC after 253 seconds. All 106 family input hashes remained unchanged. Free space was about 106.7 GB at the build checks. Both tranches used cached dependencies and unchanged imports under the disk guard.

## Tranche 19

[ResidualCost](lean/MathProofs/HasseJump/ResidualCost.lean) implements residual recursion with bounded folds. The descent stack stores each removed arc once. Twice the code size of the remaining network plus the sizes of the reached list and stack never increases. The final sink check covers a sink reached on the last arc. On unwinding, an endpoint and network grow by at most twice the prefix size. The decoded result agrees with the recursive search (`search_spec`). The outer loop preserves network size on success and freezes a closed set on failure. Theorems `cutList_eq` and `pts_cutList` give equality and polynomial cost for every unary budget, including zero. Minimality still needs the capacity promise of `cut_spec`.

[ForkCost](lean/MathProofs/HasseJump/ForkCost.lean) composes this routine with network generation, ordered marks, screening, decoding and first-success selection. For a repetition-free vertex list and interface length at most 4k, `runFork_time` gives polynomial time in 3^(4k+1) plus input code size in every cost model. The input includes unary k, the vertex list, adjacency matrix, region and interface. The proof builds its own unary padding by repeated multiplication. With repetition-free region and interface and interface contained in the listing, `forkSplit_eq` identifies the decoded result with `terminalCut` at the prescribed marks. This equality concerns natural indices.

**Remaining gaps.** G1 needs the bridge from natural indices to typed schedules, recursive schedule construction and routing, binary bag transfer, scoring and vertex recovery costs and the combined treewidth running time. The older height-dependent solver assumes valid highest bags. G4 needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness reduction remains open.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.15, 19 pages. Two cached Tectonic renders matched byte for byte. SHA-256 `67ffab3700e8b5e8c86b9e2cb289b2243dbe2598a58ee48a85a784a21001058f`. The existing underfull box at line 104 remains.

### Tranche 19 verification

On nibbles on 23 December 2026 UTC at Lean head `534b0d6028`, the bounded build under the shared lock reused the tranche 18 dependencies and unchanged outputs. It rebuilt PatternCost, MarkCost, TrialCost, ResidualCost, ForkCost, the umbrella and HasseJumpAudit with Lean 4.35.0, `--trust=0 -DwarningAsError=true`. All library logs were empty. The audit checks a full coded fork, a second augmentation requiring a reversed arc, budget exhaustion and stability with excess fuel. The changed Lean files contain no sorry, admit, native_decide or unsafe. The sole textual match across the PR is in a research doc comment.

Build and standalone audits matched byte for byte on 106 modules, 7,613 declarations and 5,488 theorems (+87 and +60). ResidualCost contributes 65/45 and ForkCost 22/15. The only axioms were propext, Classical.choice and Quot.sound.

Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) completed at 01:34:14 UTC. The first wrapper did not retain the checker exit code. A bounded confirmation run from 02:38:49 to 02:43:18 UTC exited 0 with identical output. All 108 input hashes still matched. Free space at the final check before replay was 103.6 GB decimal.

## Tranche 20

[Transfer](lean/MathProofs/HasseJump/Transfer.lean) proves `HasseJump.Frontier.Transfer.run_correct`. Given a coded strict order P, an upper bound t on Hasse treewidth and a matrix of nonnegative binary weights, the computed list equals the indices of an extension whose bump weight dominates that of every extension. This includes empty orders. The solver uses the width promise only in its proof and does not diagnose an invalid bound.

* [Transport](lean/MathProofs/HasseJump/Transport.lean) proves that renaming vertices by an injection preserving and reflecting adjacency preserves the first passing split. The proof tracks the first copy of an erased arc, the reversal test, the order of assignments and the empty default. It needs no surjectivity onto the new vertex type.
* [Indexed](lean/MathProofs/HasseJump/Indexed.lean) uses the costed list search at each recursive fork. `indexed_eq` identifies the entire numerical schedule with the renamed typed schedule. `eval_map` preserves the entire weighted table. `optimize_correct` gives the fork bound n, bag bound 5(t+1)+1 and vertex recovery with natural arithmetic.
* [Transfer](lean/MathProofs/HasseJump/Transfer.lean) implements projection, expansion, absorption and evaluation with binary words. `decode_table` works on arbitrary numerical schedules. The binary solver tags weights, takes the maximum word, extracts the decision bits and applies the shared `Binary.finish_correct`. The local result `pts_output` includes both finding the best word and recovering vertices from the final table and order code.
* [Routing](lean/MathProofs/HasseJump/Routing.lean) materializes a matrix for either child in polynomial time. `entry_route` handles missing cells and rows. `routed_eq` identifies this evaluator with the predicate-based one used in `run`. Each leaf folds over its filtered bag square in reverse order. The word length grows by at most one per step beyond the initial bound on the accumulator and weights. For receiving bag length b, `pts_leaf` and `pts_transfer` include state generation given unary padding at least Q(b) = (b+4)^(2b+4).

**Remaining gaps.** G1 needs a costed implementation of the two recursive traversals, including region and interface updates, scheduling and storage, bounds on all intermediate table and word sizes, sufficient padding for the full execution and the combined treewidth running time. The local cost results charge the actual input tables. The older height-dependent solver assumes valid highest bags. G4 needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness reduction remains open.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.16, 20 pages. Two cached Tectonic renders agreed byte for byte. SHA-256 `a08f61cce2df140a15c01e762638583c602e89bab4013902859821c587c7e81c`. The existing underfull box at line 104 remains.

### Tranche 20 verification

On nibbles on 23 December 2026 UTC, the bounded build at Lean checkpoint `31c2ea3226` held the shared lock and reused unchanged outputs and cached dependencies. It rebuilt 16 library modules, the umbrella and HasseJumpAudit with Lean 4.35.0, `--trust=0 -DwarningAsError=true`. All library logs were empty. The ten changed Lean files contain no sorry, admit, native_decide or unsafe. The only textual match across the PR is a word in a research doc comment.

Build and standalone audits agreed byte for byte on 110 modules, 7,785 declarations and 5,613 theorems (+172 and +125). Only propext, Classical.choice and Quot.sound occur. The four new modules contribute 51/41 (Transport), 62/45 (Indexed), 34/23 (Transfer) and 23/14 (Routing). Terminal and VertexOrder each add one theorem. New evaluations cover the empty order, unequal weights on two competing covers, a shared endpoint at a join with different child bags, and a permuted seven-vertex listing forcing a fork.

Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) ran from 03:16:09 to 03:20:23 UTC and exited 0. All 112 input hashes matched the Lean checkpoint and stayed unchanged through replay. The lowest free space at the build checks was 103,517,814,784 bytes.

## Tranche 21

[Regions](lean/MathProofs/HasseJump/Regions.lean) proves `Transport.pts_regions`. Given a duplicate-free interface, at most 4k+1 marks and unary padding at least 3^(4k+1), a single polynomial-time operation in every cost model searches for a split and returns the ordered parent bag, left and right regions and their interfaces. Membership tests for the separator, fresh marks and both sides compose under union, intersection and difference. Filtering the original listing restores its order. The result is local to a fork.

[Storage](lean/MathProofs/HasseJump/Storage.lean) proves `Transfer.fits_routed` for any schedule with f forks and bag lengths at most b. Write u = Q(b+1) and d for the coded size of the supplied weight matrix. Each returned table has at most u rows, each state has coded size at most u and each word has length at most m = d + 2 + b² + 2f. The coded size bound is u(u + 3m + 2) + u + 1. The key step in [BinaryBounds](lean/MathProofs/HasseJump/BinaryBounds.lean) is that the right input of a join needs only a word length bound. Copying a word into several expanded rows does not increase its length.

For the actual solver, `plan_size` uses b = 5(t+1)+1, f ≤ n and `tagged_size` to bound the root table in terms of the raw weights. With L(a,x) = ax+a+1 and raw coded size D, one can use d = L(n,L(n,3(n²+D+2)+1)). These bounds include empty input.

**Remaining gaps.** G1 needs costed recursive schedule construction and evaluation, including integration of the local region update, scheduling, storage of pending regions and results, temporary workspace bounds, generation of sufficient padding and the combined treewidth time bound. The older costed solver still depends on height. G4 needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness reduction remains open.

[Paper](preprints/hasse-jump-treewidth/paper.pdf), Theorem 11.17 and the preceding fork calculation, 21 pages. Two cached Tectonic renders agreed byte for byte. SHA-256 `c87ea55b6dd649bfd222b88e4df81932cecd66f3c2fee8065432a9bcd039c7de`. The existing underfull box at line 104 remains.

### Tranche 21 verification

On nibbles on 23 December 2026 UTC, the bounded build reused unchanged outputs and cached dependencies under the shared lock. Lean 4.35.0 rebuilt 12 library modules, the umbrella and HasseJumpAudit with `--trust=0 -DwarningAsError=true`. The final Lean inputs are at `1b0c1449f6`. All five changed Lean files are free of sorry, admit, native_decide and unsafe.

The build and standalone audits agreed byte for byte on 112 modules, 7,811 declarations and 5,635 theorems. Regions adds 8 declarations including 6 theorems, Storage adds 17 including 15 theorems, and BinaryBounds adds one theorem. Only propext, Classical.choice and Quot.sound occur. Fresh kernel replay (`leanchecker --fresh -v HasseJumpAudit`) ran from 03:44:50 to 03:49:02 UTC and exited 0. All 114 input hashes matched after replay. The last pre-replay disk check showed 103,476,502,528 bytes available.

## Tranche 22

The [paper](preprints/hasse-jump-treewidth/paper.pdf) after Theorem 11.17 gives a written implementation combining schedule construction and evaluation. Search uses the original cover matrix throughout. Each pending visit carries a separately routed matrix for leaf evaluation. The join pops right before left and transfers left before right. A subtree with f forks takes 3f+1 stack operations, preserving both stack tails. The proposed fold uses 3n+1 iterations, at most 2n+1 pending records and n+1 saved results. One unary Q(b+1) suffices for both local padding requirements. This argument has no new Lean theorem.

### Tranche 22 verification

An independent stack check enumerated every ordered full binary tree through ten forks (23,714 shapes including the leaf). It assigned distinct paths to leaves, compared ordered pairs at the root with recursive evaluation and checked the step count and both stack bounds. This checks control flow only. Two cached renders agreed byte for byte, 22 pages, SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. The line 104 underfull box persists.

On nibbles, 23 December 2026 UTC, free space was already 100,929,576,960 bytes at entry, below the 102 GB build cutoff, and subsequently fell below 100 GB. No Lean build or fresh replay ran. All 114 inputs matched the final tranche 21 manifest. The HasseJump library, umbrella and audit scanned clean for sorry, admit, native_decide and unsafe. The previous audit remains 112 modules, 7,811 declarations and 5,635 theorems with propext, Classical.choice and Quot.sound only.

**Remaining gaps.** G1 needs costed recursive schedule construction and evaluation, including integration of the local region update, scheduling, storage of pending regions and results, temporary workspace bounds, generation of sufficient padding and the combined treewidth time bound. The older costed solver still depends on height. G4 needs signed bag transitions and costs, implicit conditioned counting, efficient ranking and unranking, clique-width algorithms and orientation, and both ETH reductions. The separate forest-modulator hardness reduction remains open.

## Tranche 23

**PARTIAL and UNVERIFIED, 26 December 2026 UTC.** Starting point `500fc31a9b35` already contained the unverified [abstract traversal](lean/MathProofs/HasseJump/Traversal.lean). The final Lean inputs for this tranche are at `fd7bc261ee5d65831afba388c7a8608ebfa398c7`. The [proof map](lean/docs/hasse-jump.md#tranche-23-drafts) lists the declarations and their files. All theorem names below refer to source awaiting verification.

### G1. Schedule selection and traversal

[Construct](lean/MathProofs/HasseJump/Construct.lean) factors the schedule argument through `buildWith_checked`. Its Boolean test checks only the recursive splits actually reached. The earlier universal split hypothesis implies this test. [Terminal](lean/MathProofs/HasseJump/Terminal.lean) derives acceptance from a width witness, and [Transfer](lean/MathProofs/HasseJump/Transfer.lean) derives weighted recovery from acceptance alone. This distinction matters when a small guess succeeds below treewidth.

[ScheduleSearch](lean/MathProofs/HasseJump/ScheduleSearch.lean) tries guesses from zero with n as fallback. The true Hasse treewidth w is at most n and passes. Hence the chosen t is at most w, with no monotonicity assumption. `automatic_correct` takes only the coded order and raw binary weights. `automatic_fits` concerns the particular schedule used for that guess. There is no exact width computation or explicit decomposition output.

In [TraversalCost](lean/MathProofs/HasseJump/TraversalCost.lean), the input of `solve` encodes the order, unary t and raw weights. The proof of acceptance is erased. `fromWidth` packages a supplied valid upper bound. `solve_eq` relates the result to the recursive binary solver. `solve_correct` and `solve_width_time` concern the same function. Write k = t+1, b = 5k+1 and u = Q(b+1) = (b+5)^(2b+6). The proposed time in each cost model is `C ((u+1)(n+D+1))^E` where D is raw weight code size. It includes cover extraction, tagging, unary power generation, separator search during the final traversal, table processing and vertex output.

The step must be polynomial even on arbitrary accumulators. [StackStep](lean/MathProofs/HasseJump/StackStep.lean) limits both receiving bags and the restored boundary to b and uses u ≥ 3^b. [StackInvariant](lean/MathProofs/HasseJump/StackInvariant.lean) shows why those guards preserve reachable steps. [StackSize](lean/MathProofs/HasseJump/StackSize.lean) charges the entire store for every prefix up to 3n+1. With L(a,x) = ax+a+1 and m = tagged size + 2 + b² + 2n, a work record costs at most R = n + 2L(n,n) + L(n,3n+1) + 7 and a result costs at most A = L(n,n) + L(u,u+3m+2) + 1. The bound on both stacks together is L(2n+1,R) + L(n+1,A) + 1.

**Remaining cost gap.** `selected_time` has a Runs assertion for `solve` on an already accepted input. The cost of computing that input, including partial failed traversals and the successful test, remains open. This is not a time theorem for `automatic`.

### G4 and ETH

[SignedBags](lean/MathProofs/HasseJump/SignedBags.lean) uses the existing weak-order gluing theorem of URMTreewidth and the actual HasseJump bag code. For two compatible orders with a and b levels, c shared classes and p visible pins, the signed mass is σ(a,c)σ(b,p), where σ(r,p) = (−1)^(r+p). Taking p = c gives the join and p = b inserts pins. Losing a class in `forget` changes the sign once. A signed table invariant over all choices, implicit conditioned counts, binary costs, efficient ranking and unranking and the clique-width extensions remain open.

[SixCycle](lean/MathProofs/HasseJump/SixCycle.lean) uses two private indices per arc of a loopless digraph. The draft bounds original diagonals by an induced DAG and bumps on each six-cycle by two. A topological ranking supplies the converse. On 2n+4m vertices the target jump count is n+2m+dfvs−1 with subtraction truncated at zero. [SixCycleWidth](lean/MathProofs/HasseJump/SixCycleWidth.lean) attaches one four-index leaf per arc before doubling the bags, giving max(2t+1,7). The written note uses smaller bags to obtain max(2t+1,2). The coded reduction, its polynomial cost, the ETH implication and the thin Hitting Set reduction remain open. The separate forest-modulator hardness route remains outside this result. G3 and G5 retain their earlier status.

### Tranche 23 checks

No Lean build, audit execution, axiom readout or fresh kernel replay ran. Builds and installs were excluded on xanthe. The dispatcher catalog contained no approved PR #196 verification profile targeting bakkie. Direct worker connections were barred. The tranche 21 audit numbers apply to its own inputs only.

A static traversal of project imports counted 130 modules including the umbrella (78 HasseJump, 43 HasseTreedepth and 9 URMTreewidth). This is the expected count in [HasseJumpAudit](lean/HasseJumpAudit.lean). The 130 sources and audit scanned clean for `sorry`, `admit`, `native_decide` and `unsafe`. The audit adds 19 `#print axioms` queries, runtime examples and checks of the dependency closure. These checks still need to run. The required follow-up is a fresh pinned Lean 4.35.0 / Mathlib 56a00585 build with trust zero and warnings as errors, audit of the whole closure for only propext, Classical.choice and Quot.sound, and fresh kernel replay.

The following Python replays passed with `python3 -B` from the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). They test finite mathematical and control-flow cases independently of Lean.

| Replay | Observed result |
|---|---|
| [jump_schedule_search_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_schedule_search_replay.py) | 47 graph cases, 11 failed guesses including one below the root, 19 accepted forks. Checked bag sizes, connected occurrences and edge coverage. |
| [jump_bag_signs_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_bag_signs_replay.py) | Through six vertices, 84 overlap sizes, 94,692 compatible order pairs and 5,316 projections. |
| [jump_has_tw_eth_c6_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_has_tw_eth_c6_replay.py) | 70 digraphs by exhaustive acyclic matching and subset search. |
| [jump_c6_certificates_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_c6_certificates_replay.py) | All 4,166 loopless digraphs through four vertices with a source path decomposition, including the empty graph, and 46,298 induced DAG rank witnesses. |

The [TeX](preprints/hasse-jump-treewidth/paper.tex) SHA-256 is `146cf6e0115283897eb31d9506fb02eccd55a564a58ba290aa6ad55ac9013c44`. Static checks found balanced environments and braces and all 30 references resolved among 25 distinct labels. The 22-page [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the tranche 22 render with SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. A coordinator render and inspection of the new source are pending.

## Tranche 24

**PARTIAL and UNVERIFIED, 26 December 2026 UTC.** The starting revision was `6c62822f315ea806852bd8495a19b496f81f14b5`. The final Lean inputs are at `11ae8f744d62ed9bacccd918ee8a50c62dd3027c`. The paper and [proof map](lean/docs/hasse-jump.md#tranche-24-drafts) are at `e1c53fdf4`. All new theorem names below refer to source awaiting verification, including the dependencies added in tranche 23.

### G1. Cost of the full search and recovery

[GuessCheck](lean/MathProofs/HasseJump/GuessCheck.lean) checks a guess t on ordered region and interface lists. For k = t+1 the checker restores each interface in vertex order and caps it at 4k. On reached forks the cap changes nothing. `Probe.expand_eq` uses injective renaming to compare the numerical cut and split test with their typed versions, including the default when search fails. `Probe.visit` accounts for an arbitrary pending tail. Charging each record twice its interior size plus one allows both children and the fork. A failed check anywhere clears the stack. The proposed `Probe.test_cover` identifies 2n+1 steps with the recursive predicate for every t.

[GuessCost](lean/MathProofs/HasseJump/GuessCost.lean) bounds each prefix by L(2n+2,2L(n,n)+1)+3 with L(a,x) = ax+a+1. The interface cap bounds the mark count even on arbitrary accumulators. The cost includes generating unary padding of size 3^(4k+1). [SeekCost](lean/MathProofs/HasseJump/SeekCost.lean) uses the guess as the accumulator of a fold of length n. The list elements only count iterations. A successful guess stays fixed, so the bound includes repeated successful tests even in a strict fold. No monotonicity of acceptance is assumed. For the chosen t and coded order size s, `guess_time` targets a polynomial in 3^(4(t+1)+1)+t+s.

[AutomaticCost](lean/MathProofs/HasseJump/AutomaticCost.lean) uses `guess_spec` to bound t by Hasse treewidth w. Put u = Q(5(w+1)+2) = (5w+11)^(10w+18). For the weighted list from `automatic_correct`, the time in `automatic_time` is bounded by `C ((u+1)(n+D+1))^E` for raw weight code size D. The order, weights and accepted guess are packaged inside the computation. The input supplies no schedule, width bound or padding. The same argument charges forming unit weights for `minimumJumps`. The cost model is unchanged.

[JumpResult](lean/MathProofs/HasseJump/JumpResult.lean) scans the returned indices in the order matrix. The target of `jumpResult_correct` is the pair consisting of n−1−maxBumps with truncated subtraction and the indices of an extension in `minJumpExts`. The empty order gives zero and the empty list. `jumpResult_bound` targets `C ((w+2)^(73(w+1)) (n+1))^E` for the same function, including the scan. This estimate uses `width_factor` and the output list size bound (n+1)².

**Remaining gaps.** G1 still needs the Lean build, axiom audit and replay. The algorithm uses a schedule internally and need not identify exact width or output a decomposition. G2 retains its structural bounds. The separate forest-modulator hardness route from #194 remains open. G3 and G5 retain their earlier closed status. For G4 the tranche 23 local signed identities and six-cycle objective and width drafts remain unverified. A complete signed recurrence with binary costs, implicit conditioned counts, efficient ranking and unranking, clique-width algorithms and orientation, the coded six-cycle reduction with its cost and ETH implication, and the thin Hitting Set lower bound remain open.

### Tranche 24 checks

No builds or installs ran on xanthe. A static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) counted **135 project modules** including the umbrella, comprising 83 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. Those sources and the audit scanned clean for `sorry`, `admit`, `native_decide`, `unsafe` and explicit axiom declarations. The five new modules contain 40 theorem headings, including private helpers. The audit adds 23 `#print axioms` queries, statement checks and examples, including a failure below the root. No Lean code or audit example was executed here.

**Pending coordinator checks on bakkie.** Both tranches need a fresh build of the pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` project with `--trust=0 -DwarningAsError=true`, execution of the audit including the dependency closure and axiom queries (only `propext`, `Classical.choice` and `Quot.sound` allowed), and fresh kernel replay with `leanchecker --fresh -v HasseJumpAudit`. Tranche 21's audit counts and build log apply only to its inputs.

Seven finite replays passed with `python3 -B` from the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). They exercise reference computations and small instances independently of the pending Lean checks.

| Replay | Observed result |
|---|---|
| [jump_probe_cost_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_cost_replay.py) | All 8,191 Boolean masks through length 12, 56 graphs and 71 probes. Of 15 failures, two occurred below the root. One graph required successive rejections. At most 37 active steps and peak stack code size 957 in these cases. A separate nine-vertex test rejected the left child in two steps including the root and discarded the pending right leaf. |
| [jump_automatic_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_automatic_replay.py) | 168 comparisons with literal extensions, including two after a failed guess and 18 routed forks. Checked tagged scores, recovered arcs, list validity and the unit-weight jump value. |
| [jump_schedule_search_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_schedule_search_replay.py) | 47 graphs, 11 failed guesses including one below the root, 19 accepted forks. |
| [jump-dp-replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump-dp-replay.py) | 2,280 objective comparisons, 70 height-two gadget checks and 76 pair-lift counts. |
| [jump_bag_signs_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_bag_signs_replay.py) | Through six vertices, 84 overlap sizes, 94,692 compatible pairs and 5,316 forget steps. |
| [jump_has_tw_eth_c6_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_has_tw_eth_c6_replay.py) | 70 digraphs by exhaustive matching and subset search. |
| [jump_c6_certificates_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_c6_certificates_replay.py) | 4,166 digraphs with bag checks and 46,298 induced DAG rank witnesses. |

[TeX](preprints/hasse-jump-treewidth/paper.tex) SHA-256 `73803cb0da69d795e313d2d30627c79b4cc58f63db13a107f5e10609e070219e`. Static checks found balanced environments and braces and all 31 references resolved among 26 distinct labels. The 22-page [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the tranche 22 render with SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. Rendering and inspection of the current TeX are pending a coordinator build.

## Tranche 25

**PARTIAL and UNVERIFIED, 26 December 2026 UTC.** The starting revision was `1de108d4bfb6e44ac06f22866c5ec73f00a0af5d`. The final Lean inputs are at `07859577ffa84b8702590cca6ecb7b9a594075cb`. The [paper source](preprints/hasse-jump-treewidth/paper.tex) and [proof map](lean/docs/hasse-jump.md#tranche-25-drafts) were updated at `24f1067c3`. The following statements describe proof drafts. No build evidence is claimed for tranches 23, 24 or 25.

### G2. Counting with a supplied modulator

[Relabel](lean/MathProofs/HasseJump/Relabel.lean) and [CodedPairs](lean/MathProofs/HasseJump/CodedPairs.lean) transport the objective and optimal lists to numerical matrices. In `KnownPairs` each even index is immediately followed by its next odd index as a bump in every optimum. The source in [ModulatorReduction](lean/MathProofs/HasseJump/ModulatorReduction.lean) is a coded order and a valid deletion list leaving stars. Only the existence of centres is required. The single query supplies a height-at-most-two order, a valid deletion list leaving a forest of component diameter at most five and the exact optimum max(n−1,0). The parameter and vertex count double, and the answer equals the source extension count.

`Modulator.pts_query` includes writing the list and optimum. `source_size` bounds the input code by 12(n+1)². In every cost model `extensions_of_minJump` would give an FPT extension counter on the source from an FPT minimum-jump extension counter on the target. The remaining step for this hardness route is the source theorem of #194 with a supplied star deletion set.

### G4. Signed counts and indices

[SignedDecisions](lean/MathProofs/HasseJump/SignedDecisions.lean) uses nonnegative clipping to obtain the optimum score of a feasible required subset. Removing negative edges preserves realization and achieves the clipped score. The original integer weights define each level, including the optimum. The full cover relation remains in the feasibility test even when a decision excludes an edge. `mass_eq` applies cancellation on all Boolean matrices at that level satisfying the decisions. `count_scheduled` uses one scheduled weighted optimization for the level. An extension may contain additional negative bumps.

[PrefixRank](lean/MathProofs/HasseJump/PrefixRank.lean) receives a counter on partial assignments. Unranking asks for the zero branch size and returns an incidence vector. `SignedDecisions.inverse` covers the interval of valid ranks when every cover occurs in the tests. The reference sum is noncomputable and exhaustive. The draft gives no efficient signed recurrence, binary cost bound for the counter or running time for indexing.

### G4. Conditional lower bound for the jump value

[SixCycleCode](lean/MathProofs/HasseJump/SixCycleCode.lean) numbers each private index by its arc position in an arbitrary list of distinct loopless arcs. [SixCycleReduction](lean/MathProofs/HasseJump/SixCycleReduction.lean) targets an order with N = 2n+4m elements and Hasse treewidth at most max(2w+1,7), with w measured on the underlying graph. Subtracting max(n+2m−1,0) from its jump number recovers the minimum directed feedback vertex set size, including on the empty input.

[SixCycleCost](lean/MathProofs/HasseJump/SixCycleCost.lean) charges the matrix, one jump query and decoding the unary answer. The overhead in `runs_feedback` is polynomial in n+1 since the source code has size at most 4(n+1)³, N ≤ 4(n+1)² and the answer is at most N. [SixCycleTime](lean/MathProofs/HasseJump/SixCycleTime.lean) takes a maximum over all possible target widths. `SmallFactor` requires every fixed power of f(w)+1 to be bounded by a constant times (w+2)^(w+1). The power test survives the maximum and an affine change. `feedback_of_jump` transfers a faster algorithm. `jump_lower` assumes the corresponding DFVS lower bound in that cost model. The logarithmic interpretation and application of [Bonamy et al., Theorem 2 and footnote 2](https://arxiv.org/pdf/1707.01470) are written arguments.

**Other gaps.** G1 retains the unverified solver and time drafts of tranches 23 and 24. G3 and G5 retain their earlier closed status. No new verified gap closure is claimed. The clique-width algorithms, orientation lemma and thin Hitting Set reduction remain open.

### Tranche 25 checks

No Lean invocation, build or install ran on xanthe. A static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) found **144 project modules**, including the umbrella, with 92 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. These sources and the audit contained no matches for `sorry`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The nine new modules contain 65 theorem headings including private helpers. The audit adds 47 `#print axioms` queries, statement checks and examples. Those checks have yet to run.

**Coordinator verification pending on bakkie.** Tranches 23 through 25 need a fresh pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` build with `--trust=0 -DwarningAsError=true`, the placeholder scan, the complete audit including the axiom queries and dependency closure, and kernel replay with `leanchecker --fresh -v HasseJumpAudit`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The last completed library audit covers tranche 21.

All 15 Python replays passed with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The finite comparisons below run independently of Lean.

| Replay | Observed result |
|---|---|
| [directed_hasse_profile_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/directed_hasse_profile_replay.py) | 481 directed terms including 480 randomized Hasse DAGs and 359 two-profile fibres in the random cases. |
| [jump-clique-extrema-replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump-clique-extrema-replay.py) | 88 clique-extrema histograms against literal linear extensions and subsets. |
| [jump-dp-replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump-dp-replay.py) | 2,280 weighted and unweighted comparisons, 70 height-two gadgets and 76 pair-lift counts. |
| [jump-hasse-witness-replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump-hasse-witness-replay.py) | 5,450 required subsets on 408 posets and 456 triple lifts. Cycles and loops rejected. |
| [jump-signed-selection-replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump-signed-selection-replay.py) | 1,172 feasible-subset and weighted-optimum histograms against literal orders. |
| [jump_automatic_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_automatic_replay.py) | 168 runs against literal extensions, two following a failed guess and 18 routed forks. |
| [jump_bag_signs_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_bag_signs_replay.py) | 84 overlap sizes, 94,692 compatible pairs and 5,316 forget steps through six vertices. |
| [jump_c6_certificates_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_c6_certificates_replay.py) | 4,166 digraphs with bag checks and 46,298 induced DAG rank witnesses. |
| [jump_c6_code_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_c6_code_replay.py) | 4,166 loopless digraphs through four vertices, 8,307 matrices including reversed arc orders, 149 decoded matching optima and 127 direct jump optima by order ideals. |
| [jump_has_tw_eth_c6_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_has_tw_eth_c6_replay.py) | 70 digraphs by exhaustive matching and subset search. |
| [jump_modulator_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_modulator_replay.py) | 4,474 labelled posets through five vertices. The optimum, count and private pairs matched. Of 127,329 deletion queries, 12,256 attained diameter five. |
| [jump_prefix_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_prefix_replay.py) | 408 naturally labelled orders, 1,632 weight cases, 41,968 prefix counts and 4,713 ranked and recovered winners. Includes contradictory decisions and mixed weights above 100 bits. |
| [jump_probe_cost_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_cost_replay.py) | 8,191 masks, 56 graphs, 71 probes, 15 failures including two below the root, one graph with successive failures, at most 37 active steps and peak code size 957. A separate failed left child discarded the right leaf. |
| [jump_required_subsets_signed_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_required_subsets_signed_replay.py) | 408 naturally labelled Hasse graphs through five vertices and a two-child join with two hidden vertices. |
| [jump_schedule_search_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_schedule_search_replay.py) | 47 graphs, 11 failed guesses including one below the root and 19 accepted forks. |

[TeX](preprints/hasse-jump-treewidth/paper.tex) SHA-256 `abdf750885437e4015f41c844eb8d809b3ab2ad4974ba85e17733ddc7b0033a3`. Static checks found balanced braces and environments and resolved all 33 references among 26 labels. The 22-page [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the tranche 22 render with SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. The updated TeX awaits coordinator rendering and inspection.

## Tranche 26

**PARTIAL and UNVERIFIED, 26 December 2026 UTC.** The clean worktree and the remote PR branch both started at `6c964805d81fee0f21f24bb700608fbde8b73151`. The final Lean inputs are at `6effd0c9e66a34a28cb8a419eb928ba2a56a05f1`. The [TeX](preprints/hasse-jump-treewidth/paper.tex) and [proof map](lean/docs/hasse-jump.md#tranche-26-drafts) were updated in `14aba5e46`. The following statements describe draft proofs.

### G4. Orientation, port bounds and indexing

[CliqueTerm](lean/MathProofs/HasseJump/CliqueTerm.lean) gives relational semantics and a Boolean interpreter for empty graphs, singletons, disjoint unions, recolourings and joins. Its context records the final outside contacts and the label pairs added later. [CliqueProfile](lean/MathProofs/HasseJump/CliqueProfile.lean) refines a current label by the existence of an outgoing cover beyond the cut. If two equal refined labels had different outgoing neighbours, the orders would contain a three-cover chain with adjacent ends.

[CliqueOrient](lean/MathProofs/HasseJump/CliqueOrient.lean) takes an order and an undirected expression for its Hasse graph. Each child receives a different palette of 2k labels. The final cross arcs determine the rectangular joins, including those delayed in the source syntax. A pass clears obsolete outgoing bits, then a second pass moves the merged classes to the requested palette. Both maps are idempotent. [CliqueBatch](lean/MathProofs/HasseJump/CliqueBatch.lean), [CliqueFork](lean/MathProofs/HasseJump/CliqueFork.lean) and [CliqueJoin](lean/MathProofs/HasseJump/CliqueJoin.lean) implement these operations by ordinary instructions. The draft `orient_correct` returns directed covers with the original vertex names and base labels, both added bits false at the root and length at most L(4k+1)² for input length L.

[CliquePorts](lean/MathProofs/HasseJump/CliquePorts.lean) bounds each direction by one port per label in every subterm of a directed presentation. The proof allows extra arcs between comparable elements. [CliqueAnnotation](lean/MathProofs/HasseJump/CliqueAnnotation.lean) records two bits per vertex and two ordered matrices of child label pairs per union. A selected pair determines two ports. Conversely the ports and the matrix bit determine the pair. Each used slot is closed before the remaining ports are passed to the parent. [CliqueShape](lean/MathProofs/HasseJump/CliqueShape.lean) preserves the binary cut tree with the named leaves. The converted expression therefore needs at most L(32k²+2) questions.

[CliqueIndex](lean/MathProofs/HasseJump/CliqueIndex.lean) applies signed cancellation at the original integer optimum to each annotation prefix, then uses separation for the ranking and unranking theorem. The sum is exhaustive. It counts required subsets and can return their decision vectors. It gives no efficient counter for the prefixes.

**Open work.** No newly verified gap closure is claimed. The conversion needs a formal cost proof. The expression finder, MSO and extrema algorithms, efficient signed recurrence and conditioned counts, binary costs and running times for indexing remain open. The six-cycle lower bound still assumes the source lower bound, and the thin Hitting Set reduction remains written only. G1 awaits verification of the solver and time proofs. G2 still needs the #194 source hardness result for extension counting with a supplied deletion set to stars. G3 and G5 retain their earlier closed status.

### Tranche 26 checks

No Lean invocation, build or installation ran on xanthe. A static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) found **154 project modules** including the umbrella, comprising 102 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. Those sources and the audit had no matches for `sorry`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The ten new modules have 52 theorem headings, six private. All 46 public headings have corresponding `#print axioms` queries in the audit. The new statement checks, diamond and empty-expression examples and axiom queries have not run.

**Pending coordinator verification on bakkie.** Tranches 23 through 26 require a fresh build with the pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `--trust=0 -DwarningAsError=true`, the placeholder scan, the full dependency audit and axiom readout allowing only `propext`, `Classical.choice` and `Quot.sound`, and fresh kernel replay with `leanchecker --fresh -v HasseJumpAudit`. The last completed library audit covers tranche 21 only.

All 16 Python replays passed with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The 15 scripts from the [tranche 25 table](#tranche-25-checks) reproduced the recorded counts, including 481 profile terms and 88 extrema histograms. The new [orientation replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_orientation_replay.py) produced these results independently of Lean.

| Check | Observed result |
|---|---|
| Input expressions | 408 naturally labelled orders through five vertices, two undirected terms per order and an extra two-label diamond. 1,100 increasing DAG presentations, including 692 with redundant arcs. |
| Directed output | 817 conversions, 86,756 emitted instructions, 2,526 directed rectangles, 1,933 cleared colour bits and 95 splits of base colours. Checked final arcs, labels and length by evaluating the instructions. |
| Exposed endpoints and pairings | 1,760,624 checks of a direction at a cut for a feasible subset. 15,893 annotations with no collisions within any expression. Required subsets were generated from literal extensions. |
| Indexing on converted terms | Signed weak-order masses matched the literal families. 2,990 winners ranked and recovered using 9,736,056 zero-branch prefix queries with unit and mixed integer weights. |

[TeX](preprints/hasse-jump-treewidth/paper.tex) SHA-256 `5d8ced807a0e7ef41fdf9686216140de40405fbdc5013dfd5cf2539367286ae8`. Static checks found balanced braces and environments and resolved all 35 references among 28 distinct labels. The tracked 22-page [PDF](preprints/hasse-jump-treewidth/paper.pdf) is still the tranche 22 render, SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. The current TeX awaits coordinator rendering and inspection.

## Tranche 27

**PARTIAL and UNVERIFIED, 26 December 2026 UTC.** The clean worktree and the PR branch started at `e98e35099c064f8151801185576854394c02deec`. The Lean inputs are at `462446a00466b0d091681af2183717fca598fc67`. The [TeX](preprints/hasse-jump-treewidth/paper.tex) and [proof map](lean/docs/hasse-jump.md#tranche-27-drafts) were updated at `e7682373b6613077ad711eeebafec3f2eb86b421`.

### G4. Reported build failure

The coordinator reported that the bakkie check of `6c964805d81fee0f21f24bb700608fbde8b73151` failed around 03:55 UTC on 26 December. The brief identified instance synthesis and application mismatches in [SixCycle](lean/MathProofs/HasseJump/SixCycle.lean) at the old positions 29:2, 84:47, 93:2, 96:21 and 138:15, among others. The brief supplied locations without the complete diagnostic log. The following are source changes awaiting a new build.

* One arc's comparisons now have a separate decision procedure. The existential search over the finite arc subtype uses that predicate.
* The six Boolean arguments are split before simplifying the concrete implications. No universal decision over the whole statement is requested.
* The selected edges of a cycle are a typed list. `cycle_bound` bounds its filtered length. `covered` gives pointwise membership and a generic counting lemma bounds the union using those lengths. The converse counts pairs by injecting directly into the subtype of selected arcs.

### G4. Tighter width, projection and the conditional lower bound

[TriangleBags](lean/MathProofs/HasseJump/TriangleBags.lean) extends a decomposition along specified edges. [SixCycleWidth](lean/MathProofs/HasseJump/SixCycleWidth.lean) doubles the source bags, then adds four private vertices per arc in successive bags of size three. If an arc exists its endpoints require a source bag of size at least two. This yields 2t+1 even at t = 0, replacing max(2t+1,7). The [coded width](lean/MathProofs/HasseJump/SixCycleReduction.lean) and the maximum over possible target widths use the new bound.

[SixCycleWitness](lean/MathProofs/HasseJump/SixCycleWitness.lean) reads consecutive original pairs from an extension. The complementary deletion set has excess size at most the excess number of jumps. The image of optimal lists is the whole family of maximum induced DAGs. Distinct extensions can have the same image. [SixCycleDecode](lean/MathProofs/HasseJump/SixCycleDecode.lean) transports the projection to numerical positions and returns a valid list of deleted indices.

[SixCycleCost](lean/MathProofs/HasseJump/SixCycleCost.lean) shares the cost proof for one call between the two output formats. [SixCycleOrder](lean/MathProofs/HasseJump/SixCycleOrder.lean) charges two position searches per vertex and bounds the answer list's code size by (N+1)². `runs_extract` charges writing the deletion list, and `runs_feedback_of_order` returns its length.

[SixCycleTime](lean/MathProofs/HasseJump/SixCycleTime.lean) uses a fourth power to absorb the change of width. [SixCycleExponent](lean/MathProofs/HasseJump/SixCycleExponent.lean) compares the power test with a bound of 2^e(w) times a polynomial, where every fixed multiple of e(w) is eventually bounded by (w+1) floor(log₂(w+2)). `binary_lower` takes the corresponding directed feedback vertex set lower bound as an explicit premise and excludes both a jump value algorithm and an optimal list algorithm at height two. The interpretation using real logarithms and the application of the published ETH theorem remain written arguments.

**Open work.** No newly verified gap closure is claimed. G1 awaits verification of the automatic solver and cost bound. G2 still needs #194's source hardness theorem with a supplied star deletion set. G3 and G5 retain their earlier closed status. G4 still needs efficient signed and conditioned counting, binary and indexing costs, the cost of orientation, expression finding, the clique-width algorithms, the source implication from ETH and the thin Hitting Set reduction.

### Tranche 27 checks

No Lean invocation, build, PDF render or installation ran on xanthe. Static traversal of imports from [HasseJumpAudit](lean/HasseJumpAudit.lean) found **159 project modules** including the umbrella, with 107 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. The sources and audit had no matches for `sorry`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The audit adds 40 axiom queries. All 67 public theorem headings across the six-cycle and triangle-bag modules have queries. The statement checks include the filtered cycle length, the 2t+1 bound, list correctness and cost, and the conditional binary time result. The audit has not run.

**Coordinator verification pending on bakkie.** Check the reported failure first, then the full dependency closure for tranches 23 through 27 with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The required evidence includes a fresh build with `--trust=0 -DwarningAsError=true`, the placeholder scan, the complete audit and axiom readout allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. The last completed library audit is still tranche 21.

All 17 Python replays passed with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The 16 earlier scripts reproduced the [tranche 25](#tranche-25-checks) and [tranche 26](#tranche-26-checks) counts. The new [projection replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_c6_projection_replay.py) gave the following results.

| Check | Observed result |
|---|---|
| Cycle patterns | 64 bit patterns and 18 matchings. The two alternating patterns are the only matchings of size three. |
| Bags | 4,166 loopless digraphs through four vertices. Elimination orders gave 5 cases of width zero, 624 of width one, 2,808 of width two and 729 of width three. Checked 99,088 new bags, every coded edge, connected occurrences and the width bound. |
| Projection | 127 targets with at most 18 vertices. An order-ideal recurrence retained both jump extrema for 1,561 distinct projections across these targets. The minimum jump count per projection satisfied the additive error bound. In 1,531 cases the largest jump count gave strict inequality. |
| Image of optima | 153 optimal projections, including 24 inputs with multiple optimal projections. The full family agreed with independent topological tests on all source subsets. Numerical decoding agreed on one representative per projection. |

A separate integer arithmetic check covered 16,770 pairs with 0 ≤ t ≤ 128 and 0 ≤ k ≤ 2t+1 in the fourth-power inequality. For each w from 0 through 128 and d from 0 through 12, both directions of the bit inequalities were checked at f equal to 0, 1, 2, 3, 7, 8, 15, 16, w, w², 2^w and 2^w+1, for 20,124 cases with repetitions. These are finite checks only.

[TeX](preprints/hasse-jump-treewidth/paper.tex) SHA-256 `2f71304248fbedf0a3f144b03841f01efc594bcb80166413097088b3de0dd289`. Static checks found balanced braces and environments and resolved all 36 references among 29 distinct labels. The tracked 22-page [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the tranche 22 render, SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. Coordinator rendering and inspection are pending.

## Tranche 28

**PARTIAL and UNVERIFIED, 26 December 2026 UTC.** The clean worktree and remote PR branch started at `1fad3f333e8a09f8c344d8f8d96d4fef23455484`. The Lean inputs are at `d21dfb78e5db79da4272ff4ccab2d887945ab775`. The [TeX](preprints/hasse-jump-treewidth/paper.tex), [proof map](lean/docs/hasse-jump.md#tranche-28-drafts) and READMEs were updated at `ad5c5d1e18dc0e2d79910ec0d4520d026d0828a5`.

### G4. From thin Hitting Set to a supplied linear expression

The source is the grid problem in [Bonamy et al., §6, Theorem 16](https://arxiv.org/pdf/1707.01470). Each of m thin sets gives at most one column in each of q rows. The construction uses the row and separator marks of Lemma 17. In place of the intermediate clause transformation it uses two witnesses per candidate cell directly in the digraph.

[ThinGraph](lean/MathProofs/HasseJump/ThinGraph.lean) bounds the retained size of an induced DAG by H = 2q+1+2m. Equality retains all the core vertices and both witnesses for one present cell per set. [ThinDecision](lean/MathProofs/HasseJump/ThinDecision.lean) puts the chosen row between consecutive marks, forcing agreement of all retained pairs for that row. The first such pair gives its column. Unrestricted rows use their row index. With n vertices and a arcs in the digraph, the jump number J of the six-cycle order satisfies J+1+H = 2n+2a precisely on yes-instances. This test also handles q = 0. The decoder on an optimal list uses the tranche 27 projection.

[Intervals](lean/MathProofs/HasseJump/Intervals.lean) takes closed integer intervals and labels that distinguish all vertices present at any one time. [SixCycleIntervals](lean/MathProofs/HasseJump/SixCycleIntervals.lean) doubles the source labels, stretches times into blocks and gives each arc its own point of overlap. [ThinPath](lean/MathProofs/HasseJump/ThinPath.lean) gives source pathwidth at most 4q, target pathwidth at most 8q+5 and target treewidth at most 8q+1.

[LinearPins](lean/MathProofs/HasseJump/LinearPins.lean), [LinearLinks](lean/MathProofs/HasseJump/LinearLinks.lean) and [LinearSweep](lean/MathProofs/HasseJump/LinearSweep.lean) emit ordinary single-label operations and singleton unions. One extra colour holds retired vertices. [ThinExpression](lean/MathProofs/HasseJump/ThinExpression.lean) takes an injective arc numbering and a listing of vertices, then constructs one expression on 8q+7 labels for both directed and symmetric evaluation. Its length L is at most (N+1)² for N target vertices. The existence statement chooses the enumerations from the finite types.

[ThinBounds](lean/MathProofs/HasseJump/ThinBounds.lean) gives N+L+1 ≤ 98(q+m+1)⁸. Applying the tranche 27 maximum operation three times covers all parameters through 8q+7. The time calculation assumes a fixed polynomial bound on overhead. There is no machine cost proof for the thin input encoding, preparation of this query and expression, or reading the hitting assignment. Applying the published ETH lower bound is a written argument.

**Gaps.** No new verified closure. G1 awaits verification of the automatic treewidth solver. G2 still requires the source hardness with deletion to stars from #194. G3 and G5 retain their earlier closed status. G4 still needs efficient signed and conditioned counts, binary and indexing costs, orientation cost, expression finding and the clique-width algorithms, as well as the source implications from ETH and the costs above.

### Tranche 28 checks

The coordinator reported that the bakkie build at the tranche 25 head `6c964805d81f` failed in [SixCycle](lean/MathProofs/HasseJump/SixCycle.lean). Comparing that revision with the incoming head confirmed the separate `viaArc` decisions, Boolean case split, typed edge list and filtered-length and union bounds described in [tranche 27](#tranche-27). That module is unchanged in tranche 28. Confirmation here concerns the source changes only.

No Lean invocation, build, installation or PDF render ran on xanthe. Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) found **169 project modules** including the umbrella, with 117 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. The sources and audit had zero matches for `sorry`, `admit`, `native_decide`, `unsafe` and explicit axiom declarations. All 49 public theorem headings across the ten new modules have `#print axioms` queries. There are six private theorem headings. The audit adds statement checks and examples for the decoder and a four-vertex path reusing two colours. These Lean checks have not run.

**Pending coordinator verification on bakkie.** Recheck the failing module and the entire dependency closure for tranches 23 through 28 with the pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The evidence still needed is a fresh `--trust=0 -DwarningAsError=true` build, the placeholder scan, full audit, axiom readout limited to `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. The last completed library audit is tranche 21.

All 18 Python replays passed with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The 17 earlier scripts reproduced the recorded [tranche 25](#tranche-25-checks), [26](#tranche-26-checks) and [27](#tranche-27-checks) counts. The new [thin-set replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_thin_replay.py) gave the following finite results.

| Check | Observed result |
|---|---|
| Grid inputs | All ordered families, allowing repetitions and empty sets, for q = 0, 1, 2, 3 and m from zero through 3, 4, 3, 1 respectively. 920 instances, 519 yes and 401 no. |
| Decision and word | Exhaustive word search agreed with maximum induced DAG size by branching on directed cycles. The word read from one maximum DAG per instance passed exactly on yes-instances. 404 rows of yes-instances had repeated demands. |
| Target optima | 46 cases with n ≤ 11 checked by peeling private columns and branching on row deletions. Nine with at most 20 vertices per side also checked by direct matching enumeration. All agreed with the jump threshold. |
| Width and expression | Checked both interval systems and all edge overlaps. Largest target 286 vertices. Two tie orders sampled per input with a fixed seed. All 1,840 expressions, totalling 1,886,284 instructions with 390,984 colour reuses, gave exactly the target arcs and their symmetrization in the two modes. |

[TeX](preprints/hasse-jump-treewidth/paper.tex) SHA-256 `a8555c86576ecac3f5cc5c77f544ffb32fc4c6b9093c47e9c5621bec932b196b`. Static checks found balanced braces and environments and resolved all 39 references among 31 distinct labels. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the tranche 22 render, SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. Coordinator rendering and inspection are pending.

## Tranche 29

**PARTIAL and UNVERIFIED, 26 December 2026 UTC.** The clean worktree and PR branch started at `342189817db76804f7e1af53865bb7a567246ac7`. The final Lean inputs and audit are at `c0dacf5e0d21e02af85cbd8e96e87061b4dea4ed`. The [TeX](preprints/hasse-jump-treewidth/paper.tex) is at `58f51c224` and the [proof map](lean/docs/hasse-jump.md#tranche-29-drafts) and READMEs are at `49c08ba68`.

### G4. Conditioned counts and indices on the automatic separator schedule

The drafts in `HasseJump.Sheets` count **feasible required subsets**. Each subset contributes once even when it occurs in many extensions. A realizing extension may have extra bumps. For a prefix of incidence bits the weighted query counts members of the original optimum family that agree with the prefix. It returns zero if the prefix excludes all winners.

[RankIndicator](lean/MathProofs/HasseJump/RankIndicator.lean) relates arbitrary statistics of feasible subsets to a signed sum over dense orders. Ties on processed edges specify the subset. [RankPeel](lean/MathProofs/HasseJump/RankPeel.lean) eliminates a whole source block using at most one least successor. The signs of all its insertions sum to a factor of −1 against the remaining order. Counting one sink per path cancels the residual sign.

[RankTable](lean/MathProofs/HasseJump/RankTable.lean) keeps the original score, comparison code and incoming and outgoing bits. It counts every level in the sign, so projection carries no sign and a join corrects for the levels shared by the two restrictions. [RankSchedule](lean/MathProofs/HasseJump/RankSchedule.lean) seeds each fork with the edgeless parent bag and attaches the two children. [RankAutomatic](lean/MathProofs/HasseJump/RankAutomatic.lean) uses the first accepted guess, giving at most n forks and bags of size at most 5(t+1)+1 for Hasse treewidth t.

For bag size b the full table bound is b^b 4^b times the score window size. Unit weights need at most n+1 scores. The full interval for arbitrary binary weights can be exponentially wide. The second recurrence uses only b^b 4^b rows per bag. It takes the numerical maxima for each state from the unconditioned optimizer with negative weights clipped to zero. These targets determine which coefficients to store, including zeros. The signed coefficient uses the original weights and all applicable decisions.

[RankPeakJoin](lean/MathProofs/HasseJump/RankPeakJoin.lean) propagates strict improvement from either input of a join to the parent using a numerical witness at the same state. [RankMagnitude](lean/MathProofs/HasseJump/RankMagnitude.lean) identifies retained coefficients with the full sums and bounds their magnitudes by (a+1)^a for a processed vertices. [RankQueries](lean/MathProofs/HasseJump/RankQueries.lean) identifies the two answers with the reference counts and plugs the optimum counter into zero-based ranking and unranking for any question list covering all covers.

**Gaps.** No new verified closure. G1 still awaits the bakkie build of the automatic solver and cost proofs. G2 still needs the hardness of extension counting with a supplied deletion set to stars from #194. G3 and G5 retain their earlier closed status. G4 now has draft recurrences and row bounds for the two treewidth counts. They are noncomputable finite definitions. The coded implementation, binary arithmetic and machine costs for counting and indexing remain open. The time estimate in the paper is written only. Orientation costs, expression finding, the clique-width algorithms, the machine costs of the thin reduction and both implications from ETH also remain open.

### Tranche 29 checks

No Lean invocation, build, installation or PDF render ran on xanthe. Static source traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) found **183 project modules** including the umbrella, with 131 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. The sources and audit had no matches for `sorry`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. All 92 public theorem headings in the 14 new modules have matching `#print axioms` queries. The audit also includes six statement checks and three examples for the histogram, winner count and pruned row bound. These are source checks only.

**Pending coordinator verification on bakkie.** Tranche 21 remains the latest completed library audit. The coordinator reported a failure at `6c964805d81f` in [SixCycle](lean/MathProofs/HasseJump/SixCycle.lean). The [tranche 27 repairs](#tranche-27) remain in place and that file did not change in this tranche. Recheck it and the full closure for tranches 23 through 29 with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Required evidence includes a fresh `--trust=0 -DwarningAsError=true` build, a placeholder scan, the complete audit, an axiom readout limited to `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`.

All 19 Python replays passed with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The 18 predecessors included the 920 thin-set instances and 1,840 linear expressions from [tranche 28](#tranche-28-checks). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_rank_tables_replay.py) has SHA-256 `8e65f52251f3fd46c156cd5677cf9e22fc315e9a65880e94fd3e304b9c5c1a64`.

| Check | Observed result |
|---|---|
| Inputs | All 408 distinct naturally labelled Hasse digraphs through five vertices, including the empty one. Unit, zero, negative unit and mixed weights using −2^101, 0 and 2^107+1 gave 1,632 cases. |
| Schedules | Seed 19629, one recursive nonadjacent-pair split tree per order, 4,301 forks total. These are stress cases for attachment. They do not run terminal search or test its fork bound. |
| Internal sums | 34,408 empty-prefix tables compared with direct sums on their processed vertices across both modes. 2,416 attachments had vertices hidden inside the child and 61,528 omitted some parent vertices from the child bag. |
| Root sums | 46,812 full conditioned histograms and 46,812 pruned optimum counts agreed with subsets enumerated from literal extensions. The replay includes repeated and conflicting decisions and checks both bits on a noncover. |
| Pruning | Independent dense enumeration chose unconditioned clipped targets. Across 1,029,932 pruned table visits, 2,865,028 stored targets had coefficient zero. |
| Indices | 41,968 prefixes checked against the unrestricted winner families. All 4,713 winning vectors across cases agreed with their lexicographic ranks and were recovered by unranking. |

[TeX](preprints/hasse-jump-treewidth/paper.tex) SHA-256 `1e91adce4868e50b405f706cfc80685988524a50e774780d710a0f93ecf0a0ba`. Static checks found balanced braces and environments, 42 resolved references among 32 distinct labels and matching declarations for all 19 new theorem references. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the 22-page tranche 22 render, SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. Coordinator rendering and inspection are pending.

## Tranche 30

**PARTIAL and UNVERIFIED, 26 December 2026 UTC.** The clean worktree and PR branch started at `9c66e65e38d22fac94ca4b1079c1f14794ff7984`. Lean and audit inputs are at `d1f2daf49773f0378b62876688eacf1e5692d799`. The updated replay is at `d6cfdf305`, the [proof map](lean/docs/hasse-jump.md#tranche-30-drafts) and READMEs at `ea19a602c`, and the [TeX](preprints/hasse-jump-treewidth/paper.tex) and its final README hash at `034c63063`.

### G4. Signed tables on a supplied expression of the covers

The new `HasseJump.Extrema` modules target the **unweighted** histogram of feasible required subsets and the jump number. A subset contributes once even if several extensions realize it or the realization has additional bumps. The input term must supply the actual covers. The undirected version also takes the order, using the earlier 4k-colour conversion. This recurrence makes no claim for a DAG with extra arcs between comparable vertices.

[ExtremaShadow](lean/MathProofs/HasseJump/ExtremaShadow.lean) keeps a relation of links still to come. Pulling it back through a recolouring assigns each arc to its highest link, including partial overlaps. At an active link from i to j, compare the greatest rank of colour i with the least rank of colour j. Equality forces exactly one tied arc if both extrema are attained uniquely and have their respective slots free. [ExtremaLink](lean/MathProofs/HasseJump/ExtremaLink.lean) gives the two implications and the slot update.

Each occupied colour has two tokens and two availability bits. A vertex order with r levels and s tied arcs contributes (−1)^(r+s). For a merged visible order of m levels with a and b distinct visible levels in the two children the extra sign is (−1)^(a+b+m). [ExtremaGlue](lean/MathProofs/HasseJump/ExtremaGlue.lean) glues the visible representatives to one child and then to the other. Several tokens may name the same vertex. [ExtremaFork](lean/MathProofs/HasseJump/ExtremaFork.lean) removes all names from the row calculation. Projection and recolouring need no extra sign.

[ExtremaRun](lean/MathProofs/HasseJump/ExtremaRun.lean) tabulates the result at every constructor. With n vertices, k labels and M = (n+1)(2k+1)^(2k) 2^(2k), the draft has at most M rows per table. Each stored entry on d processed vertices has magnitude at most (d+1)^d. [ExtremaBounds](lean/MathProofs/HasseJump/ExtremaBounds.lean) bounds the scan for a union by M³(4k+1)^(4k) combinations. [ExtremaAnswer](lean/MathProofs/HasseJump/ExtremaAnswer.lean) multiplies by (−1)^n and applies the signed vertex cancellation of tranche 29. The largest degree with a positive coefficient gives the maximum bump count, which can be zero.

**Gaps.** No new verified closure. G1 awaits the bakkie build and audit of the automatic solver and costs. G2 needs the #194 source hardness for counting extensions with a supplied deletion set to stars. G3 and G5 retain their earlier closed status. For G4 the supplied-expression recurrence and domain bounds are unverified drafts. They are noncomputable finite definitions. Machine implementations and costs for orientation, the signed algorithms and indexing, expression finding and the automaton for general DAG presentations remain open. The thin reduction still needs its machine costs, and both lower bounds need their source implications from ETH.

### Tranche 30 checks

No Lean invocation, build, installation or PDF render ran on xanthe. Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) found **197 project modules** including the umbrella, with 145 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. These sources and the audit had zero matches for `sorry`, `admit`, `native_decide`, `unsafe` and explicit axiom declarations. All **91 public theorem headings** across the 14 new modules have matching `#print axioms` queries. The audit also adds seven statement checks and three examples. These Lean checks have not run.

**Pending coordinator verification on bakkie.** Tranche 21 remains the latest completed library audit. The coordinator reported a build failure in [SixCycle](lean/MathProofs/HasseJump/SixCycle.lean) at `6c964805d81f`. The [tranche 27 repairs](#tranche-27) remain in place and that file did not change here. Recheck it and the entire closure for tranches 23 through 30 with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Required evidence includes a fresh `--trust=0 -DwarningAsError=true` build, a placeholder scan, the full audit with axiom readout limited to `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`.

All **20 Python replays passed** using `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The 19 predecessors reproduced their earlier checks, including the 46,812 conditioned histograms and 46,812 pruned winner comparisons from [tranche 29](#tranche-29-checks). The final [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_extrema_tables_replay.py) has SHA-256 `0e9f03f003958cbea1103a40f1e333157cfc4c1d32121ffbaf467e370f6e2a78`.

| Check | Observed result |
|---|---|
| Small expressions | Seed 19630. All 408 distinct naturally labelled Hasse digraphs through five vertices, including the empty one. One directed and one converted undirected term per graph plus a three-vertex test of partial overlap after a paint. All 817 histograms and maxima agreed with subsets from literal extensions. |
| Intermediate sums | Compared 51,526 tables with direct dense-order sums on the active graph. The reference cache had 5,813 distinct inputs. The recurrence produced 1,521,805 nonzero row visits and tested 269,935 merged orders. Zero coefficients are omitted in this replay. |
| Links and flags | 1,108 shadowed links. 47,708 accepted and 7,190 rejected ties. Coalescence encountered 20,249 ties at an extreme. |
| Larger inputs | Six more expressions checked by an independent graph interpreter and closed forms. One 64-vertex chain and four disjoint 36-vertex chains matched the expansions of (1+z)^63 and (1+z)^140. The latter used three colours with central coefficient 93,820,969,697,840,041,204,785,894,580,506,297,666,600. |
| Large one- and two-colour cases | A 128-vertex antichain returned 1. Both 127-leaf star orientations returned 1+127z. The complete two-level order with 64 vertices on each side returned 1+4096z. |

[TeX](preprints/hasse-jump-treewidth/paper.tex) SHA-256 `96ca032712f085b628e911c85fb0d06f373e4954437b23c65df635998601ae1f`. Static checks found balanced braces and environments, 49 resolved references among 34 distinct labels and matching declarations for all 20 new theorem references. The [PDF](preprints/hasse-jump-treewidth/paper.pdf) remains the 22-page tranche 22 render, SHA-256 `61c27e9c67d1b01ce6d3b76ae6aeb8b64ffb874bcdf5e10f94bba2a05d9ea07b`. Coordinator rendering and inspection are pending.

## Tranche 31

**26 December 2026 UTC. PARTIAL and UNVERIFIED.** The clean checkout started at `f3f8cc56422d`. The PR branch had advanced by the coordinator's PDF-only commit `ff5a0fada`. A fast-forward preserved that PDF before any source changes. The last Lean change here is `a880f940f`, the TeX is at `48a1c85e2` and the final replay change is `fd83acd09`. No merge or change to draft status was requested.

### G4 on supplied expressions

[DagAnswer](lean/MathProofs/HasseJump/DagAnswer.lean) takes a vertex listing and a directed expression for an acyclic graph, including redundant arcs. At a cut it refines each base colour by the sets of colours of strict successors and predecessors inside that cut, using reachability in the whole graph. The refined colours determine outside covers. A union adds the cross covers between its two banks. A third bank handles changes of names, including permutations. For a listing without repetitions the proposed bound is $p=3k4^k$ labels and $L(1+\min(n,p))^2$ nodes. The compiler preserves the cut tree and linearity. The root reads the size histogram and jump number on exact covers.

[SlotWitness](lean/MathProofs/HasseJump/SlotWitness.lean) gives a second draft route to recovery. Two degree bits per vertex distinguish feasible selections. Repeated singleton-row tests recover the arcs in at most n rounds. [SlotTables](lean/MathProofs/HasseJump/SlotTables.lean) counts completions under slot decisions using signed histograms on decorated terms with two extra colours. At each free slot m private leaves give a factor $1+mz$. Rational interpolation extracts the two slot requirements and the requested cardinality. Repeated equal decisions have no extra effect and conflicting decisions give zero. At maximum cardinality the selection at any valid index gives a minimum-jump vertex list. An index names a required subset. It does not distinguish all the extensions realizing it.

The [proof map](lean/docs/hasse-jump.md#tranche-31-drafts) lists all modules and the [TeX](preprints/hasse-jump-treewidth/paper.tex) gives the written time estimate. The implementation in that estimate shares the histograms and interpolation coefficients. The Lean definitions involve noncomputable finite sums. No machine running time or verified gap closure is claimed.

**Gaps.** G1 needs the coordinator build and kernel evidence for the treewidth algorithm and costs. G2 still needs the source hardness of counting extensions with a supplied star deletion set from #194. G3 and G5 retain their prior closed status. G4 now has a direct draft algorithm for supplied directed DAGs that bypasses the proposed annotation automaton. The separate automaton and expression finding remain open. Other missing pieces include machine costs for conversion, signed algorithms, indexing and the thin reduction, and the source implications from ETH. The new expression indexing algorithm concerns cardinality. The integer-weight variant of the two-bit uniqueness result still uses an exhaustive reference counter.

### Tranche 31 checks

**No Lean, builds, installs or PDF render on xanthe.** Static traversal of imports from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached **214 project modules** including the umbrella, with 162 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. These modules and the audit have zero source matches for `sorry`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The 17 new modules contribute 87 public theorem headings. The audit has **89 matching axiom queries**, including the newly exposed [Term.paint_scan](lean/MathProofs/HasseJump/CliqueBatch.lean) and the extension [Extrema.histogram_ranked](lean/MathProofs/HasseJump/ExtremaAnswer.lean). Ten statement checks, three examples and one executable check are queued. None of these Lean checks has run here.

**All 22 Python replays passed** using `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The 20 predecessor scripts exited zero, including the 51,526 intermediate tables and six larger examples from [tranche 30](#tranche-30-checks).

| New replay | Observed result |
|---|---|
| [DAG conversion](research/reports/2026-11-29-hasse-jump-treewidth/jump_dag_covers_replay.py) | Seed 19631. All 1,100 forward DAGs through five vertices, including 692 with shortcuts, agreed with literal histograms and maxima. Removed 1,225 redundant arcs. Checked 8,612 intermediate results, including 506 cuts where full reachability differs from reachability inside the cut. Emitted 74,532 nodes, 3,900 cross rectangles and 2,026 mergers. |
| All cuts | 33,867 cuts. Among 19,422 unordered same-colour pairs with nonempty outside, all 3,759 equal refined profiles agreed on external reachability and covers. Of the 5,286 base pairs with differing outside covers, 417 were separated by successors alone and 417 by predecessors alone. |
| Larger DAG | A two-label transitive tournament on 24 vertices lost 253 of 276 arcs. The 405-node output had the coefficients of $(1+z)^{23}$. |
| [Slot interpolation](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_leaves_replay.py) | All 11 naturally labelled orders through three vertices plus five further cases, including two full-vector runs, two four-vertex orders and the converted three-chain. Both extractions matched the literal families on 132 prefixes, including 20 empty fibres. 562 grid visits, 210 histogram evaluations after caching within each case, 89 directly checked against augmented extensions. All 39 indices round-tripped within their size classes. |
| Decoding and realization | All 2,812 feasible subsets of the 408 naturally labelled orders through five vertices had distinct slot vectors within their orders. Parallel column reservations and stable refinement realized each subset. For all 834 maximum subsets the produced list had exactly the selected bumps. |
| Larger slot cases | The one-cover instance with 17 private sinks and 23 private sources gave $1+41z+391z^2$. The upper triangular bipartite order on 128 vertices took 63 parallel rounds. |

The first script uses forward searches and an independent transitive reduction. The second compares the draft's three grids with factorial-scaled Lagrange interpolation in the two copy counts. It also compares the private-leaf expansion before interpolation. These finite tests give no kernel evidence.

| File | SHA-256 |
|---|---|
| `jump_dag_covers_replay.py` | `6f3ad5e32af024d88bb6801fc0e92b7af46f3fa6b54d16e75ca310f144045016` |
| `jump_slot_leaves_replay.py` | `74a9d185c80219fc8ff4e5011f727ec030d132f5d84f9aa8155369da4607b64f` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 31 | `7a6d6ad69775fdc0648d2e195275b840b807653b04249d24452c9bd0db0f64bf` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 30 | `d1fc236bbfeecd771d7a79ddc95690b55496ae65dd9b89306ec0db28f5e7b1b0` |

Static TeX checks found balanced braces and environments, 53 resolved references among 38 distinct labels and matching theorem headings for the 28 new Lean references. The 35-page tracked PDF identifies itself as tranche 30 on its title page.

**Coordinator handoff on bakkie.** The last completed library audit documented here covers tranche 21. A PDF commit supplies no Lean build log. Recheck the [tranche 27 SixCycle repairs](#tranche-27) and all of tranches 23 through 31 using pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Required evidence includes a fresh `--trust=0 -DwarningAsError=true` build, placeholder scan, full audit with axiom readout limited to `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. Rendering and inspecting the tranche 31 paper are pending as well.

## Tranche 32

**26 December 2026 UTC. PARTIAL, UNVERIFIED.** The input head was `d19ccc43c2029494e10063acab047d61afa49560`. The coordinator's bakkie log for `lake build MathProofs.HasseJump` at that head (`~/projects/math/verify-20261226/196.log`) ends with `build_rc=1`. Its 31 error records comprise **30 source diagnostics in ten modules** and the final build failure. The log also contains warnings. The following changes are proposed repairs by source inspection against the pinned toolchain and Mathlib. A fresh run must establish which actually compile.

### Predecessor diagnostics

Line numbers refer to the failed head. The first two commits, `4785c999f` and `174e0f835`, address all ten failed targets. Commits `1018c2292` and `a58d86d6d` cover related warnings and dependent proofs. All four precede the new decoder.

| Module | Lines | Error records | Source change |
|---|---|---:|---|
| [RankIntegral](lean/MathProofs/HasseJump/RankIntegral.lean) | 76, 90 | 2 | Reduce the applied summand functions before rewriting the hidden conditional. |
| [SlotGrid](lean/MathProofs/HasseJump/SlotGrid.lean) | 85, 87 | 2 | Import the finite sum interchange lemma from `Mathlib.Algebra.BigOperators.Group.Finset.Sigma`. |
| [ThinGraph](lean/MathProofs/HasseJump/ThinGraph.lean) | 102 | 1 | Use `Ne.symm` explicitly on the negated equality. |
| [SlotLeaves](lean/MathProofs/HasseJump/SlotLeaves.lean) | 236, 250 | 2 | Simplify membership on the old and enlarged carriers separately using `mem_arcsOf` and `attach`. |
| [SixCycleWitness](lean/MathProofs/HasseJump/SixCycleWitness.lean) | 16 | 1 | Prove agreement of the two Boolean equality implementations in `idxOf` by list induction. |
| [CliqueJoin](lean/MathProofs/HasseJump/CliqueJoin.lean) | 57–65, 88, 94, 104 | 12 | Use the list product notation matched by the membership and length lemmas. Qualify `HasseJump.Clique.finish` to avoid the local name. |
| [CodedPairs](lean/MathProofs/HasseJump/CodedPairs.lean) | 18, 41, 45, 52 | 5 | Rewrite both guards under the corresponding equality or disequality. Specify the lifted carrier and relations for the decidability instances. |
| [StackSize](lean/MathProofs/HasseJump/StackSize.lean) | 93–94 | 2 | Bind the complete application of the safety proof, then rewrite the range length. |
| [TriangleBags](lean/MathProofs/HasseJump/TriangleBags.lean) | 44 | 1 | Reverse the equality in the reflexive ancestor case. |
| [LinearSweep](lean/MathProofs/HasseJump/LinearSweep.lean) | 21–22 | 2 | Indent the branch so that the contacts list is an argument of `batch`. |

The full log includes `CodedPairs`, `LinearSweep` and the later `CliqueJoin` sites beyond the initial list. The reported sites in `SixCycle` (307–308), `StackInvariant` (98–99, 101–102), `Traversal` (102, 108–109, 134) and `SlotGrid` (39, 42) were deprecation warnings. The drafts now use Lean 4.35's conditional lemmas. `TriangleBags` line 102 was a style warning on a local instance. The changes also remove unused simplification arguments in `SignedBags` and `LinearSweep` and apply the same product, position and summand changes at related sites. The predecessor log also contains advisories about imports using the module system. This tranche leaves the project's module layout intact. No clean build is inferred for these files or their dependents.

### G4 progress

Commits `afefd5897`, `6d7ec31a1` and `10daeddfd` add the decoder, connect it to the preceding specifications and extend the audit. Commit `0b87c8d75` updates the paper, [proof map](lean/docs/hasse-jump.md#tranche-32-drafts) and replay notes.

* [SlotMachine](lean/MathProofs/HasseJump/SlotMachine.lean) takes a coded order and bits in incoming, outgoing order at each vertex. It computes the covers and filters by the occupied slots. Each of n passes reads the previous matrix and writes a fresh one. The accumulator always has $n^2$ Boolean entries and code size at most $3n^2+1$. This is a bound on the matrix alone.
* The draft gives polynomial time in the coded input size for the matrix and for the vertex list in every cost model. With at most $2n$ bits, the input size plus one is at most $12(n+1)^2$. The resulting `vertices_time` bound is $C(n+1)^e$ including stable refinement.
* [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean) compares each step with column reservation and identifies the output with the abstract decoder, including words that are too short or too long. For a feasible word it recovers the original selection and gives a realizing list. There is no rejection guarantee on invalid words. For exact directed cover expressions each conditioned size count is at most $2^{2n}$ and the unranked word has length $2n$. At a valid index of the maximum size class the list is optimal.

**Remaining gaps.** G1 awaits the coordinator build and kernel audit of the complete solver. G2 needs the source hardness result for counting extensions with a supplied deletion set to stars from #194. G3 and G5 retain their prior closed status. G4 remains partial. The time bound starts with the word supplied. It excludes computing the word from an index. Machine costs for conversion, signed separator and extrema tables, interpolation, indexing and the thin reduction remain open, as do expression finding, the separate annotation automaton and the source implications from ETH. No new gap is marked verified.

### Tranche 32 checks

**No Lean, builds, installs or PDF rendering on xanthe.** A static import traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) found 216 project modules including the umbrella, with 164 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. The modules and audit have zero source matches for `sorry`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. No deprecated `if_pos`, `if_neg`, `dif_pos` or `dif_neg` remained in the HasseJump imports. The 21 new axiom queries match the 19 public theorem headings in the two modules plus [Binary.product_cell](lean/MathProofs/HasseJump/VertexOrder.lean) and [PrefixRank.unrank_length](lean/MathProofs/HasseJump/PrefixRank.lean). The four statement checks, three examples, executable check and axiom queries are queued. Their Lean results are pending.

**All 23 Python replays passed** with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). These comprise the 22 earlier scripts and [jump_slot_machine_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_machine_replay.py). The latter compares the row-major implementation with simultaneous set deletions, starting from the order and covers respectively. Its reference feasible families come from literal extensions.

| New replay cases | Results |
|---|---|
| 408 naturally labelled orders through five vertices | All 376,293 full words, including 373,481 infeasible ones. All 2,812 feasible selections were recovered and realized. All 834 maximum selections gave exactly the chosen bump set. |
| Reversed numbering and length checks | Repeated all 2,812 feasible cases under reversed numbering, including 834 maximum selections. Each numbering also had 2,812 extended words and 2,811 shortened words. Both implementations agreed on each pass. |
| Triangular bipartite order on 32 vertices | Recovered the diagonal matching. Fifteen passes changed the matrix. |
| Combined | 390,352 word runs and 2,329,806 comparisons of the initial and subsequent matrices. |

Static TeX checks found balanced braces and environments, 56 resolved references among 39 distinct labels and matching theorem headings for all 12 new Lean references. The tracked 35-page PDF is unchanged from the coordinator's tranche 30 render.

| File | SHA-256 |
|---|---|
| `jump_slot_machine_replay.py` | `f3ce06794876e04352592cae8d440810d60747941d9e7e79b32ae4552ecbe9a2` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 32 | `c03463d429a58facaeedf077767ac8418c33577afc6df2d0512d5b7dbb0ef90b` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 30 | `d1fc236bbfeecd771d7a79ddc95690b55496ae65dd9b89306ec0db28f5e7b1b0` |

**Coordinator handoff on bakkie.** Rebuild the new head with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The six-cycle repairs and tranches 23 through 32 still require a fresh `--trust=0 -DwarningAsError=true` build, placeholder scan, complete audit with axiom readout limited to `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. Render and inspect the tranche 32 paper on bakkie. The last completed library audit on record remains tranche 21.

## Tranche 33

**26 December 2026 UTC. PARTIAL and UNVERIFIED.** The clean checkout at `57b098b53768` fast-forwarded to the coordinator's PDF-only commit `11d878b4bc71` before any edits. The coordinator's bakkie log `~/projects/math/verify-20261226b/196.log` for the same Lean sources ends with `build_rc=1` for `lake build MathProofs.HasseJump`. The 49 source error labels break down into **47 location-bearing diagnostics** and two nested `Full error:` explanations in SixCycleCode. The final `error: build failed` is separate.

### Proposed repairs from the bakkie log

The first two checkpoints, `a681deb71` and `56e0b9194`, address all eight failed targets before adding any new modules. The full log also identifies DagBanks, GuessCheck and four more locations in ThinDecision beyond the initial handoff. Lines and counts below refer to the failed head. These are proposed source fixes by inspection. **No target has a confirmed passing rebuild at this head.**

| Module | Lines | Diagnostics | Proposed change |
|---|---|---:|---|
| [SlotProduct](lean/MathProofs/HasseJump/SlotProduct.lean) | 25, 31–32, 40, 42, 58, 60, 71–72, 75, 79, 90–92, 106, 123, 126, 157, 182, 185, 199 | 28 | Set the result of `choices` to `Finset (Finset W)` and type the filter variable before coercing to a set for injectivity. This restores the intended membership and cardinality operations. Split the malformed erase proof into an equality of erased sets and two rewrites. Expose the summands in both bijections. |
| [CodedPairs](lean/MathProofs/HasseJump/CodedPairs.lean) | 22, 67 | 2 | Apply injectivity to an explicit equality. Compose `next_map` with the mapped equality for the lifted pair at the specified vertex. |
| [ExtremaGlue](lean/MathProofs/HasseJump/ExtremaGlue.lean) | 81 | 1 | Reduce the applied function before rewriting the dependent conditional. |
| [RankIndicator](lean/MathProofs/HasseJump/RankIndicator.lean) | 77, 79 | 2 | Expose both summands before rewriting the predicates. Follow-up `07f4d878c` simplifies the vanishing products together. |
| [SixCycleCode](lean/MathProofs/HasseJump/SixCycleCode.lean) | 100 twice, 146, 190 | 4 | Recover the slot and parity using the two bit bounds. Give `List.getElem_idxOf` its bound at the actual index. State the numbering equivalence over `Fin x.target.N` so both inverse applications use the same carrier. |
| [ThinDecision](lean/MathProofs/HasseJump/ThinDecision.lean) | 138, 144–145, 156, 162 | 5 | Resolve equality on six-cycle indices for a general graph before specializing to the nested point type. The scoped instance uses the existing decision procedure for the lift. |
| [DagBanks](lean/MathProofs/HasseJump/DagBanks.lean) | 62–64, 89 | 4 | Import finite option and product instances and give `List.find?_some` the exact Boolean predicate. |
| [GuessCheck](lean/MathProofs/HasseJump/GuessCheck.lean) | 177 | 1 | Rewrite the failed split test directly through the local abbreviations, then reduce the Boolean conjunctions. |

The changes also apply the injectivity fix in [SixCycleDecode](lean/MathProofs/HasseJump/SixCycleDecode.lean) and address linter feedback in SlotStar, DagProfile, RankIndicator and ThinDecision. The build log includes module-system import advisories. This tranche keeps the existing project layout. Inspection used the pinned source declarations for the finite set operations, list methods and Boolean lemmas. It cannot determine which subsequent imports will elaborate.

### Binary indexing and G4

* `25a215503` adds [BinaryIndex](lean/MathProofs/HasseJump/BinaryIndex.lean) and the finite replay. The lower endpoint starts at zero. At prefix p, add the number of completions of p0 to obtain the boundary. Recovery goes right on equality. Ranking goes right on a supplied one. The draft identifies the two modes with [PrefixRank](lean/MathProofs/HasseJump/PrefixRank.lean), accounting for the reversal of the decision list.
* `7816061b5` adds [BinaryIndexCost](lean/MathProofs/HasseJump/BinaryIndexCost.lean). For m questions and replies of at most m+1 bits, the endpoint uses at most m+1+k bits after k steps. The pair of prefix and endpoint has code size at most 9m+6. Pairing the input with the reply before branching charges one evaluation per step. The claimed running time is a polynomial in the coded input size plus m times the per-call bound T, which may depend on width.
* `64ab161ec` adds [SlotBinary](lean/MathProofs/HasseJump/SlotBinary.lean). The count specification takes the low 2n+1 digits of the interpolated query. On an exact cover expression the upper bound on the number of slot words ensures these digits suffice. At each size, the rank of a member recovers its arc matrix. At maximum size a valid binary index yields a minimum-jump vertex list. The conditional time bound includes that final decoding when the order matrix and binary index are accessible in polynomial time.
* `fe2ed9e02` updates the [TeX](preprints/hasse-jump-treewidth/paper.tex), [proof map](lean/docs/hasse-jump.md#tranche-33-drafts) and replay notes. The tracked paper is the 39-page tranche 32 PDF from `11d878b4bc71`. It has not been regenerated for the new section.

**Gaps.** No new verified closure. G1 still needs the full solver build and audit. G2 still needs the source hardness of counting extensions with a supplied deletion set to stars from #194. G3 and G5 retain their prior closed status. G4 remains partial. The new bound assumes a machine for each binary reply, including any computation of the requested cardinality. The signed separator and extrema tables, interpolation, conversion and thin reduction still need machine costs. Expression finding, the separate annotation automaton and the source implications from ETH remain open.

### Tranche 33 checks

**No Lean, builds, installs or paper render on xanthe.** Static import traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached **219 project modules** including the umbrella, comprising 167 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. These modules and the audit had zero source matches for `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The 15 new public theorem headings have 15 matching axiom queries. Six statement checks, two examples and an executable check are queued in the audit. None ran here.

**All 24 Python replays exited zero** with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The 23 predecessors include the tests of six-cycle codes, the thin reduction, split failures, directed DAG conversion, signed tables and private leaves. The [new binary replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_binary_index_replay.py) produced the following counts.

| Cases | Observations |
|---|---|
| All 408 naturally labelled orders through five vertices | 2,379 cardinality classes including 1,152 empty ones. All 2,812 valid indices round-tripped against sorted words from literal extensions using compact and padded answers. Also tested the excluded upper endpoint of each class. |
| Small runs | 13,627 runs and 133,952 prefix calls. There were 42,090 zero answers and 4,396 unranking comparisons exactly on a boundary with a positive count. |
| Chain of 145 vertices, choosing 72 of 144 covers | Binomial prefix counts and six independent ranks by reflecting the positions into colexicographic order. The largest answer used 141 bits. Across 24 runs and 6,960 calls the largest padded endpoint used 435 bits. |

Static TeX checks found balanced braces and environments, 59 resolved references among 40 distinct labels and matching theorem headings for all nine new Lean references. The PDF title page and page count were read from the coordinator's file.

| File | SHA-256 |
|---|---|
| `jump_binary_index_replay.py` | `ada13319a2823f2ab3b2e0296fb293f3620e96b5c9cce18aa05440fcaae4aa46` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 33 | `ac64b059bdf033a542dad9a6d63ed3baeedc76c5de8a78513e2bce9a22502b62` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 32 | `50c467f4038aab8dbb5e51013b124c5a2d2d214a761be9be5e1916a7b72532cd` |

**Coordinator handoff on bakkie.** The latest completed library audit on record remains tranche 21. Rebuild the PR head with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The eight repairs, their dependents and the three new modules need fresh evidence. Include the full `--trust=0 -DwarningAsError=true` build, placeholder scan, complete axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. All work since the last audit remains subject to those checks.

## Tranche 34

**26 December 2026 UTC. PARTIAL and UNVERIFIED.** The clean starting head was `078a81a36c08`. The coordinator's bakkie run of `lake build MathProofs.HasseJump` failed with `build_rc=1`. The log at `~/projects/math/verify-20261226d/196.log` shows 18 source diagnostics in seven targets. It also shows that all eight targets from the earlier failure built, including SlotProduct and CodedPairs. Both files are unchanged in this tranche.

### Proposed repairs for the seven failed targets

The first checkpoint `6b82b41b7` addresses every listed site before adding any modules. Lines refer to the failed head. Inspection used the log and the pinned Lean and Mathlib source declarations. **No repair has a confirmed passing rebuild.** The remaining dependency chain can expose further errors.

| Module | Lines | Diagnostics | Proposed change |
|---|---|---:|---|
| [BinaryIndex](lean/MathProofs/HasseJump/BinaryIndex.lean) | 138, 145 | 2 | Supply `List.length_range` with its implicit length inferred. Apply the same correction in BinaryIndexCost and SlotBinary. Remove an unused simplifier argument at line 120. |
| [SlotCopies](lean/MathProofs/HasseJump/SlotCopies.lean) | 29, 36, 70 | 3 | Import `Mathlib.Data.Fintype.BigOperators` for `Fintype.card_sigma`. Rewrite the false slot bit directly with `decide_eq_false_iff_not`. |
| [RankSlots](lean/MathProofs/HasseJump/RankSlots.lean) | 36, 73, 79, 93 | 4 | Distribute the tie test using `Bool.and_or_distrib_right`. Introduce the joint bit equality before extracting its two witnesses. Split and join `Checks` directly using `unionR_true`. |
| [ModulatorReduction](lean/MathProofs/HasseJump/ModulatorReduction.lean) | 112 | 1 | Transport the numerical time bound along the two query equalities using `congrArg₂`. |
| [SixCycleReduction](lean/MathProofs/HasseJump/SixCycleReduction.lean) | 52 | 1 | Replace the bump objective before changing the size of the dependent vertex type. |
| [GuessCost](lean/MathProofs/HasseJump/GuessCost.lean) | 139 | 1 | Apply the branch function to the reversed `Probe.test_cover` equality. |
| [ThinExpression](lean/MathProofs/HasseJump/ThinExpression.lean) | 16, 29, 30, 34, 47, 48 | 6 | Specialize `Fintype.card_option` to the two banks. Resolve equality on the banks before specializing the names. Supply both presentation proofs directly using `covers_lift`. |

The log still contains module import advisories and a no-op `change` warning at SlotProduct line 115. Those warnings may matter under the strict build.

### Signed count arithmetic and G4

* `768a366e0` adds [CountWord](lean/MathProofs/HasseJump/CountWord.lean). A word represents an integer modulo $2^k$. Truncated addition and multiplication by scanning the multiplier from high to low preserve the residue. An output in $[0,2^k)$ is exact.
* `0df11686c` adds [CountProgram](lean/MathProofs/HasseJump/CountProgram.lean). A line sums products of earlier cells and prepends the result. Each prefix of $s$ lines uses a stored list of code size at most $(s+2)(3k+2)+1$. The draft bounds time polynomially in the supplied width and code, allowing shared intermediate results of arbitrary integer magnitude.
* `a83fb4e31` adds [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean) and factors the family bound out of the slot query proof in [SlotIndex](lean/MathProofs/HasseJump/SlotIndex.lean). Each root row has a supplied address and test flag. The evaluator selects the flagged cells and multiplies by the root sign. The $2n$ slot bits bound the family size by $2^{2n}$, so $2n+1$ bits suffice for maximum-score separator counts under arbitrary decisions and single size bins on nonempty ranked expressions.
* `06f4fc952` adds [CountIndex](lean/MathProofs/HasseJump/CountIndex.lean) and the [finite replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_count_program_replay.py). Under `Supplies`, the two inverse laws index maximum-score required subsets by all $n^2$ ordered pairs. The independent matrix bound justifies resizing replies even at $n=1$. Given polynomial access to the vertex count, mode and argument, a generator with time $T(x)$ and job code size at most $B(x)$ gives a bound $P(|x|)+n^2(T(x)+C(B(x)+1)^e)$ for either direction.
* `d3b5bc135` updates the [paper](preprints/hasse-jump-treewidth/paper.tex), [proof map](lean/docs/hasse-jump.md#tranche-34-drafts) and replay notes. The PDF still needs a coordinator render.
* `0e71468ce` corrects the address of the unit in the queued cancellation example after prepending the negated cell and makes the congruence and reply proofs more explicit.

**Gaps.** No new verified closure. G1 awaits the full solver build and audit. G2 still needs the interval-star source hardness from #194. G3 and G5 retain their prior closed status. G4 remains partial. The new argument charges the arithmetic after the signed table operations are specified. Generating the instructions, addresses and flags with suitable size and time bounds remains open for both recurrences. Scores need exact comparisons. Division in rational interpolation is outside the residue argument. The remaining conversion, orientation, annotation, expression-finding and thin-set query and decoder costs and the ETH source implications also remain open.

### Tranche 34 checks

**No Lean, builds, installs or paper render on xanthe.** Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached **223 project modules** including the umbrella, comprising 171 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. The sources and audit had zero matches for `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The 30 new public theorems have 30 matching `#print axioms` queries. Ten statement checks, two examples and an executable block with nine cases are queued. The Python model agreed with the nine expected values after the address correction. No Lean query or example ran here.

**All 25 Python replays exited zero** with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-34-replay) constructs small signed programs by grouping weak orders. It checks the programs against literal extensions.

| Cases | Observations |
|---|---|
| Word and instruction arithmetic | 8,192 width and operand combinations and 96 seeded programs of 16 lines, including zero width and missing addresses. |
| All 408 naturally labelled orders through five vertices | 36,384 signed terms and 2,379 size bins. Four assignments use unit, zero, negative unit and mixed large signed weights. The 41,968 cover-prefix counts include 28,297 zeroes. All 4,713 winning indices round-tripped using full decision matrices. |
| Repeated squaring and cancellation | Opposite 65,537-bit terms and one evaluated to one at width five. |
| Chain of 145 vertices | 10,585 lines returned the 141-bit central coefficient for choosing 72 of 144 covers. |

Static TeX checks found balanced braces and environments, 68 resolved references among 41 distinct labels and matching theorem headings for the 13 Lean references in the new subsection.

| File | SHA-256 |
|---|---|
| `jump_count_program_replay.py` | `fb441400905c1a469d0f8fb43c235351dfeea1c19670e816fc4d8d35782a0d82` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 34 | `48da3931e3ea98d6102a0a40002f22d2dbbd8633b099be4866a0d7212a705eb2` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 32 | `50c467f4038aab8dbb5e51013b124c5a2d2d214a761be9be5e1916a7b72532cd` |

**Coordinator handoff on bakkie.** The latest completed library audit remains tranche 21. Rebuild the full head with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Record fresh evidence for the seven failed targets, dependents and new modules. Include the full `--trust=0 -DwarningAsError=true` build, placeholder scan, `#print axioms` and `collectAxioms` audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. The tracked 39-page PDF remains the tranche 32 render from `11d878b4bc71`.

## Tranche 35

**26 December 2026 UTC. PARTIAL and UNVERIFIED.** The worktree was clean at `5cd35f9989da`. Fetching the PR branch and fast-forwarding to `00a02b2f0900` brought in the coordinator’s tranche 34 PDF. The bakkie log at `~/projects/math/verify-20261226e/196.log` records `build_rc=1` for `lake build MathProofs.HasseJump` at `5cd35f9989da`. It shows successful builds for six of the seven targets that failed a tranche earlier, namely BinaryIndex, RankSlots, ModulatorReduction, SixCycleReduction, GuessCost and ThinExpression.

### Repairs proposed for the five failed targets

The first checkpoint `6cb36c346` addressed all nine diagnostics before adding any new modules. The line numbers refer to the failed build. Inspection used the log and pinned source declarations. **All five repairs await a fresh build.** The log also contains module import advisories. Further errors or warnings may appear as dependent modules build.

| Target | Lines | Errors | Source change |
|---|---|---:|---|
| [SixCycleCost](lean/MathProofs/HasseJump/SixCycleCost.lean) | 98 | 1 | Expose the natural code size as the jump value plus one before unfolding the objective and applying the vertex bound. |
| [SlotCopies](lean/MathProofs/HasseJump/SlotCopies.lean) | 29 | 1 | After the sigma cardinality identity, apply `Fintype.card_fin` to each fiber with `sum_congr`, then split the two mask sums. |
| [AutomaticCost](lean/MathProofs/HasseJump/AutomaticCost.lean) | 72 | 1 | Reduce the applied sum function to the explicit sum at the input before distributing the product and using `omega`. |
| [RankCache](lean/MathProofs/HasseJump/RankCache.lean) | 30, 38, 57, 67, 68 | 5 | Normalize the composed maps before passing to a finite sum. Give each image map a natural domain and split the score-window witness into its range bound and cast equality. |
| [CountWord](lean/MathProofs/HasseJump/CountWord.lean) | 119 | 1 | The multiplication cost proof timed out at 200,000 heartbeats. Separate the digit step and size bound, specify the fold input types and scope an 800,000 heartbeat allowance to `pts_times`. |

The first checkpoint also aligned the map proofs in RankPeak and ExtremaCache and removed redundant proof steps. Subsequent inspection in `ecde138ac` addressed the two sign factors and singleton row equality in the magnitude arguments and normalized the fork definitions. In `bca042113` the downstream [CountProgram](lean/MathProofs/HasseJump/CountProgram.lean) proof separates the two operand reads and accumulation from the fold, and the job bound supplies the flag predicate explicitly. These follow-ups are precautionary changes.

### Signed separator programs and G4

The new [proof map](lean/docs/hasse-jump.md#tranche-35-drafts) uses the namespace `HasseJump.CountProgram.Builder`.

* `a77afc5ff` adds [CountBatch](lean/MathProofs/HasseJump/CountBatch.lean). After $s$ instructions, creation index $i$ reads address $s+1-i$. Appending a line preserves earlier references. Each key gets a pair of names for a coefficient and its negative, including a zero coefficient.
* `5baf3257e` adds [CountTerms](lean/MathProofs/HasseJump/CountTerms.lean). At a tip, legal weak bag orders contribute signed units. At a fork, each surviving triple of a bag order and two child keys contributes a signed product. The compatibility checks use keys alone.
* `28d3252ca` adds [CountSchedule](lean/MathProofs/HasseJump/CountSchedule.lean). The compiler visits both children before the parent and retains the unconditioned clipped targets. Flags test the original optimum and decisions on noncovers. The draft `job_count` counts maximum-score required subsets satisfying any decision list. The generator meets `Supplies` and gives both binary index laws on all $n^2$ ordered pairs.
* `42219f66e` adds [CountLimits](lean/MathProofs/HasseJump/CountLimits.lean) and the [compiler replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_separator_program_replay.py). With $n$ vertices, Hasse treewidth $w$, $k=5(w+1)+1$ and $A=(k+1)^k4^k$, the plan has at most $S=2(2n+1)A$ instructions. The bound per line is $D=A^3+A+1$ products. There are at most $A$ root flags.
* `28fca0992` adds [CountJobCost](lean/MathProofs/HasseJump/CountJobCost.lean), the umbrella imports and [audit](lean/HasseJumpAudit.lean). For $L(a,b)=ab+a+1$ the job size bound is $B=n+1+L(S,L(D,2S+5))+L(A,S+5)+2$. With polynomial access to the vertex count, mode and argument, and generation time $T(x)$ per prefix, the draft indexing time is $P_0(|x|)+n^2(T(x)+C(B+1)^e)$. The code size premise from tranche 34 is discharged for this generator.
* `b4603df34` updates the [TeX](preprints/hasse-jump-treewidth/paper.tex), paper README, proof map and replay notes. Rendering remains with the coordinator.

**Gaps.** No new verified closure. G1 awaits verification of the automatic solver. G2 needs the counting hardness theorem for the source with supplied star deletion from #194. G3 and G5 retain their prior closed status. G4 remains partial. The finite enumeration and classical tests specify the program. The time to generate it, including target lists, exact score comparisons and instruction emission, remains open. The full score window, extrema program generation, rational interpolation, expression conversion, orientation, annotation and expression finding require separate work. The thin-set machine costs and ETH source implications also remain open.

### Tranche 35 checks

**No Lean, builds, installs or PDF render on xanthe.** The static import traversal from the audit reached **228 project modules** including the umbrella, comprising 176 HasseJump, 43 HasseTreedepth and 9 URMTreewidth. A source scan of these modules and the audit found zero `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. All 38 public theorems in the five new modules have matching `#print axioms` queries. The new audit section also queues 11 statement checks, two examples and one executable block with four cases. Python reproduced the four expected results. All Lean checks remain pending.

**All 26 Python replays exited zero** with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-35-replay) used seed 19635 and four weight assignments on all 408 naturally labelled orders through five vertices. It varies separator schedules independently of the automatic schedule search. It compares the two cells for each row against direct sums over the region, checks fixed-width arithmetic against integers and compares the root result with subsets obtained from literal extensions.

| Cases | Observations |
|---|---|
| 48,440 queries | 41,968 cover prefixes, 1,608 repeated decisions, 1,608 contradictions and 3,256 noncover queries. 32,356 replies were zero. |
| 508,764 forks | 147,236 had edges on both sides. Of 6,766,073 join products, 3,465,229 used the negative copy. |
| 12,875,504 instructions | Two per stored row, including 2,902,408 rows with zero coefficient. |

Static TeX checks found balanced braces and environments, 73 resolved references among 42 distinct labels and matching Lean theorem headings for all 16 references in the new subsection.

| File | SHA-256 |
|---|---|
| `jump_separator_program_replay.py` | `caaec5f287cee7b358f6e66a1ef7f3eef4a297438d194980a890a0cf89082772` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 35 | `7de69fb2ea6f62d0fee40c10e1f96ce3ca3cb91dc7612dacc9554a68fe182ef9` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 34 | `64eeb2b523f76584204b827da7ee1437195df83419e32f6991cd7631aac627e0` |

**Coordinator handoff on bakkie.** The last completed library audit remains tranche 21. Rebuild the full PR head with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Collect fresh logs for all five repaired targets, their dependents, the new modules, umbrella and audit. Include the full `--trust=0 -DwarningAsError=true` build, placeholder scan, `#print axioms` and `collectAxioms` checks allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. Render the tranche 35 TeX and refresh the PDF digest.

## Tranche 36

**26 December 2026 UTC. PARTIAL and UNVERIFIED.** The clean worktree started at `7f050b0912c4`. Fetch and fast-forward pull brought in the coordinator's tranche 35 PDF at `9978c6bbe5ea`. The coordinator reported `build_rc=1` at the former head for `lake build MathProofs.HasseJump` in `~/projects/math/verify-20261226f/196.log` on bakkie. The following list uses the diagnostics supplied in the brief. No fresh Lean result is available for this tranche.

### Five reported sites

The first checkpoint `0cab23252` addressed all five sites by inspection before introducing any new module. The line numbers refer to the failed head. **All five await the coordinator's build.**

| Target and line | Proposed source repair |
|---|---|
| [SixCycleCost](lean/MathProofs/HasseJump/SixCycleCost.lean) 100 | Use two natural subtraction bounds, the vertex bound and $1\le(n+1)^2$. The successor multiplication identity supplies the factor five without nonlinear arithmetic search. |
| [RankPeak](lean/MathProofs/HasseJump/RankPeak.lean) 36 | Simplify both legal cells at once. Apply the matching test equality under multiplication by the common polarity. |
| [JumpResult](lean/MathProofs/HasseJump/JumpResult.lean) 76 | For the 200,000-heartbeat timeout, separate the solver bound from an abstract postprocessing lemma. It charges pairing and the final scan while the witness function is a variable. |
| [JumpResult](lean/MathProofs/HasseJump/JumpResult.lean) 98 | This diagnostic named the missing `jumpResult_time` after its timeout. The replacement proof retains that theorem and the dependent `jumpResult_bound` statement. There is no independent bypass. |
| [CountWord](lean/MathProofs/HasseJump/CountWord.lean) 134 | The earlier 800,000-heartbeat allowance still timed out. Convert a tupled machine step to a curried fold with the operation abstract and state the same fold in the prefix bound. Instantiate with the digit operation afterwards. The local heartbeat override is removed. |

The two new fold lemmas also apply to the line and memory folds in [CountProgram](lean/MathProofs/HasseJump/CountProgram.lean). This is a precaution for the dependent proofs. The audit retains axiom queries for the five sites and adds queries for both fold lemmas.

### Shared prefix programs and G4

* `4a7080771` adds [CountMask](lean/MathProofs/HasseJump/CountMask.lean), [CountGuard](lean/MathProofs/HasseJump/CountGuard.lean) and the [finite replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_prefix_template_replay.py). A local mask permits the tie bit of each routed arc and either bit elsewhere. A root mask rejects true noncovers. Filtering removes products inside instructions and retains every address.
* `b8d6395ba` adds [CountTemplate](lean/MathProofs/HasseJump/CountTemplate.lean). The draft `specialize_prepare` equates the filtered job to fresh compilation for the same prefix. The equality includes product order and flags. `count_eq` counts optimal required subsets and `index_spec` gives both inverse laws on their decision matrices.
* `e1d9f068a` adds [CountTemplateSize](lean/MathProofs/HasseJump/CountTemplateSize.lean) and [CountTemplateCost](lean/MathProofs/HasseJump/CountTemplateCost.lean). With the tranche 35 notation and $G=L(n^2,5)$, the template size bound is $H=n+1+G+L(S,L(D,G+2S+6))+L(A,S+5)+3$. The empty prefix keeps every product, so the earlier instruction and operand bounds apply. The polynomial cost covers the mask scan, arithmetic and entire binary walk.
* `4f9f1866e` adds [CountTemplateWidth](lean/MathProofs/HasseJump/CountTemplateWidth.lean), the umbrella imports and [audit](lean/HasseJumpAudit.lean). For $F=(w+2)^{73(w+1)}$ at Hasse treewidth $w$, `prepared_time` gives $C(F(n+|u|+1))^e$ with the template supplied and argument word $u$. If a machine produces the template in time $\tau(x)$ with polynomial access to the mode and argument, `width_time` gives $\tau(x)+C'(F(n+|x|+1))^{e'}$. Preparation occurs once.
* `021017bfc` makes the mapped length, translation and power bounds explicit after source review. `1e79619c9` updates the [paper](preprints/hasse-jump-treewidth/paper.tex), [paper README](preprints/hasse-jump-treewidth/README.md), [proof map](lean/docs/hasse-jump.md#tranche-36-drafts) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-36-replay).

**Remaining gaps.** No new verified closure. G1 awaits verification of the automatic solver. G2 needs the source hardness theorem for counting extensions with supplied deletion to stars from #194. G3 and G5 retain their prior closed status. G4 remains partial. The prepared indexer needs no prefix generator, but preparing the template still uses finite set enumeration and classical tests. Target enumeration, exact score comparisons, masks and instruction emission need a machine construction and time bound. The full score window, extrema programs, interpolation, orientation, expression conversion and finding, thin-set costs and formal ETH implications remain open.

### Tranche 36 checks

**No Lean, builds, installs or PDF render on xanthe.** A static import traversal from the audit found **234 project modules**, comprising 182 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. The source scan of the modules and audit found zero occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. Each of the 34 public theorems across six new modules has a matching `#print axioms` query. The new audit section also queues 12 statement checks, two examples and an executable block covering empty lines, masks, ranking, recovery and the empty order. Python independently reproduced the expected audit cases. The Lean queries have not run.

**All 27 Python replays exited zero** using `python3 -B` from the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The new replay uses seed 19636 and literal extensions on the 408 naturally labelled orders through five vertices. It tests unit, zero, negative unit and mixed large integer weights. The schedules vary independently of automatic selection. It checks the line, operand and flag counts directly and uses the observed maximum bag length in the size estimates.

| Cases | Observations |
|---|---|
| 1,632 templates | 453,592 lines and 22,312 masked tip products. The largest observed template and specialized job had code sizes 340,376 and 336,210. |
| 165,449 distinct prefixes within cases | 78,504 zero replies. All 8,104 sampled comparisons against fresh compilation agreed on every instruction and flag. |
| 4,713 winning subsets | Ranking and recovery with padded and unpadded words gave 18,852 walks and 455,020 requests including repetitions. |

Static TeX checks found balanced braces and environments, 77 resolved references among 43 distinct labels and matching Lean theorem headings for all 19 references in the new subsection.

| File | SHA-256 |
|---|---|
| `jump_prefix_template_replay.py` | `61b49740eaf5aeba061345c3e3a74266fb5a0b6964a7b9fa52f72caee4de8c45` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 36 | `ca8876605bd4572c2864d0ce0bac48a61bd0e566bd41a2c16b507eeeb2eccec4` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 35 | `945ef70389ba1ffb94c6408ede22c930e86525b373af10dc54286434ac18dc14` |

**Coordinator handoff on bakkie.** The last completed library audit remains tranche 21. Rebuild the full head with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Collect fresh logs for all four repaired targets, their dependents, the six new modules, umbrella and audit. Include the full `--trust=0 -DwarningAsError=true` build, placeholder scan, `#print axioms` and `collectAxioms` checks allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. Render the tranche 36 TeX and refresh the PDF and digest.

## Tranche 37

**26 December 2026 UTC. PARTIAL and UNVERIFIED.** The clean worktree started at `4f65e5199ac2`. Fetch and fast-forward brought in the coordinator's PDF commit `d28ec3db64e0` before source changes. The coordinator reported `build_rc=1` for `lake build MathProofs.HasseJump` at `4f65e5199ac2` in `~/projects/math/verify-20261226i/196.log` on bakkie. The table below uses the four diagnostics supplied in the brief. The earlier failures in `SixCycleCost`, `RankPeak`, `JumpResult` and `CountWord` were reported gone.

### Four reported sites

Checkpoints `c1b57e014` and `b701336c9` address the reported errors before the first new module. **No reported site was left untreated. All four fixes await confirmation on bakkie.** Line numbers are for the failed head.

| Site | Diagnostic and proposed repair |
|---|---|
| [RankPeakJoin](lean/MathProofs/HasseJump/RankPeakJoin.lean) 41:6 | `simp` made no progress. In `transfer_test`, explicitly project the right state under `expand`, rewrite the left level code by relabelling and apply `expand_state`. Use this equality when `pass` unfolds, then reduce the true compatibility guard by its equation. |
| [RankPeakJoin](lean/MathProofs/HasseJump/RankPeakJoin.lean) 44:4 | Unsolved goals in the rejected branch. The same expansion exposes the relabelled compatibility test on both sides. Its failure now reduces both contributions to zero. |
| [SixCycleTime](lean/MathProofs/HasseJump/SixCycleTime.lean) 49:9 | `unfold` resolved `peak` to a local declaration. Qualify the definition as `HasseJump.SixCycle.peak` in `SmallFactor.peak`. |
| [SixCycleTime](lean/MathProofs/HasseJump/SixCycleTime.lean) 85:60 | Arithmetic search failed in the time transfer. Add `output_size` and $1\le(n+1)^2$ directly, then use `Nat.succ_mul` to combine the two terms as $5(n+1)^2$. |

### Numerical preparation and G4

* `25ab0ef84` and `d5fa3b359` introduce [CountTrace](lean/MathProofs/HasseJump/CountTrace.lean) and [CountTraceCost](lean/MathProofs/HasseJump/CountTraceCost.lean). One fold records a completed node whenever the pending stack shrinks. The old job supplies the tag and routed graph. The new result supplies the ordered bag and table. A subtree with $f$ forks gives $2f+1$ records in $3f+1$ active ticks. At tick $i$ the recorder has code size at most $B+1+i(2B+20)+1$ for the prior store bound $B$.
* `67781eb93` fixes the last-occurrence order of targets in [RankPeak](lean/MathProofs/HasseJump/RankPeak.lean) and [CountSchedule](lean/MathProofs/HasseJump/CountSchedule.lean). [CountTargetList](lean/MathProofs/HasseJump/CountTargetList.lean) compares binary scores in both directions, preserving the row order and maximum even with noncanonical padding.
* `d442d0863` adds [CountTargetInput](lean/MathProofs/HasseJump/CountTargetInput.lean) and [CountTargetCost](lean/MathProofs/HasseJump/CountTargetCost.lean). `Targets.generate_time` gives $C((w+2)^{73(w+1)}(n+|W|+1))^e$ in every cost model from a coded order and sign and magnitude matrices $W$. The estimate charges the search, clipping, stack traversal, ordered target lists, routed tip bits and root fields. [AutomaticCost](lean/MathProofs/HasseJump/AutomaticCost.lean) factors out the accepted-input argument while retaining the recovery theorem.
* `220ef82ef` adds [CountTargetSpec](lean/MathProofs/HasseJump/CountTargetSpec.lean) and [CountTargetFlags](lean/MathProofs/HasseJump/CountTargetFlags.lean). `generate_layouts` identifies the decoded result in the compiler's postorder. `generate_root` matches the mask and flags including the relative address $2j+1$ of row $j$, numbered from zero. `complete_eq` uses the actual instruction list as an argument.
* `45231fa02` integrates the first seven modules and strengthens individual proof steps. `517bcbee5` adds [CountTargetOrder](lean/MathProofs/HasseJump/CountTargetOrder.lean) and extends the [audit](lean/HasseJumpAudit.lean) and [replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_target_trace_replay.py). On a bag without repetitions the order obtained by compressing the target code is the only one that can contribute. The result preserves product order and bounds each tip by one product and each fork by the product of the child row counts.
* `420de4ac3` updates the [paper](preprints/hasse-jump-treewidth/paper.tex), [paper README](preprints/hasse-jump-treewidth/README.md), [proof map](lean/docs/hasse-jump.md#tranche-37-drafts) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-37-replay).

**Gap status.** No new verified closure. G1 awaits verification of the automatic solver. G2 still needs the source hardness theorem for counting extensions with a supplied deletion set to stars from #194. G3 and G5 retain their prior closed status. G4 is partial. The cost bound for numerical preparation excludes the signed instructions. The one-order identities use mathematical compression. The remaining steps include computing local legality and masks, testing exact original signed scores, combining child rows and emitting the paired instructions on a coded machine. The full score window, extrema algorithms, interpolation, orientation, expression conversion and finding, thin-set costs and formal ETH implications remain open.

### Tranche 37 checks

**No Lean invocation, build, install or PDF render on xanthe.** Static import traversal from `HasseJumpAudit` found 242 project modules, comprising 190 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. The source scan of all these modules and the audit found zero occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The audit queues 39 axiom queries for all 33 public theorems in eight new modules and six supporting lemmas, plus 18 statement checks, two examples and an executable block for padding, order, addresses, clipping, missing entries, permissions and the empty input. **These Lean checks have not run.**

**All 28 Python replays exited zero** with `python3 -B` from the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The new replay uses integer bag operations and pads the resulting binary scores. It compares the numerical tables with direct weak-order enumeration on each region, using cuts on chains. It checks last-occurrence order separately from the dictionary-based traversal, which does not reproduce Lean's state enumeration order.

| Finite check | Observations |
|---|---|
| 415 orders, four weight patterns | 408 naturally labelled orders through size five, six chains and one complete bipartite example. One order needed a later guess. Weights included $-2^{101}$ and $2^{107}+1$. |
| 1,660 automatic traces | 1,708 tips, 48 expansions, 48 joins with routed arcs on both sides, 16 nested traces, 24,240 idle ticks and 153,420 target rows. |
| Root and padding | 152,076 addresses and flags including 99,108 eligible rows. Of 40,752 prefixes ending in a one, 35,084 selected a noncover. All 9,331 short lists with padded scores matched the last-occurrence rule. |
| Independent schedules with seed 19637 | All 52,610 dense orders through seven positions were recovered from their codes. On 1,632 weighted schedules, the single-order calculation matched the enumerating compiler on all 45,976 tip and 200,032 fork target checks. The 31,216 tip products included 13,404 negative products. The 250,003 fork products included 126,923 negative products. |

Static TeX checks found balanced braces and environments, 80 resolved references among 44 distinct labels and matching Lean theorem headings for all 25 references in the new subsection.

| File | SHA-256 |
|---|---|
| `jump_target_trace_replay.py` | `a2937f5d1c7208b185fe52439bba6ba2639c53647d7bcbb5f0c2382ad158b607` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 37 | `0d2ba303932447c0a6f5f7f0998bfafdf951fcb49aba86d8e0771370e34c9666` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 36 | `2c26dd9514ad01dd5493f34d9664f8fbf14dacc13f15d845164f04ef83084d32` |

**Coordinator handoff on bakkie.** The last completed library audit remains tranche 21. Rebuild the full head with pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, including `MathProofs.HasseJump` and `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Check the four reported sites, all dependencies and eight new modules. Collect fresh build logs, a placeholder scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. Render the new TeX and update the PDF and digest.

## Tranche 38

**26 December 2026 UTC. PARTIAL and UNVERIFIED.** The worktree was clean at `326b3cf1582a`. Fetch and fast-forward brought in the coordinator's PDF commit `102de19b98cc` before source changes. At `326b3cf1582a` the coordinator reported `build_rc=1` for `lake build MathProofs.HasseJump` in `~/projects/math/verify-20261226j/196.log` on bakkie. The two diagnostics below are from the coordinator's brief. The earlier errors in `RankPeakJoin` and `SixCycleTime` were reported gone.

### Two reported sites in RankQueries

[The first checkpoint](lean/MathProofs/HasseJump/RankQueries.lean) `c469011eb` addressed both sites before any new module. **Neither reported site was left untreated. Both repairs still need a fresh build on bakkie.** Line numbers refer to the failed head.

| Site | Diagnostic and proposed repair |
|---|---|
| 49:4, `output_cell` | Unsolved goals. Split on realizability and legality. At the requested score with the outside condition, combine the outside and routed decisions using `split_prefix`. In the other branches derive exclusion explicitly and reduce the appropriate guards. |
| 82:6, `query_eq` | Rewrite pattern missing. Apply the schedule equality pointwise to `atLevel` on the cover relation, transport it through multiplication by the common polarity and finish with `root_count`. This avoids a rewrite under the local cover binding. |

### Signed emission and G4

* `0db295686` extends [RankSchedule](lean/MathProofs/HasseJump/RankSchedule.lean) and adds [CountSeed](lean/MathProofs/HasseJump/CountSeed.lean). `Sheets.Ready` propagates witnesses for the routed children. For each retained row the witness and coverage inequalities meet by `single_eval`. For this witness the clipped and original scores agree precisely when no selected arc is strictly negative.
* `dad3ae342` adds [CountTip](lean/MathProofs/HasseJump/CountTip.lean) and [CountTipCost](lean/MathProofs/HasseJump/CountTipCost.lean). A tip checks routed ties in the numbered bag, emits their decision mask and counts selected arcs and distinct classes for the sign. A negative sign with zero magnitude passes. Rejection gives an empty sum.
* `3677051fa` adds [CountFork](lean/MathProofs/HasseJump/CountFork.lean) and [CountForkCost](lean/MathProofs/HasseJump/CountForkCost.lean). Two ordered scans check projected levels and degrees, combine degree bits and binary scores and compute the product sign. `joinLine_eq` identifies the ordered list with the mathematical compiler.
* `5e258335a` adds [CountWrites](lean/MathProofs/HasseJump/CountWrites.lean) and [CountEmission](lean/MathProofs/HasseJump/CountEmission.lean). A sheet with $m$ preceding instructions gives each row with $j$ later rows the names $(m+2j+2,m+2j+3)$. The journal records both child offsets. `0e8478e09` adds [CountEmissionSpec](lean/MathProofs/HasseJump/CountEmissionSpec.lean). The induction accepts arbitrary earlier stacks and programs. `template_eq` identifies the whole template with `Guarded.prepare`. `count_template` counts winners matching a prefix of at most $n^2$ bits.
* `4e274b0db` adds [CountEmissionCost](lean/MathProofs/HasseJump/CountEmissionCost.lean) and [CountPreparationTime](lean/MathProofs/HasseJump/CountPreparationTime.lean) and integrates all ten modules. The log bound covers malformed lists. The padded numerical traversal bounds the size of the intermediate catalog independently of the time estimate. `template_time`, `prefix_time` and `indexed_time` start at the coded order and sign and magnitude matrices $W$. The latter two bound the time including search and preparation by $C((w+2)^{73(w+1)}(n+|W|+|u|+1))^e$ at Hasse treewidth $w$ with query argument $u$. `indexed_spec` gives both inverse laws for winners and indices below their count. One template serves all prefixes within a single run.
* `b93e27c59` adds the [finite replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_emission_replay.py) and [instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-38-replay). `096beea50` makes child segments, named rows and tip lookups explicit. `53a2a9fa2` updates the [paper](preprints/hasse-jump-treewidth/paper.tex), [README](preprints/hasse-jump-treewidth/README.md#tranche-38-drafts) and [proof map](lean/docs/hasse-jump.md#tranche-38-drafts). `0fe6e5240` removes an unnecessary equality instance from the empty fork calculation and clarifies sign and magnitude defaults.

**Gap status.** No new verified closure. G1 still awaits verification of the automatic solver. Exact width determination and decomposition output remain outside the draft. G2 needs the interval-star source hardness theorem of #194 for counting extensions with a supplied deletion set to stars. G3 and G5 retain their closed status. G4 remains partial. The draft now includes the cost of generating signed instructions for distinct maximum-score feasible required subsets. Counting optimal extensions is a separate problem. Full score-window generation, clique-width extrema program generation and costs, interpolation, orientation, expression conversion and finding, thin-set costs and the formal ETH implications remain open.

### Tranche 38 checks

**No Lean invocation, build, install or PDF render on xanthe.** Static import traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 252 project modules, including 200 HasseJump modules with the umbrella, 43 HasseTreedepth and 9 URMTreewidth. A source scan of those modules and the audit found zero occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The audit queues 13 statement checks and 26 axiom queries covering all 24 public theorems in the ten new files plus `guess_budget` and `input_size`. Two examples and an executable block cover compilation, the empty prefix, negative ties, padded negative zero, identical siblings, binary sums and an empty input. **These Lean checks have not run.**

**All 29 Python replays exited zero** with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The 28 earlier scripts ran as a batch. The new replay ran separately with seed 19638. Its first run exposed a one-unit underestimate in the Python evaluator's job-size check. After correcting that allowance the full replay passed. These finite checks use the same target order for each pair of compilers. They do not establish the enumeration order of the Lean traversal.

| Finite check | Observations |
|---|---|
| 415 orders, four weight patterns | All 408 naturally labelled orders through five vertices, chains both ways on 7, 9 and 11 vertices and $K_{3,4}$. Weights were unit, zero, negative unit and a mix of $-2^{101},0,2^{107}+1$. |
| 1,660 automatic and 1,632 shuffled schedules | 20,544 tips, 17,252 joins, 755,760 instructions. On the shuffled schedules the independent emitter agreed with weak-order enumeration on 448,920 reference lines, including masks and relative operands, and on the root flags. |
| Sign and padding | 27,717 tied negative zeros and 31,261 strictly negative ties. All 27,839 rejected tip rows retained their empty sums and paired writes. Of 256,866 fork products, 132,479 were negative. |
| Counts and indices | 107,228 prefix comparisons against winners computed from extensions, including 10,704 zero replies. The long chains used their unique extension. On shuffled schedules every valid index was tested, with 4,713 valid indices, 18,852 cursor runs and 455,020 cursor queries. |

Static TeX checks found balanced braces and environments, 84 resolved references among 45 distinct labels and matching Lean declaration names for all 22 references in the new subsection.

| File | SHA-256 |
|---|---|
| [New replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_emission_replay.py) | `ec33ff2d3b5e8421720fdb027f53de350b3c0052847308bfc8dd02de3a5bd8c9` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 38 | `6126a2c867a79d924de66e1b2bf126a2c1052295f900384521cb505e1c743f96` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 37 | `359a8b0f0c826835efc6bd9971df8b6310e20ba7680fa6107a193de52f6cb87e` |

**Coordinator handoff on bakkie.** The last completed library audit remains tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh build of the full head including `lake build MathProofs.HasseJump` and `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Check both reported sites, the dependencies and all ten new modules. Collect build logs, the prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. Render the new TeX and refresh the PDF and digest.

## Tranche 39

**27 December 2026 UTC. PARTIAL and UNVERIFIED.** The worktree was clean at `b2e00952bfa3`. Fetch and fast-forward brought in the coordinator's PDF commit `da7306f56860` before edits. The coordinator reports that the `RankQueries` errors cleared. The build of `b2e00952bfa3` on bakkie still failed at `lake build MathProofs.HasseJump` with `build_rc=1`. The brief cites `~/projects/math/verify-20261226l/196.log`, seven error lines and six source locations. The diagnostics here come from the brief.

### Repairs before the new modules

The first checkpoint `514ed3724` addressed all six locations. **No reported site was left untreated. All six still need confirmation on bakkie.** Locations refer to the failed head.

| File | Location | Diagnostic and proposed repair |
|---|---|---|
| [CountTerms](lean/MathProofs/HasseJump/CountTerms.lean) | 52:19 | Invalid simp theorem. Qualify the row reader as `Sheets.read` in `visit_spec` and its simplification. |
| CountTerms | 54:2 | `apply collect` failed to unify. Supply the exact list of rows, line function, integer summand and common factor `d*a`, then reassociate products. |
| [ExtremaTable](lean/MathProofs/HasseJump/ExtremaTable.lean) | 53:44 | Ill-typed rewrite motive in `active_link`. Simplify the comparison and free-slot guards together so the conditional uses the corresponding decision procedure. |
| ExtremaTable | 63:35 and 64:10 | Both comparison rewrites missed. Specialize the connection identity to the count argument `n` so the new conditional is exposed in both branches. |
| ExtremaTable | 92:4 | Simplification made no progress on inactive pins. Show pointwise that the connection leaves the test unchanged, then apply congruence for `total`. |

### Full score histograms and G4

* `de6224597` parameterizes [assembly](lean/MathProofs/HasseJump/CountSchedule.lean), [bounds](lean/MathProofs/HasseJump/CountLimits.lean), [masks](lean/MathProofs/HasseJump/CountTemplate.lean) and [mask sizes](lean/MathProofs/HasseJump/CountTemplateSize.lean) by the ordered keys at each node. The pruned version retains its interfaces. `a455d4907` supplies the layout explicitly to both child blocks in the specialization proof.
* `44a3b1f08` generalizes [the index adapter](lean/MathProofs/HasseJump/CountIndex.lean) to any family of Boolean matrices and adds [CountWindow](lean/MathProofs/HasseJump/CountWindow.lean). With `Sheets.Spans v H`, `exact_bin` counts the feasible required subsets of a given score consistent with a prefix. Zipping with the $n^2$ row-major pairs ignores extra bits. `index_bin` gives both inverse laws on the family at that score and on valid binary indices.
* `28b0ec3a1` adds [CountHistogram](lean/MathProofs/HasseJump/CountHistogram.lean) and [CountHistogramCost](lean/MathProofs/HasseJump/CountHistogramCost.lean). Store the guarded program once. For a given prefix compute the $2n+1$ bit memory before mapping readouts over the requested list. Requests may be empty, repeated, out of order or outside the spanning set. The cursor uses one selected output list, recomputing the memory for each prefix.
* `2eea25b72` adds [CountWindowSize](lean/MathProofs/HasseJump/CountWindowSize.lean) and [CountWindowTime](lean/MathProofs/HasseJump/CountWindowTime.lean). Put $k=5(w+1)+1$ for Hasse treewidth $w$. For $h=|H|$ the program has at most $a=(k+1)^k4^kh$ rows per node, $2(2n+1)a$ lines and $a^3+a+1$ products per line. On a prepared packet with $m$ requests the draft bound is $C((w+2)^{73(w+1)}(n+h+m+|u|+1))^e$. Here $u$ is a prefix or a column number, mode and word. This excludes program generation.
* `19238baca` orders [the keys](lean/MathProofs/HasseJump/RankCache.lean) deterministically and adds [CountWindowSeed](lean/MathProofs/HasseJump/CountWindowSeed.lean). The comparison code supplies labels. Count distinct labels for the sign and check legality, both degree vectors and the exact signed score. `d7794aa6c` adds [CountWindowRun](lean/MathProofs/HasseJump/CountWindowRun.lean). `compile_eq` identifies generation on the automatic schedule with the packet specification. `compiled_counts`, `compiled_index`, `bySize_eq` and `byScore_eq` cover prefix counts, indexing, cardinalities and the full integer interval. That interval can be exponential in the binary input size.
* `d50c746de` integrates the first seven modules, audit and replay. `23db5572a` qualifies the remaining fork reads and makes proof arguments explicit. `5ac3018fe` adds [CountWindowSparse](lean/MathProofs/HasseJump/CountWindowSparse.lean), the eighth module, with its audit and extended replay. `mem_sparse` characterizes the distinct sums formed by choosing at most one entry in each row. `sparse_span` and `sparse_le` give the least set satisfying `Spans`, including scores of relations using noncovers. `bySparse_eq` uses it for arbitrary requests. `dd4749684` makes the row-membership and length proofs explicit.
* `fc78c528f` and `e82e6c6bb` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [README](preprints/hasse-jump-treewidth/README.md#tranche-39-drafts) and [proof map](lean/docs/hasse-jump.md#tranche-39-drafts).

**Gap status.** No new verified closure. G1 awaits verification of the automatic solver. Exact width and explicit decomposition output remain separate. G2 still needs the interval-star source hardness theorem from #194. G3 and G5 remain closed. G4 is partial. The new drafts count distinct feasible required subsets, which can have multiple realizing extensions. Machine costs for generating the full window program from raw input, the remaining clique-width constructions, conversion, interpolation and expression finding, the thin-set costs and formal ETH source implications remain open.

### Tranche 39 checks

**No Lean invocation, build, install or PDF render on xanthe.** Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) found 260 project modules with no import cycles. These comprise 208 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. The source scan of all 260 and the audit found zero occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. `WindowAudit` queues 14 statement checks and 45 axiom queries covering all 34 public theorems in the eight new files and 11 supporting results. Two examples and an executable block cover the empty input, both histograms on a two-chain, a sparse weight of $-2^{101}$, repeated and absent scores, a forbidden noncover and padded indexing. **These Lean checks have not run.**

**All 30 Python replays exited zero.** The 29 earlier scripts ran as a batch with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_window_replay.py) ran separately with seed 19639. The table gives the final run, which uses distinct row sums for large weights. See the [case definitions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-39-replay). These are finite checks of the mathematical construction on supplied small schedules. They do not run the Lean generator or establish machine cost bounds.

| Finite check | Observations |
|---|---|
| Least spanning set | Enumerated 1,260,448 relations of outdegree at most one over 19,768 matrices with entries in $\{-2,0,1\}$ through size three. The set of scores agreed in every case. In 19,764 cases it was strictly smaller than the full absolute-sum interval. Also checked the isolated $-2^{101}$ entry. |
| Program construction | 100 programs over five weight patterns, using all 11 naturally labelled orders through three vertices, second schedules on three vertices and two examples on four vertices. The 50 forks included a nested join and an empty intersection. There were 227,998 lines, 112,820 empty positive rows, 790,093 products before paired negation and 320,940 discarded sums. The largest packet measured 373,505,831 abstract code units. |
| Conditioned histograms | 1,935 memories. Compared 2,472,093 pairs of signed values and their negatives with direct sums over weak orders of each region. All 12,877 readouts agreed with subsets obtained from literal extensions, including 8,159 zeros. |
| Per-score indexing | 245 valid indices including 64 in negative bins. The 980 cursor runs made 9,580 prefix queries, with 440 zero answers and 110 positive ties. |

Static TeX checks found balanced braces and environments, 89 resolved references among 46 distinct labels and matching Lean declaration names for the 24 references in the new subsection. The tracked PDF is unchanged from the coordinator's tranche 38 render.

| File | SHA-256 |
|---|---|
| [New replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_window_replay.py) | `29ef9864855653ebb780d90cf88294a8c64e4df1e006f4e50bc79e9eecde58ac` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 39 | `1c69c464815bd82419eee92e05f66c8ba51413c0c424b5869b069797777926ed` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 38 | `1d36116f02966fa012a8c908a86d99713a1b01e5871b66a7d7def9e3685a905b` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh build of the pushed head including `lake build MathProofs.HasseJump` and `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Check the six sites, the shared dependencies and all eight new modules. Collect the logs, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. Render the current TeX and refresh the PDF and digests.

## Tranche 40

**27 December 2026 UTC. PARTIAL and UNVERIFIED.** The clean xanthe worktree started at `cb70db1ebe96`. Fetch and fast-forward brought in the coordinator's PDF commit `15a1e68fd49b` before edits. The verification brief reports that the `CountTerms` and `ExtremaTable` errors cleared on bakkie. It cites `~/projects/math/verify-20261226m/` and `~/projects/math/verify-20261226n/196.log`. At `cb70db1ebe96`, `lake build MathProofs.HasseJump` still returned `build_rc=1` with one reported error. These diagnostics come from the coordinator's brief.

### First repair

At [RankCache.lean](lean/MathProofs/HasseJump/RankCache.lean) 23:41 the proof of `Sheets.keyList_set` left unsolved goals. **The first commit `bbd7a77eb` changed only this file.** The replacement uses finite set extensionality on a pair, removes the list deduplication, and proves both directions using list and finite set product membership. The score coordinate passes through `Finset.mem_sort`. No reported site remains untreated. The repair still needs confirmation on bakkie.

### Preparing the score window from binary input

* `87ed8b56b` shares [last-occurrence deduplication](lean/MathProofs/HasseJump/CountDistinct.lean) and its cost proof with the numerical target lists. `405cd8231` implements [signed pairs](lean/MathProofs/HasseJump/CountScoreCode.lean) and the [row sum recurrence](lean/MathProofs/HasseJump/CountSparseRun.lean). Two binary words represent their difference. Cross addition handles cancellation and high zero bits. Decoding gives one entry for each distinct sum.
* `12b1d6e5e` bounds the [accumulator and time](lean/MathProofs/HasseJump/CountSparseCost.lean) without a supplied window size. A partial sum survives by choosing zero in every remaining row. Its representative need not survive. Each word has at most $B+2+i$ bits after $i$ rows for a weight encoding of size $B$.
* `e979c3e31` proves the [minimality statement](lean/MathProofs/HasseJump/CountCoverScores.lean) and charges [masking and generation](lean/MathProofs/HasseJump/CountCoverCost.lean). Zeroing weights outside the covers gives exactly the scores of cover subsets of outdegree at most one. Every spanning set for any completion of the cover weights includes those scores. Feasible families, prefix counts and both inverse laws for indexing are unchanged. The resulting size $h$ can still be exponential. `69f06eb74` makes both matrix projections explicit in the lookup proof.
* `1be4ef93a` generalizes stable partition costs in [RealizationCost](lean/MathProofs/HasseJump/RealizationCost.lean). Testing each principal downset puts the [binary scores](lean/MathProofs/HasseJump/CountScoreOrder.lean) in the increasing order used by `Sheets.keyList`.
* `d2ee568b9` constructs the [ordered sheets](lean/MathProofs/HasseJump/CountWindowCatalog.lean). It keeps the permissions, bag order, tip tags and routed bits from the automatic numerical traversal and replaces the maximizing targets by full products of states and scores. `774bcacfc` matches the [root flags](lean/MathProofs/HasseJump/CountWindowFlags.lean) at relative addresses $2j+1$ and bounds [sheet generation](lean/MathProofs/HasseJump/CountCatalogCost.lean) using the existing padding proof. `90a542152` caps the largest bag size used to generate states at $n$. `5dcbb34b2` marks the bound involving treewidth as noncomputable.
* `b165501cc` gives [Catalog.prepare_time](lean/MathProofs/HasseJump/CountCatalogTime.lean). For the order, signed binary weights $W$ and requested score pairs $Z$ it bounds the time for the permissions, all sheets and all output flags by $C((w+2)^{73(w+1)}(n+|W|+h+|Z|+1))^e$. Sizes of $W,Z$ are encoded sizes. Neither $h$ nor the Hasse treewidth $w$ is supplied. `Catalog.complete_eq` identifies the packet given its arithmetic field. `Catalog.query_time` adds the query argument size inside the bound **conditional on** `PTS M emit` and `Catalog.CorrectEmitter emit`. The latter requires exact agreement with the recursive instruction list on generated sheets.
* `52090e652` extends the [audit](lean/HasseJumpAudit.lean). `d8144d0b5` adds both [replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-40-replays). `fcc8d0881` and `c37650c0b` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [README](preprints/hasse-jump-treewidth/README.md#tranche-40-drafts) and [proof map](lean/docs/hasse-jump.md#tranche-40-drafts).

**Gap status.** No new verified closure. G1 awaits verification of the automatic solver. Exact width and explicit decomposition output remain open. G2 requires the interval-star source hardness theorem from PR #194 for extension counting with a supplied deletion set. G3 and G5 remain closed. G4 is partial. The new drafts concern distinct feasible required subsets of covers. Several linear extensions can realize one subset. The full window still needs machine-costed signed tip and fork emission and assembly. Other outstanding work includes the clique-width constructions, conversion, interpolation, expression finding, thin-set costs and formal ETH source implications.

### Tranche 40 checks

**No Lean invocation, build, install or PDF render on xanthe.** Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 271 project modules without cycles. These comprise 219 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. The scan of these sources and the audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The new audit block queues 15 statement checks and 63 axiom queries covering all 60 public theorems in the 11 new modules and three supporting theorems. The existing query for `Sheets.keyList_set` remains. Two examples and one executable block cover the sorted window, the unconditioned counts, empty input, cancellation, noncovers, repeated scores with distinct encodings, missing bins and the two-chain's 96 rows. **None of these Lean checks has run on the new head.**

**All 32 Python replays exited zero.** The batch of 31 used `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth) and included the new sparse replay. The catalog replay ran separately. Both new scripts also passed together. These finite checks use Python implementations. They do not establish the Lean statements or their cost bounds.

| Check | Observations |
|---|---|
| [Binary accumulators](research/reports/2026-11-29-hasse-jump-treewidth/jump_sparse_replay.py) | 19,768 matrices through size three over $\{-1,0,1\}$. Checked 78,982 accumulator prefixes including the empty lists of rows and 1,654,350 relation choices across nonempty prefixes. Of 569,382 candidates, 343,684 were discarded and 85,164 had equal nonzero totals. |
| Masking | 408 naturally labelled orders through five vertices with four patterns each. All 11,248 feasible subset scores agreed before and after masking. Of 1,632 cases, 1,221 had fewer internal scores. There were 801 extra bins in total beyond the feasible scores. Checked 9,516 prefixes and 29,016 cover relation choices, with words up to 115 bits. A ragged input gave five scores. On the eight-vertex antichain the window shrank from 256 scores to one. |
| [Rows and flags](research/reports/2026-11-29-hasse-jump-treewidth/jump_catalog_replay.py) | Seed 19640. Compared 44 automatic single-tip programs and 29 supplied schedules with 30 forks against the earlier recursive compiler. On 133 sheets the full layout had 40,356 rows and the pruned layout 436. All 169,264 flags agreed. Both implementations use the same Python enumeration of states. |
| Signed readouts | Checked 161,424 pairs of signed rows over 292 memories. All 1,300 prefix readouts agreed with direct enumeration of required subsets from linear extensions. |

The static TeX check found balanced braces and environments, 95 resolved references among 47 unique labels and matching declaration names for all 25 Lean references in the new subsection. The tracked PDF is unchanged.

| File | SHA-256 |
|---|---|
| [Sparse replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_sparse_replay.py) | `cc0589ff58623dc1e0f2d473424e5ca52c96fbdc2ec09be20b76fa6846b3eb3b` |
| [Catalog replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_catalog_replay.py) | `cf5fa1b19cde681d8e02cd3c4bdc7bc579898aeb00f21de452f4d01fc43af55b` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 40 | `0b8c48b9362813d1cb4cb4c5e9733804e3540b40c6bdda4e4157145e74369cf9` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 39 | `822a2995cab6867688b59095f686c7e55f08da142d977f67199cb34cfeb59905` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh build of the pushed head including `lake build MathProofs.HasseJump` and `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Check `Sheets.keyList_set`, the shared dependencies and the 11 new modules. Collect build logs, the prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh -v HasseJumpAudit`. Render the current TeX and refresh the PDF and digests.

## Tranche 41

**27 December 2026 · PARTIAL and UNVERIFIED.** The clean worktree on xanthe fast-forwarded from `71154928c38a` to the coordinator's PDF commit `6f36414a4bec` before any source changes. The PR remains a draft on `research/hasse-jump-treewidth`.

### Repairs before the new results

The coordinator reported `build_rc=1` for `lake build MathProofs.HasseJump` on bakkie. The Lean source was identical at the two heads above. The log reference is `~/projects/math/verify-20261226p/196.log`, with related runs in `verify-20261226o/` and `verify-20261226q/`. The earlier failure in `RankCache` had cleared. Commit `c9a544776` addresses both new diagnostics before adding any modules.

| Reported site | Source repair, awaiting bakkie |
|---|---|
| [CountDistinct](lean/MathProofs/HasseJump/CountDistinct.lean), line 80, `omega could not prove goal` | In `Distinct.pts_keep`, add the prefix size to the lower bound of one on the suffix size. Rewrite the sum by the append identity, cancel the successor and compose with the fold bound. |
| [ExtremaSides](lean/MathProofs/HasseJump/ExtremaSides.lean), line 26, `simp made no progress` | In `Extrema.total_eq`, fix the test and the labeling. The same colour groups give the same witnesses and unused slots. Equality of the two views then identifies the entries pointwise. |

Both sites have proposed fixes. There is no build of the new source in this handoff.

### Signed emission and queries

* `d7f47ef79` and `1f9c61e3f` share the [paired writes](lean/MathProofs/HasseJump/CountWrites.lean) and [postorder stack](lean/MathProofs/HasseJump/CountEmission.lean) across score formats. [Postorder.emitAll_eq](lean/MathProofs/HasseJump/CountEmissionSpec.lean) gives equality with the recursive instruction list under uniqueness and local line identities. [Postorder.pts_emitAll](lean/MathProofs/HasseJump/CountEmissionCost.lean) bounds the implementation on arbitrary coded sheets.
* `ab9a1228e` checks [routed arcs at tips](lean/MathProofs/HasseJump/CountWindowTip.lean), both degree constraints, the state, the sign and the two binary totals. `147a8b0f6` checks [child scores at forks](lean/MathProofs/HasseJump/CountWindowJoin.lean) and reuses the numerical transfer on a single pair at score zero. `0be7497e9` makes the two fork cases explicit and renames the prefix helper in the first repair.
* `0d3b839bc` supplies both hypotheses of the tranche 40 bound in the [emitter draft](lean/MathProofs/HasseJump/CountWindowEmission.lean). The [query draft](lean/MathProofs/HasseJump/CountWindowQuery.lean) starts with the coded order, signed binary weights $W$ and requests $Z$. It gives the packet, prefix counts in request order and both directions of indexing a valid column. The proposed bound is $C((w+2)^{73(w+1)}(n+|W|+h+|Z|+|u|+1))^e$ at Hasse treewidth $w$. Here $u$ is the prefix or indexing argument and $h$ counts distinct scores on cover subsets with outdegree at most one. It can include infeasible scores and be exponential. Sizes of $W,Z,u$ are encoded sizes.
* `8620069ff` retains the generated score words and returns the [whole spectrum](lean/MathProofs/HasseJump/CountWindowSpectrum.lean) with counts in increasing score order, dropping the $|Z|$ term. `aef8dde77` shares the sum and distinct-class scans, names `Sheets.Arcs` in the imports and generalizes the [composition bound](lean/MathProofs/HasseJump/CountCatalogTime.lean) to polynomial source preparation.
* `21dd5ce33` supplies [cardinality queries](lean/MathProofs/HasseJump/CountWindowSizes.lean) from just the order and the argument. Unit weights give $h\le n+1$. Requesting all sizes makes column $j$ correspond to size $j$ even if that size is absent from the window. The proposed time bound for counts and both indexing directions is $C((w+2)^{73(w+1)}(n+|u|+1))^e$.
* `f851b090a` and `21dd5ce33` extend the [audit](lean/HasseJumpAudit.lean) and the [replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-41-replay). `1f7d96e80` and `bfd04c2b3` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [README](preprints/hasse-jump-treewidth/README.md#tranche-41-drafts) and [proof map](lean/docs/hasse-jump.md#tranche-41-drafts).

**Gap status.** No new verified closure. G1 remains open pending verification of the automatic solver. Exact width and explicit decomposition output are separate open problems. G2 still needs the interval-star source hardness theorem from PR #194. G3 and G5 remain closed. G4 is partial. This draft supplies the missing full-window emission and assembly costs for distinct feasible required subsets. Several extensions can realize a single subset. Outstanding work includes verification, the clique-width extrema, orientation, conversion and interpolation costs, expression finding, thin-set costs and the formal source implications from ETH.

### Tranche 41 checks

**No Lean invocation, build, installation or PDF render on xanthe.** Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 279 project modules without cycles, comprising 227 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. The source scan of these modules and the audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The new block queues 23 statement checks and 44 axiom queries including all 29 public theorems in the eight new modules. Earlier axiom queries cover both repaired declarations, `Sheets.keyList_set` and `Targets.pts_classCount`. Two examples and two executable blocks include empty input, equality with the recursive packet, padded duplicate requests, forbidden bits, negative columns, the generated spectrum, size queries, identical child tables and cancellation at magnitude $2^{101}$. **These Lean checks have not run on this head.**

**All 33 Python replays exited zero.** The 32 earlier scripts ran in a batch with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_window_emission_replay.py) ran separately with seed 19641. The figures below include the final unit-weight cases. These are finite checks on small supplied schedules. Both Python compilers share the state enumeration. The checks do not establish the Lean proofs or machine costs.

| Check | Observations |
|---|---|
| Instruction lists | 88 programs, 136 tips, 48 forks, 110,060 lines and 53,908 empty sums. Checked masks, flags, relative addresses and the reversal of the within-sum product order caused by scanning the reference dictionaries in write order. Of 227,430 fork products, 177,426 had negative sign and 30,384 combined nonzero opposite scores. |
| Scores | 23,472 failed order tests, 1,216 degree conflicts, 28,851 slot mismatches and 369 score mismatches. There were 428 accepted comparisons of equal scores with different encodings. |
| Counts | Across 1,696 memories, compared 1,271,958 pairs of signed rows with direct weak-order sums. All 9,336 readouts agreed with direct enumeration of required subsets from literal extensions. Of these, 3,774 were generated spectrum columns and 1,746 were explicit size columns on the 22 unit-weight programs. |
| Indices | 466 valid indices, including 26 in negative columns and 52 in size columns. The 1,864 runs used 17,088 prefix queries with 492 zero answers and 266 positive ties. |

The static TeX check found balanced braces and environments, 100 resolved references among 48 distinct labels and matching axiom queries for all 32 Lean references in the new subsection. The tracked 52-page PDF is unchanged from the coordinator's tranche 40 render at `6f36414a4bec`.

| File | SHA-256 |
|---|---|
| [New replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_window_emission_replay.py) | `1ca72b89ed89f8d943d42ebe47f1e7de72f74efa9eaf9f8851f2d080f8787e73` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 41 | `6188023a7c4c0011e48011cb81b2ed81a73a7396e9871acd0082fa1ff4a35a83` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 40 | `f0a5b0b61590965e66424a5db787a9fd31b5b9556a6400c6b8e2345898eb638f` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh build of the pushed head, including `lake build MathProofs.HasseJump` and `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Check both repairs, the shared code and earlier dependencies, the numerical specialization and all eight new modules. Collect the build logs, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and the log of `leanchecker --fresh -v HasseJumpAudit`. Render the current TeX and refresh the PDF and digests.

## Tranche 42

**27 December 2026 · PARTIAL and UNVERIFIED.** The clean xanthe worktree fast-forwarded from `fccd2ebc1b82` to the coordinator's PDF commit `d8575eb3914c` before any edits. PR #196 remains a draft on `research/hasse-jump-treewidth`.

### Repair before the new results

The coordinator reported that `lake build MathProofs.HasseJump` on `fccd2ebc1b82` returned 1 on bakkie. The 26 December log at `~/projects/math/verify-20261226r/196.log` had one diagnostic, an application type mismatch at `ExtremaShadow.lean:110:48`. The errors at `CountDistinct:80` and `ExtremaSides:26` were gone. This account comes from the coordinator's brief.

The first push, `cec911f5b`, changed [`Extrema.banks_sep`](lean/MathProofs/HasseJump/ExtremaShadow.lean#L109-L110). The function passed to `disjoint_left.mpr` now binds the common vertex and both membership hypotheses before applying the disjointness clause of `Term.Valid` to those three arguments. This addresses the only reported site by inspection. **Whether the build now clears it remains unverified.**

### G4 · Compiling the signed extrema recurrence

* `a5cd19407` and `7aaa6a915` draft [signed products](lean/MathProofs/HasseJump/ExtremaLines.lean), [postorder assembly](lean/MathProofs/HasseJump/ExtremaAssembly.lean) and [correctness of the two names per key](lean/MathProofs/HasseJump/ExtremaAssemblySpec.lean). Future link rectangles pass down through recolourings. A shadowed link copies its child's entries. At unions, each compatible joint weak order contributes separately, including repeated uses of the same addresses. Zero rows keep their two names.
* `8ecd30874` drafts the [structural bounds](lean/MathProofs/HasseJump/ExtremaProgramBounds.lean) and [tagged root reads](lean/MathProofs/HasseJump/ExtremaPacket.lean). For $n$ vertices, $k$ colours and $L$ expression nodes, let $R=(2k+1)^{2k}2^{2k}$, $A=R(n+1)$ and $J=(4k+1)^{4k}$. The plan adds at most $2LA$ lines, each with at most $A^2J+A+2$ products. All $n+1$ bins use the same memory modulo $2^{2n+1}$. On the empty carrier the sole bin reads the initial unit.
* `1daf47c44` drafts [recovery of the jump number](lean/MathProofs/HasseJump/ExtremaOptimum.lean) from the highest positive bin for a presentation of the covers. The [encoded size and evaluation time](lean/MathProofs/HasseJump/ExtremaPacketCost.lean) of the prepared packet are polynomial in $S(n,k,L)=n+L+R+J$ in each cost model. Counts are of distinct feasible required subsets. Several linear extensions can realize one subset.
* `50788eb52` extracts [the ranked presentation for a private-leaf probe](lean/MathProofs/HasseJump/SlotTables.lean). [`queryGrid_eq`](lean/MathProofs/HasseJump/SlotPackets.lean) identifies the result of rational extraction with the conditioned count. Each pair of leaf multiplicities uses one histogram at all evaluation points. Conflicting requests return zero. `856e27bd7` bounds the [size and evaluation time of the prepared rectangle](lean/MathProofs/HasseJump/SlotPacketCost.lean) for disjoint marks by a polynomial in $2n+1+S(n+w,k+2,L(1+4w))$, where $w=(2n)^2$.
* `7de7f2f97` and `099c297cb` refine the proof arguments, including the pointwise equality of the shared and individual reads. `20036793b` updates the [paper](preprints/hasse-jump-treewidth/paper.tex), [README](preprints/hasse-jump-treewidth/README.md#tranche-42-drafts) and [proof map](lean/docs/hasse-jump.md#tranche-42-drafts). `7aaa6a915`, `856e27bd7` and `e6ca922bb` add the [replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-42-replay) and extend the [audit](lean/HasseJumpAudit.lean).

**Gap status.** No new verified closure. G1 remains open pending verification of the automatic solver. Exact width computation and explicit decomposition output remain separate open problems. G2 still needs the interval-star source hardness theorem from PR #194. G3 and G5 remain closed. G4 is partial. The compiler uses classical finite enumeration. The machine bounds start with numeric packets. Generating them from coded expressions, finding expressions, orienting and converting the input, rational evaluation and interpolation, and end-to-end slot indexing still need cost bounds. Verification, the thin-set machine costs and formal source implications from ETH also remain open.

### Tranche 42 checks

**No Lean invocation, build, installation or PDF render on xanthe.** Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 288 project modules without cycles, comprising 236 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. The source scan of these modules and the audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The new audit section queues 20 statement checks and 40 axiom queries, covering all 39 public theorems of the nine new modules and `Slots.probe_ranked`. Existing axiom queries include `Extrema.banks_sep` and `Slots.probe_value`. Two examples cover orientation of an undirected presentation and the two numerical evaluators. Two executable blocks test the empty carrier, a signed unit pair, repeated tags, a chain, an antichain, cancellation, padded zero and two private-leaf grids. **These Lean checks have not run on this head.**

**All 34 Python replays exited zero.** The 33 earlier scripts ran with default arguments using `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_extrema_program_replay.py) ran separately. It shares the weak-order enumerator, coalescing helper and expression semantics with earlier scripts. It compares by key, independently of the order of Lean's finite enumeration. These are finite checks and give no evidence of Lean elaboration or asymptotic cost.

| Check | Observations |
|---|---|
| Plans | 8 programs, including the empty carrier. The other programs emitted 55 tables across 1 empty child, 20 leaves, 14 forks, 7 recolourings and 13 links. Five links were shadowed. |
| Products | 3,172,356 fork products, including 1,503,648 with negative sign. Each fork met the exact multiplicity total from the joint orders, flag assignments and degree pairs. There were 1,196 tie products, 20,913 empty sums and two cancellations with nonzero terms. |
| Memory | Compared 107,246 signed pairs on 214,492 lines against direct weak-order sums over the actual vertices, both as integers and modulo the word modulus. A digit-by-digit evaluator also checked 21,964 lines and six bins on inputs with at most two vertices. |
| Outputs | All 28 bins agreed with deduplicated subsets of bumps from literal linear extensions. Four conditioned histograms used the single edge and private-source and private-sink stars to test both choices at the tail and head. |

Static TeX checks found balanced braces and environments, 106 resolved references among 49 distinct labels and matching axiom queries for all 28 theorem references in the new subsection. The tracked 54-page PDF is unchanged from the coordinator's tranche 41 render at `d8575eb3914c`.

| File | SHA-256 |
|---|---|
| [New replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_extrema_program_replay.py) | `a4464a253ae0a3a67db43674c3dc1bc98d367f57a38ac615c2079fb72ad59336` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 42 | `2f7152eec464d39a1f3ab68b6b76c684e38c4c7a279e358ddd8fba609ef3686c` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 41 | `b6edc0a02ba8ecd19b59854805f8ad9a4db0baebe0ad1af2e8f767077be88bd5` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use the pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh build of the pushed head, including `lake build MathProofs.HasseJump` and `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Recheck `Extrema.banks_sep`, shared dependencies, `Slots.probe_ranked` and the nine new modules. Collect the build logs, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and the log of `leanchecker --fresh -v HasseJumpAudit`. Render the current TeX and refresh the PDF and digests.

## Tranche 43

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The clean worktree on xanthe fast-forwarded from `63176ae748af` to the coordinator's tranche 42 PDF commit `498db6e48144` before any edits. PR #196 remains a draft on `research/hasse-jump-treewidth`.

### Repairs before the new results

The coordinator's brief reports that `lake build MathProofs.HasseJump` returned 1 on bakkie at `63176ae748af`. The 26 December log at `~/projects/math/verify-20261226s/196.log` no longer reported `ExtremaShadow.lean:110`. It reported the following four errors. The first push, `b850087b1`, addressed all four before adding any modules. Follow-ups `ad00b4a46` and `e2355689e` made the equality instances and bit offsets explicit. **All four sites await a fresh build.**

| Site in the failed build | Diagnostic | Source repair |
|---|---|---|
| [CountOutput.lean](lean/MathProofs/HasseJump/CountOutput.lean) `82:19` | Unsolved goals | In `output_eq`, use the induction hypothesis for the tail, then evaluate the empty or singleton head. The selected row uses the sign address and the row's address equality. |
| [SlotCorrect.lean](lean/MathProofs/HasseJump/SlotCorrect.lean) `16:2` | Type mismatch after simplification | In `relation_square`, rewrite both range entries in `Binary.product_cell` before rewriting the row length. |
| SlotCorrect `31:62` | Unsolved goals | Prove `forced_true` in both directions and use it in `relation_advance`. Convert uniqueness between finite indices and their natural values with `Fin.ext` and `congrArg Fin.val`. |
| SlotCorrect `64:45` | Unsolved goals | In `run_eq`, use the equality instances of `recover` for both lookups. Evaluate the initial square using the cover bit and the outgoing and incoming offsets $2x+1$ and $2y$. |

### G4 · Binary extraction of the conditioned histogram

* `6939b8979` drafts the [endpoint identity](lean/MathProofs/HasseJump/SlotEndpoints.lean), [fixed-width fields](lean/MathProofs/HasseJump/CountPacking.lean) and [binary quotient](lean/MathProofs/HasseJump/CountQuotient.lean). The quotient tests bits from high to low using products at the sum of the operand lengths. The running time is polynomial on arbitrary words.
* `61014a204` introduces [signed congruences for range folds](lean/MathProofs/HasseJump/CountFolds.lean), a [positive denominator](lean/MathProofs/HasseJump/SlotDenominator.lean) and the [single evaluation point](lean/MathProofs/HasseJump/SlotPackedValue.lean). For $m=2n+1$ and $B=2^m$, evaluate each augmented histogram at $B$. Taking the leading coefficient for the $u$ empty marks and the constant term for the $v$ occupied marks leaves $Q=\sum_{j=0}^n c_j B^j$. Only the resulting counts need to satisfy $c_j\le 2^{2n}$. An augmented coefficient can exceed a field.
* `5b2c9f45c` drafts [the integer weights](lean/MathProofs/HasseJump/SlotWeights.lean) and [their costs](lean/MathProofs/HasseJump/SlotWeightsCost.lean). For each axis of degree $d$, put $X_i=1+iB$, $F_i=\prod_{j\ne i}(X_i-X_j)$ and $D_d=\prod_i F_i^2$. The scaled leading weight is $F_i\prod_{r\ne i} F_r^2$. The constant weight also includes $\prod_{j\ne i}(-X_j)$.
* `3cee8cac1` drafts [exact extraction](lean/MathProofs/HasseJump/SlotPackedArithmetic.lean), [correctness](lean/MathProofs/HasseJump/SlotPackedQuery.lean) and [cost](lean/MathProofs/HasseJump/SlotPackedCost.lean). Use width $K=(n+1)m+2((u+1)^2+(v+1)^2)(m+u+v+1)+1$. The signed arithmetic runs modulo $2^K$. Both $D_uD_vQ$ and $D_uD_v$ fit exactly, so one division yields all $n+1$ fields. A conflict uses an empty grid and gives zero in every field. The prepared job's size and evaluation cost are polynomial in $E=2n+1+S(n+w,k+2,L(1+4w))$ for $w=(2n)^2$, using the [tranche 42](#tranche-42) scale.
* `9a2610bf4` identifies the [padded field](lean/MathProofs/HasseJump/SlotPackedIndex.lean) for $j\le n$ with the [binary reply](lean/MathProofs/HasseJump/SlotBinary.lean). The [walk bounds](lean/MathProofs/HasseJump/SlotPackedWalk.lean) assume polynomial access to the order and arguments and time $T(x)$ to generate a grid with the requested size for each prefix. Ranking, recovery and optimal vertex output then take $P(|x|)+2n(T(x)+C(E+1)^e)$. Vertex output requires the generator to supply the optimal size.
* `e404fbaf3` extends the [audit](lean/HasseJumpAudit.lean) and [replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_packed_replay.py). `3b35acd85` and `9ebf76c39` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-43-drafts), [proof map](lean/docs/hasse-jump.md#tranche-43-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-43-replay).

**Gap status.** No new verified closure. G1 awaits verification of the automatic solver. Exact width computation and explicit decomposition output remain separate open problems. G2 still needs the interval-star hardness theorem of PR #194. G3 and G5 remain closed. G4 is partial. The new draft counts distinct feasible required subsets, each of which can have several realizing extensions. Machine bounds for generation from coded expressions, finding expressions, orientation and conversion remain open. The thin-set machine costs, formal source implications from ETH and verification of earlier drafts also remain open.

### Tranche 43 checks

**No Lean invocation, build, installation or PDF render on xanthe.** Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 301 project modules without cycles, comprising 249 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. Scanning these sources and the audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The new audit section queues 21 statement checks and 55 axiom queries covering all 54 public theorems in the 13 new modules and `Slots.Machine.reply_value`. Existing axiom queries cover the four repaired declarations and `Machine.question_index`. Two examples and two executable blocks exercise division with padding, short fields, empty and conflicting requests, and both endpoint functionals. **The Lean audit has not run on this head.**

**All 35 Python replays exited zero.** The 34 earlier scripts ran with their default arguments under `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_packed_replay.py) ran separately with `python3 -B jump_slot_packed_replay.py`, including the empty-grid checks added in `6af6a1c23`. It shares helpers with earlier scripts. The following finite checks do not establish the asymptotic bounds or Lean elaboration.

| Check | Observations |
|---|---|
| Requests | All 959 chronological prefixes of all 11 naturally labelled orders through three vertices, then 220 consistent requests on 20 chains, antichains and random orders on four to seven vertices with seed 19643. These included 20 requests with repeated marks. A further 20 contradictory requests gave zero in all 130 fields using the missing grid. |
| Histogram inputs | The per-order caches used 409 histograms from literal extensions on at most six vertices, including 383 with private leaves. All agreed with the free-slot expansion. The other 5,537 histograms used that expansion. |
| Consistent requests | The 1,179 grids contained 14,032 cells. In 5,614 cells at least one coefficient reached or exceeded $B$. All 5,187 output counts agreed with direct filtering and the earlier rational three-grid calculation. Of the 1,179 numerators, 980 vanished by cancellation of nonzero terms. |
| Binary arithmetic | 43,575 quotient bits. The largest working width was 13,681 bits, the largest denominator used 7,162 bits and the largest quotient used 91 bits. For 22 grids with at most two vertices and at most two marks, little-endian digit operations repeated the range folds and compared full trial products. |
| Walks | All 22 valid indices through three vertices ran in both directions with and without padding. The 88 walks made 464 prefix queries, including 84 zero answers and six positive ties. |

Static TeX checks found balanced braces and environments, 110 resolved references among 50 distinct labels and matching axiom queries for all 32 theorem references in the new subsection. The tracked 56-page PDF is unchanged from the coordinator's tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [New replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_packed_replay.py) | `4e3824ddbce3bf8ee25026ba91292c8c69251a22f58c2f662dc164f77975bc9e` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 43 | `165af403ab9a3447bc680c5d95391c19b7e56fdfbb5db61b04d41cde57eb2cf3` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh build of the pushed head. Run `lake build MathProofs.HasseJump` and check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Recheck the four reported sites, the common dependencies, `Slots.Machine.reply_value` and the 13 new modules. Collect the build logs, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and the log of `leanchecker --fresh -v HasseJumpAudit`. Render the updated TeX and refresh the PDF and digests.

## Tranche 44

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The clean worktree on xanthe was already at `b23db409b227` after fetching and applying the fast-forward check. Checkpoints went to `research/hasse-jump-treewidth` on draft PR #196. The coordinator reported the predecessor's bakkie verification queued behind #179. No successful build of the predecessor or this tranche is assumed here.

### Inspection before the new results

The coordinates are from the coordinator's report of `~/projects/math/verify-20261226s/196.log` at `63176ae748af`. Before the new increment, the inspection compared that revision with `b23db409b227` and followed each proof into the definitions it rewrites. **All four repairs are present and look sound by inspection. No outstanding source defect was identified at these sites.** Neither file needed a further edit. All four still require bakkie verification.

| Failed site | Inspection of the predecessor |
|---|---|
| [CountOutput.lean](lean/MathProofs/HasseJump/CountOutput.lean) `82:19` | `output_eq` applies the induction hypothesis to the tail separately. The two head cases evaluate the empty list or the singleton with the selected sign and row address. |
| [SlotCorrect.lean](lean/MathProofs/HasseJump/SlotCorrect.lean) `16:2` | `relation_square` reads both dependent range entries of `Binary.product_cell` before changing the stride to the numerical row length. |
| SlotCorrect `31:62` | `forced_true` gives the unique candidate equivalence needed in both directions of `relation_advance`. `Fin.ext` lifts equality of values and `congrArg Fin.val` projects equality of indices. |
| SlotCorrect `64:45` | `run_eq` uses `question_at` with the same equality instances as `recover`, then reads the cover entry and the outgoing and incoming bits at $2x+1$ and $2y$. |

### G4 · Generating and simplifying the expression grid

* `20b9722e5` and `2d3a757b4` group private leaves by direction and generate [postorder instructions](lean/MathProofs/HasseJump/SlotSyntax.lean) from the [prefix masks](lean/MathProofs/HasseJump/SlotPrefixMask.lean). Let $u,v$ count zeroes and ones among the first $2n$ positions present. The [grid](lean/MathProofs/HasseJump/SlotSyntaxGrid.lean) contains $(u+1)(v+1)$ anonymous expressions with palette bound $k+2$. Cell $(a,b)$ has $n+au+bv$ vertices and exactly $L+4(au+bv)$ nodes before deletions. [Generation](lean/MathProofs/HasseJump/SlotSyntaxCost.lean) takes polynomial time and output size in the coded input.
* `66edbb66f` and `10110bb31` use [unconditioned histograms](lean/MathProofs/HasseJump/SlotSyntaxEvaluation.lean) for all cells. The zero-copy corner supplies the original optimum even if the prefix admits no optimal subset. The [walk](lean/MathProofs/HasseJump/SlotSyntaxWalk.lean) can therefore choose the same column across all prefixes. The [cost argument](lean/MathProofs/HasseJump/SlotSyntaxIndexCost.lean) includes both nested maps, binary extraction, ranking, recovery and optimal vertex output.
* `00460a6af` and `b1aec0611` remove [shadowed links](lean/MathProofs/HasseJump/SlotPrune.lean) in a [reverse scan](lean/MathProofs/HasseJump/SlotShadowSpec.lean). A link is dropped exactly when the mask before the update already contains its ordered colour pair. Repainting pulls both mask coordinates back. Forks duplicate the mask. The root preserves every arc, and no retained link encounters a duplicate arc. After $m$ instructions even a malformed tape has at most $2m+1$ masks of at most $r^2$ bits apiece. The [fold](lean/MathProofs/HasseJump/SlotShadowCost.lean) has a polynomial bound. `c7ad31fce` makes the scan invariant, stack bound and histogram lookup types explicit.
* The [remaining interface](lean/MathProofs/HasseJump/SlotSyntaxCompiler.lean) asks for a numerical packet on a single anonymous irredundant expression admitting a strict ranking. Its internal layout is free. Correct vertex count and numerical bins determine all padded words. Given such an emitter with time and output size polynomial in $s+g(r)$ for input size $s$ and palette bound $r$, `index_bounds` gives polynomial bounds in $|x|+g(k+2)$ for counts, indexing and optimal vertex output. The implementation and bound for that emitter are still missing. `61b3de0e0` qualifies `Binary.Word` in the final indexing bound.
* `eb462b9b3` extends the [umbrella](lean/MathProofs/HasseJump.lean) and [audit](lean/HasseJumpAudit.lean). `6c2dce1bc` updates the [paper](preprints/hasse-jump-treewidth/paper.tex). `ec33f22dc` records the [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-44-drafts), [proof map](lean/docs/hasse-jump.md#tranche-44-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-44-replay).

**Gap status.** No new verified closure. G1 awaits verification of the automatic solver. Exact width and explicit decomposition output remain separate open problems. G2 still needs the interval-star source hardness result from #194. G3 and G5 remain closed. G4 is partial. The conditional result concerns distinct feasible required subsets. Several extensions may realize a given subset. In addition to numerical emission, expression finding, orientation, DAG conversion costs, verification of the earlier signed algorithms, machine costs on the thin-set route and the formal ETH source implications remain open.

### Tranche 44 checks

**No Lean invocation, build, installation or PDF render on xanthe.** A static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 317 project modules without cycles, comprising 265 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. Scanning these files and the audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The new audit section queues 24 statement checks and 71 axiom queries covering all 67 public theorems of the 16 new modules and `Slots.probeLeaves_perm`, `Slots.Machine.pts_square`, `Slots.Machine.pts_cell` and `Slots.Packed.same_word`. The four inspected declarations retain their axiom queries. Two examples and two executable blocks cover generation and normalization, optimal column selection, short and excess words, both directions of private leaves, the empty carrier and separation of sibling masks. **These Lean checks have not run on this head.**

**All 36 Python replays exited zero.** The earlier 35 scripts ran with their default arguments under `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new script](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_syntax_replay.py) ran separately with `python3 -B jump_slot_syntax_replay.py`. It shares helpers with earlier scripts. These finite tests do not establish Lean elaboration or asymptotic costs.

| Check | Observations |
|---|---|
| Inputs | Ten supplied expressions, two with permuted names. All 1,600 chronological prefixes and 27 words with extra bits yielded 1,627 grids. |
| Tapes | All 26,095 cells matched the exact code length, decoded colours and expected arcs. Before deletion there were 1,688,699 nodes in total, at most 267 nodes and 68 vertices per cell. |
| Reverse scan | Of 409,106 links the scan suppressed 14,549 and retained 394,557. The original tapes contained 1,508 partial overlaps. All retained rectangles were disjoint from prior arcs, including 22 empty rectangles. The second pass never changed a tape. Two standalone checks covered renaming both endpoints and repeated links on an absent colour. |
| Histograms | 14,078 graph evaluations after caching. Literal counts agreed in 443 evaluations through six vertices. The signed tables agreed before and after deletion in 1,892 cells through four vertices. |
| Extraction | All 7,452 conditioned bins agreed with direct filtering. In 13,031 cells a coefficient reached or exceeded the base. Cancellation produced 1,462 zero numerators. All 1,627 corners supplied the original histogram, including 1,522 prefixes or excess words excluding every optimum. |
| Walks | 27 valid indices, 108 walks with and without padding, 656 prefix queries, 116 zero answers and 16 positive ties. All 16 optimal lists respected the order and had exactly the selected bumps. |

Static TeX checks found balanced braces and environments, 116 resolved references among 51 distinct labels and axiom queries for all 30 theorem citations in the new subsection. The tracked 56-page PDF remains the coordinator's tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_syntax_replay.py) | `8c4008faf684e2b84b3b8ec6391478c4f01a18538e432fca8074903c96ab0c9c` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 44 | `e7911fabdb7af3f3f15500319069a8270ff46a2a5dbbe6645a18c6273ed138c2` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh `lake build MathProofs.HasseJump` on the pushed head. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Recheck the four earlier diagnostics, shared dependencies and all 16 new modules. Collect the build logs, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and a fresh kernel replay log from `leanchecker --fresh -v HasseJumpAudit`. Render the updated TeX and refresh the PDF and digests.

## Tranche 45

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The worktree on xanthe was clean at `f41997ead3db`. Fetching and pulling with `--ff-only` from `research/hasse-jump-treewidth` left that head unchanged. The checkpoints went to the same draft PR #196.

### Inspection before the new increment

Compared the reported failure revision `63176ae748af` with `f41997ead3db` before writing new code. The coordinates below come from the coordinator's account of the bakkie log `~/projects/math/verify-20261226s/196.log`. **All four repairs are present by inspection.** Both files remain unchanged in tranche 45. A fresh bakkie check is pending.

| Earlier site | Source inspection |
|---|---|
| [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean) `82:19` | `output_eq` applies the induction hypothesis to the remaining sum. The separate head calculation sees either an empty product list or a singleton whose two addresses read the sign and the stored row. |
| [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean) `16:2` | `relation_square` rewrites both dependent range entries in `Binary.product_cell` before replacing the stride by the row length. |
| SlotCorrect `31:62` | `forced_true` supplies the unique candidate in both directions of `relation_advance`. The argument uses `Fin.ext` for values to indices and `congrArg Fin.val` for indices to values. |
| SlotCorrect `64:45` | `run_eq` uses `question_at` with the equality instances of `recover`. The initial square reads the cover and the outgoing bit at $2x+1$ and incoming bit at $2y$. |

### G4 · Emitting the numerical packet

* `8c8f23f41` transports a presentation to [numbered colours](lean/MathProofs/HasseJump/SlotColours.lean). A [reverse scan](lean/MathProofs/HasseJump/SlotBanks.lean) counts leaf occurrences and marks each output with its bank, so children with identical supports still supply disjoint token sets.
* `b5ae033f3` computes an [instruction block](lean/MathProofs/HasseJump/SlotBlock.lean) and its degree tags using a dummy prefix of the correct length. [One request](lean/MathProofs/HasseJump/SlotLocal.lean) contains the palette and carrier sizes, the current program length, a marked instruction and two child frames. Each frame contains only an offset and a list of occupied colours. [Atomic rows](lean/MathProofs/HasseJump/SlotAtomic.lean) use the unique weak order of an empty set or singleton.
* `85d39994c` gives the [stack invariant](lean/MathProofs/HasseJump/SlotRegisters.lean), [local equations](lean/MathProofs/HasseJump/SlotTransitions.lean) and [correctness argument](lean/MathProofs/HasseJump/SlotCompile.lean). At a link, irredundancy makes the previous rectangle empty of arcs. At a fork, the left child stays readable after writing the right child. The induction permits arbitrary pending siblings. `compiles` supplies the previous numerical interface for strictly ranked presentations. `correct` composes it with normalization and evaluation.
* `abaf6f29b` defines a [numerical order](lean/MathProofs/HasseJump/SlotOrdering.lean) for colours, tokens, rows and joint products. The key records degree followed by twice the rank plus the free bit at each visible token. This removes the dependence of addresses on the order chosen by finite-set conversion. Sorting products retains repetitions.
* `27f0deedb` bounds [one block](lean/MathProofs/HasseJump/SlotBlockSize.lean) and [every prefix](lean/MathProofs/HasseJump/SlotStackSize.lean), including malformed tapes. For palette bound $r$ and $n$ singleton leaves put $R=(2r+1)^{2r}2^{2r}$, $J=(4r+1)^{4r}$ and $A=R(n+1)$. After $i$ steps there are at most $i$ frames and $2iA$ lines of at most $A^2J+A+2$ products each.
* `5952c0b2b` costs [annotation](lean/MathProofs/HasseJump/SlotBankCost.lean) and bounds [packet size](lean/MathProofs/HasseJump/SlotCompilerCost.lean) without a time premise. The [time reduction](lean/MathProofs/HasseJump/SlotCompilerTime.lean) charges one local call per instruction. Given `Within M (charge allowance) rules`, the compiler, conditioned counts, rank and recovery walks, and optimal vertex output have bounds with $g(r)=R+J$, using $r=k+2$ on the private-leaf grid. **Open** is a coded implementation and machine bound for the local enumeration in `rules`. It still uses classical finite sets.
* `ec858f32f`, `abaf6f29b` and `6743d1c3a` extend the [umbrella](lean/MathProofs/HasseJump.lean) and [audit](lean/HasseJumpAudit.lean), set the expected module count to 331 and make proof arguments explicit. `c16636b66` updates the [TeX](preprints/hasse-jump-treewidth/paper.tex). See the [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-45-drafts), [proof map](lean/docs/hasse-jump.md#tranche-45-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-45-replay).

**Gap status.** No new verified closure. G1 awaits verification of the automatic solver. Exact width and explicit decomposition output are separate open problems. G2 still needs interval-star source hardness from #194. G3 and G5 remain closed. G4 is partial. Counts distinguish feasible required subsets, each of which may have several realizing extensions. In addition to the local machine bound and verification of the signed algorithms, expression finding, orientation and DAG conversion costs, the thin-set machine costs and formal ETH implications remain open.

### Tranche 45 checks

**No Lean invocation, build, installation or PDF render on xanthe.** A static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 331 project modules without cycles, comprising 279 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. A source scan of these modules and the audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The new section queues 28 statement checks and 67 axiom queries. These cover the 63 public theorems in the 14 new modules and the shared `Extrema.Program` bounds `single_bound`, `pair_bound`, `jointLine_bound` and `size_of_bounds`. The original four diagnostic sites retain their queries. Two examples instantiate correctness and a prefix reply. Two executable blocks test nested bank propagation and the numerical driver with a one-edge fixture and empty carrier. That fixture supplies its own blocks. **These Lean checks have not run on this head.**

**All 37 Python replays exited zero.** The 36 earlier scripts ran under `python3 -B` with default arguments in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new script](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_compiler_replay.py) ran separately with `python3 -B jump_slot_compiler_replay.py`. Commits `e7aecc976`, `c16636b66` and `cf0de27f3` add the script, numerical order, positive star cases and separate packet and extraction counters. An early malformed-input run exposed a negative Python address. The final replay uses truncated natural subtraction. These finite checks share helpers with other scripts. They establish neither Lean elaboration nor a machine cost.

| Check | Observations on the final replay |
|---|---|
| Input | 19 distinct valid tapes, each in two row orders. The reverse mask scan suppressed five of 24 original links. The examples include an overlapping rectangle and an empty one. |
| Emission | 38 programs, 22,470,536 signed lines, 11,235,268 pairs of a row and its negative. Literal weak orders agreed with every stored pair over the integers and modulo the working power of two. All 136 root bins agreed with direct feasible-subset counts. Digit operations checked 146,120 lines and 40 bins. |
| Prefixes | 243 steps across valid and malformed tapes, including 19 forks with identical child supports, 42,631,789 joint products, 126,280 tie products and 2,978,943 empty sums. The five malformed inputs caused two palette rejections and seven subtractions that saturated at zero. No valid input required saturation. |
| Conditioning | 14 grids, 34 cells and 39 conditioned bins. Twelve grids also ran through the digit operations. Six numerators vanished by cancellation. The largest working width was 144 bits. On the star with two sources, requiring the incoming slot left two singletons and forbidding it left the empty subset alone. |

Static TeX checks found balanced braces and environments, 122 resolved references among 52 distinct labels, and corresponding axiom queries for all 35 theorem citations in the new subsection. The tracked 56-page PDF remains the coordinator's tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_compiler_replay.py) | `e578a3b9eaf147127d9567b58dab74f084331b0ecbc66e9f2f4f958fcda945bd` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 45 | `8cd18efcf90b4b39adf24c1b0e69c5e980cefa7d9f590bd590711d425e6f8625` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh `lake build MathProofs.HasseJump` on the pushed head. Use Lean `-M49152` and a single build per worktree. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Revisit the four diagnostics and include the shared bounds and all 14 new modules. Record the build log, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and fresh kernel replay with `leanchecker --fresh -v HasseJumpAudit`. Render the updated TeX and refresh the PDF and digests.

## Tranche 46

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The xanthe worktree started clean at `5dc66d2fcb66`. A fetch from `origin research/hasse-jump-treewidth` followed by `git merge --ff-only FETCH_HEAD` found it current. All checkpoints went to that branch of draft PR #196.

### Reinspection before tranche 46

Before adding code, I compared the reported failure revision `63176ae748af` with the starting head and inspected the current proofs and their dependencies. The site coordinates come from the earlier account of the bakkie log `~/projects/math/verify-20261226s/196.log`. **All four repairs are present by inspection.** Tranche 46 leaves these two files unchanged. A fresh build is pending.

| Reported site | What the current proof does |
|---|---|
| [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean) `82:19` | In `output_eq`, `congrArg₂` separates the tail induction from the head. Selection leaves an empty list or the singleton product reading the signed row and its sign. |
| [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean) `16:2` | In `relation_square`, the two range entries in `Binary.product_cell` are rewritten before the stride is replaced by the row length. |
| SlotCorrect `31:62` | `forced_true` isolates the candidate for each direction of `relation_advance`. `Fin.ext` and `congrArg Fin.val` move between index and value equalities. |
| SlotCorrect `64:45` | `run_eq` applies `question_at` with the equality instances used by `recover`. The initial relation reads the cover and the outgoing and incoming bits at $2x+1$ and $2y$ respectively. |

### G4 · Time for one instruction and a supplied expression

* `98b483ca7` charges [sorting](lean/MathProofs/HasseJump/SlotSorting.lean) and [paired writes](lean/MathProofs/HasseJump/SlotPairedWrites.lean). The support scan discards duplicate colours. The line scan keeps repeated products. Both relative addresses and root tags come from positions in a numerical list.
* `7bfd3fb45` and `b227b1a0c` give the [catalogues](lean/MathProofs/HasseJump/SlotDigits.lean), [row order](lean/MathProofs/HasseJump/SlotOrdering.lean) and [padding](lean/MathProofs/HasseJump/SlotDigitCost.lean). A rank must equal the number of distinct smaller levels. Packed words add a free bit to each rank. The compiler now decodes the degree-prefixed vectors directly. The argument uses a permutation of the abstract keys and recovers their codes. At palette bound $r$, cap every dimension at $4r$, including those of unused branches. The computed padding $(8r+1)^{4r}$ is at most $g(r)^2$ for $g(r)=(2r+1)^{2r}2^{2r}+(4r+1)^{4r}$.
* `6ff14ef29` treats [arbitrary child supports](lean/MathProofs/HasseJump/SlotSupports.lean), [joint orders](lean/MathProofs/HasseJump/SlotJointWords.lean), [Boolean tests](lean/MathProofs/HasseJump/SlotTests.lean) and [queries on views](lean/MathProofs/HasseJump/SlotViewCost.lean). A passing paint may remove one colour. At palette zero its source must be empty. The signed sum includes all joint orders, including those giving identical products.
* `a66cf2db0` and `6698de5e3` compute the [link cases](lean/MathProofs/HasseJump/SlotLinkCost.lean), [extrema](lean/MathProofs/HasseJump/SlotPaintCost.lean) and [signed terms](lean/MathProofs/HasseJump/SlotContribution.lean), then [scan the children](lean/MathProofs/HasseJump/SlotLineScan.lean) and [dispatch](lean/MathProofs/HasseJump/SlotDispatch.lean) each opcode. All extremizers have the same rank. An independent test checks that the winning token is unique and free.
* `7fb1c7dbd` supplies [`rules_time`](lean/MathProofs/HasseJump/SlotRulesTime.lean), the previous local premise `Within M (charge allowance) rules`. It charges construction of the padding, time on the padded request and output size on every request. `emission_time` and `indexing_time` apply the previous results without a local cost hypothesis.
* `4a5f7ecd8` adds [`evaluate_covers` and `expression_fpt`](lean/MathProofs/HasseJump/SlotExpressionTime.lean). A normalized anonymous tape gives the histogram and jump number using $g(k)$. The conditioned histogram, rank and unrank walk, and optimal vertex recovery use $g(k+2)$. The parameter is the supplied palette bound $k$. Correctness assumes a presentation of the directed covers and appropriate query inputs. Vertex recovery uses the order matrix and a valid optimal index.
* `1d5d0e5cc` and `b3fc83db6` add the [replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_digits_replay.py), [audit queries](lean/HasseJumpAudit.lean), [paper proof](preprints/hasse-jump-treewidth/paper.tex) and explicit domains for nested scans. `9ad8f11d9` updates the [proof map](lean/docs/hasse-jump.md#tranche-46-drafts), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-46-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-46-replay).

**Gap status.** No new verified closure. G1 awaits verification of the automatic solver. Exact width and explicit decomposition output remain separate open problems. G2 needs interval-star source hardness from #194. G3 and G5 remain closed. G4 is partial. The local bound is now drafted in the machine model. The semantic specification retains classical choices and there is no extracted executable compiler. The signed algorithms await verification. Finding the expression, costing undirected orientation and DAG conversion, the thin-set machine costs and formal ETH implications remain open. The histogram and index distinguish feasible required subsets. Several extensions may realize a single subset.

### Tranche 46 checks

**No Lean invocation, build, installation or PDF render on xanthe.** Static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 346 project modules without cycles. These comprise 294 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. The scan included the audit and found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The tranche adds 15 modules and revises `SlotOrdering`. `LocalRuleAudit` queues 36 statement checks and 99 axiom queries, covering all 98 new public theorem names plus `HasseJump.Frontier.unpadPower`. The earlier query for `order_perm` remains in place. Two examples specialize the cost results, including the index walk in `treeModel`. Two `#eval` blocks check catalogues and paired writes. Python separately reproduced their expected values, including 75 plain orders and 1,200 packed words on four tokens, and the duplicate saturated product. **The Lean checks have not run on this head.**

**All 38 Python replays exited zero.** The 37 earlier scripts ran sequentially with `python3 -B` and default arguments under Python 3.14.4 in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_digits_replay.py) ran separately with `python3 -B jump_slot_digits_replay.py`. Its independent enumeration inserts each token into a block or a gap in an ordered set partition. During development I interrupted a malformed case whose missing child prefix caused repeated squaring over the integers. That case now uses five-bit modular arithmetic. Valid writes use exact integers. These finite comparisons do not establish Lean elaboration or machine time.

| Check | Observations |
|---|---|
| Catalogue | 54,401 candidate vectors, 5,317 plain words through six tokens, 1,319 packed words through four tokens, 5,276 degree-prefixed rows and 47,009 round trips across token orders. Both strides include the empty word at size zero. |
| Supports | Of 7,680 requests, 3,272 passed and 4,408 failed the palette guard. Among passes, 488 used palette zero and 48 paints had one extra old colour. |
| Unary operations | 1,200 paints. Of 1,200 link cases, 496 were strict, 52 tied and 652 blocked. |
| Union and addressing | 4,032 positive and 3,168 negative products agreed with the parity of shared levels. The sorted lines retained 3,222 repeated products. The replay checked 9,744 writes and 4,872 tags. All 12,624 saturated addresses came from the malformed prefix. |
| Earlier compiler replay | 38 programs, 22,470,536 signed lines, 42,631,789 joint products, 136 root bins and 39 conditioned bins over 14 grids. The five malformed tapes exercised two palette rejections and seven saturated references. |

Static TeX checks found balanced braces and environments, 127 resolved references among 53 distinct labels, and matching axiom queries for all 37 theorem citations in the new subsection. The tracked 56-page PDF remains the coordinator's tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slot_digits_replay.py) | `42aca6573392d6aec1269748c813aaa1ec1b34fa0b4d0ccda30d6c66e1a1b00c` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 46 | `28283ff5167f8041bd710d4a975394ac7325397bc101d6669eda58171e4e7ab9` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for a fresh `lake build MathProofs.HasseJump` on the pushed head. Use Lean `-M49152` and one build per worktree. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Revisit the four diagnostics, the revised row order and the 15 new modules. Record the build log, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and a fresh kernel replay with `leanchecker --fresh -v HasseJumpAudit`. Render the TeX and update the PDF and digests.

## Tranche 47

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The xanthe worktree was clean at `cf246572ed0b`. A fetch from `origin research/hasse-jump-treewidth` followed by `git merge --ff-only FETCH_HEAD` found it current. All checkpoints went to that branch of draft PR #196.

### Reinspection before tranche 47

I checked the sites reported in the earlier bakkie log `~/projects/math/verify-20261226s/196.log` against the source diff from `63176ae748af` and the definitions used in the current proofs. **All four source repairs were present before this tranche.** The new work leaves both files unchanged. The earlier `ExtremaShadow` issue had already cleared on bakkie. No new Lean result is available from this worktree.

| Reported site | Inspection |
|---|---|
| [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean) `82:19` | `output_eq` uses the induction hypothesis for the tail by congruence. A false wire adds the empty sum. A true wire adds one product at the sign and row addresses. |
| [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean) `16:2` | `relation_square` rewrites the two range elements in `Binary.product_cell` before changing the stride to the range size. The resulting address agrees with `cell`. |
| SlotCorrect `31:62` | `forced_true` translates uniqueness in the row scan to uniqueness among finite indices. `relation_advance` uses it in each direction of the column claim. |
| SlotCorrect `64:45` | `question_at` uses the polymorphic equality instances of `recover`. In `run_eq`, the initial square tests the cover, the outgoing slot at $2x+1$ and the incoming slot at $2y$. |

### G4 · Orientation from the order matrix and a named undirected tape

* `1c281cde8` generalizes [colour substitution](lean/MathProofs/HasseJump/SlotColours.lean) and [packs](lean/MathProofs/HasseJump/OrientPalette.lean) a base colour and two bits. It adds the tape replay. `337a4ddfb` reconstructs [child colours](lean/MathProofs/HasseJump/OrientFrames.lean) and [union witnesses](lean/MathProofs/HasseJump/OrientJoin.lean) from vertex lists. [The scan](lean/MathProofs/HasseJump/OrientTape.lean) keeps names through the reverse bank pass. [The agreement proof](lean/MathProofs/HasseJump/OrientCorrect.lean) appends exactly the semantic orientation in any previous output and stack context. The directed tape has at most $L(4k+1)^2$ instructions on $4k$ colours.
* `46a7fbcaa` charges [tests](lean/MathProofs/HasseJump/OrientTests.lean) and [one block](lean/MathProofs/HasseJump/OrientBlocks.lean). `68cd2d915` bounds [every prefix](lean/MathProofs/HasseJump/OrientSpace.lean) and [both scans](lean/MathProofs/HasseJump/OrientTime.lean). Only singleton leaves increase the total number of stored vertex rows. The cost of a local block excludes previous output. The scan accounts for appending the block. The polynomial bound includes malformed tapes.
* `659d0fc7f` connects the [queries](lean/MathProofs/HasseJump/OrientQueries.lean) and [running times](lean/MathProofs/HasseJump/OrientQueryTime.lean) to the directed machine. With $g$ as in tranche 46, the jump number and histogram use $g(4k)$. The conditioned histogram, rank and unrank walk, optimal list at a valid index and automatic search at zero use $g(4k+2)$. The input supplies the order matrix and a named expression for its undirected cover graph.
* `7210ff613` and `85715a603` identify the [list at each index](lean/MathProofs/HasseJump/OrientRepresentatives.lean). At the maximum, a realizing extension has exactly the selected bump set. Ranking its actual flags on a second expression for the same numbered order recovers the numerical index. Two valid indices give the same list exactly when their values agree. This counts one representative per maximum set. It does not count all realizing extensions.
* `46e46011b` connects the [audit](lean/HasseJumpAudit.lean) and umbrella. `9412dbf2f` makes the scan types and rewrites explicit. `a017b9713`, `76282133f`, `85715a603` and `4a81d28be` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-47-drafts), [proof map](lean/docs/hasse-jump.md#tranche-47-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-47-replays).

**Gap status.** No new verified closure. G1 awaits verification of the automatic solver. Exact width and explicit decomposition output remain separate open problems. G2 needs interval-star source hardness from #194. G3 and G5 remain closed. G4 is partial. The supplied undirected orientation cost is now drafted. Finding expressions, charging conversion from general DAGs, thin-set machine costs and the formal ETH implications remain open. The signed and clique-width algorithms await verification. The semantic specifications still use classical choices and no executable implementation of the whole pipeline has been extracted.

### Tranche 47 checks

**No Lean invocation, build, installation or PDF render on xanthe.** Static import traversal from `HasseJumpAudit` found 358 project modules without cycles, comprising 306 HasseJump modules including the umbrella, 43 HasseTreedepth and 9 URMTreewidth. The scan included the audit and found zero occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The 12 new modules and the generalized `SlotColours` are in the import closure.

The new audit section queues 32 statement checks and 72 axiom queries covering all 64 public orientation theorems and eight colour substitution results. Two examples apply the time bounds, including automatic list output in `treeModel`. Two evaluation blocks check the empty expression, a chain and the split colour in the diamond. Python reproduced the expected empty tape instruction, 12 instructions for the chain and 30 for the diamond, including the links $7\to0$ and $1\to7$ in that order. **The Lean audit has not run on this head.**

**All 40 Python replays exited zero.** Under Python 3.14.4 the 38 predecessor scripts and the new tape replay ran sequentially with `python3 -B` and default arguments in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The new index replay ran separately with `python3 -B jump_orientation_indices_replay.py`. It uses explicit families for prefix counts. These comparisons cannot establish Lean elaboration or machine time.

| Check | Observations |
|---|---|
| Tape orientation | 602 presentations, comprising every labelled strict order through four vertices, all 357 increasing orders on five, a diamond and a chain with colour reuse. The interpreter checked 13,707 source instructions and 82,165 emitted instructions, with 3,080 input links dropped and 1,774 directed links emitted. There were 94 cuts with a split base colour and 1,277 empty cuts. |
| Malformed inputs | 1,125 prefix visits on 375 unrestricted tapes over palette bounds zero through two. The tests concerned stack length, row count and emitted block length only. |
| Indexing | 600 orders with two different expressions and different index padding. The replay checked 7,634 round trips across sizes, 15,268 binary walks and 142,560 prefix queries. It found 3,108 optimal extensions and 1,148 indexed representatives, counting each order once. On 344 orders the number of extensions exceeded the number of representatives. |
| Earlier orientation replay | 817 conversions, 86,756 instructions, 1,760,624 port checks and 9,736,056 annotation prefix queries. |

The TeX source has balanced braces and environments, 134 resolved references among 54 distinct labels and matching axiom queries for all 37 theorem citations in the new subsection. The tracked 56-page PDF remains the coordinator's tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Tape replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_orientation_tape_replay.py) | `650992f16448b21132ded75890a5cf7c3c7d65cc2a67ababee96f69d58c9fd52` |
| [Index replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_orientation_indices_replay.py) | `3854cab4768242cf87f29d58fdd6de1094d9f71876e7e0f5a2800ec693c97e49` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 47 | `45bf62d62f01e7b12cedacf3e607b66addcccbf1d17d123bd473225c0ea33870` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for one fresh `lake build MathProofs.HasseJump` on the pushed head. Use Lean `-M49152` and a single build per worktree. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Revisit the four reported sites, the generalized colour substitution and its existing users, the 12 new modules and both new evaluation blocks. Record the build log, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and fresh kernel replay with `leanchecker --fresh -v HasseJumpAudit`. Render the TeX, then refresh the PDF and digests.

## Tranche 48

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The worktree on xanthe was clean at `c7a853b56694`. Fetching `origin research/hasse-jump-treewidth` and running `git merge --ff-only FETCH_HEAD` found it current. All checkpoints went to the branch of draft PR #196.

### Reinspection before tranche 48

Before writing new code, I compared `63176ae748af` with the starting head and inspected each proof against the definitions it uses. The coordinates come from the [tranche 43 account](#tranche-43) of the coordinator's bakkie log `~/projects/math/verify-20261226s/196.log`. The earlier `ExtremaShadow` diagnostic had already cleared. **All four reported source repairs were present by inspection.** Both files are unchanged in this tranche. A fresh bakkie build is still required.

| Reported site | What the current proof does |
|---|---|
| [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean) `82:19` | `output_eq` uses congruence to isolate the induction hypothesis on the tail. The false head contributes the empty sum. The true head reads the sign and the chosen row in a singleton product. |
| [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean) `16:2` | `relation_square` rewrites both indexed range elements in `Binary.product_cell` before rewriting the range length to the stride of `cell`. |
| SlotCorrect `31:62` | `forced_true` uses `Fin.ext` in one direction and projection to natural indices in the other. `relation_advance` uses both directions to express the column claim. |
| SlotCorrect `64:45` | The equality instances in `question_at` match the polymorphic `recover`. The initial square in `run_eq` tests a cover and slots $2x+1$ and $2y$. |

### G4 · From a named DAG expression to the indexed path order

* `e8056d8ea` generalizes the [postorder stack](lean/MathProofs/HasseJump/OrientTape.lean) and [prefix bound](lean/MathProofs/HasseJump/OrientSpace.lean). A polynomial generator sees a marked instruction, the input frames and a fixed environment. The fold pays for appending each block. `34c4992a4` reads the [directed rectangles](lean/MathProofs/HasseJump/DagArcs.lean), computes the [strict path matrix](lean/MathProofs/HasseJump/DagOrder.lean) and tests the diagonal. Valid syntax and full vertex support remain hypotheses for the cycle test.
* `0d21e3616` [packs](lean/MathProofs/HasseJump/DagPalette.lean) two colour masks, a base colour and three banks into $p=3k4^k$ names. The [mask scans](lean/MathProofs/HasseJump/DagFaces.lean) use the full matrix even when a path leaves the current cut. `1e827f322` scans vertices in numerical order, retains the last occurrence of each occupied name, [moves classes](lean/MathProofs/HasseJump/DagRouting.lean) through the spare bank and generates [cross covers](lean/MathProofs/HasseJump/DagCross.lean).
* `c87a1b9af` identifies each [emitted block](lean/MathProofs/HasseJump/DagTape.lean) with the semantic construction in any stack and output context. The [translated expression](lean/MathProofs/HasseJump/DagTranslation.lean) has at most $L(1+\min\{n,p\})^2$ instructions. `3f8f5d1b5` charges [generation of the power and the conversion](lean/MathProofs/HasseJump/DagTime.lean) in time and output size polynomial in $s+4^k$ for coded request size $s$. The caller supplies no matrix or power.
* `e69989167` composes the [queries](lean/MathProofs/HasseJump/DagQueries.lean) and [time bounds](lean/MathProofs/HasseJump/DagQueryTime.lean). With $g(r)=(2r+1)^{2r}2^{2r}+(4r+1)^{4r}$ the report uses $s+g(p)$ and the conditioned histogram, binary walk, optimal list and automatic search at zero use $s+g(p+2)$ as polynomial arguments. `174587560` extends the [comparison of presentations](lean/MathProofs/HasseJump/DagInvariance.lean) to ranking the first list's actual bumps on a second tape for the same numbered order. The indices distinguish required subsets. There is one representative per maximum set, which can have multiple realizing extensions.
* `19bcaf56c` adds the [audit](lean/HasseJumpAudit.lean), umbrella imports and [replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_dag_tape_replay.py). `6b025330b` makes index equalities, witnesses and the cost argument explicit. `65b219cd3`, `3fea3676d` and `174587560` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-48-drafts), [proof map](lean/docs/hasse-jump.md#tranche-48-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-48-replay).

**Gap status.** No new verified closure. G1 needs the automatic solver build and audit. Exact treewidth computation and explicit decomposition output remain open. G2 needs the interval-star source hardness from #194. G3 and G5 remain closed. G4 is partial. This draft charges conversion from supplied DAG expressions for unweighted queries. Expression finding, the separate annotation automaton, arbitrary weights for this route, thin-set query and decoder machine costs and the formal ETH implications remain open. The signed and clique-width algorithms await verification. Semantic specifications retain classical choices. No executable for the whole pipeline has been extracted.

### Tranche 48 checks

**No Lean invocation, build, installation or PDF render on xanthe.** Static import traversal from `HasseJumpAudit` found 374 project modules without cycles, comprising 322 HasseJump modules including the umbrella, 43 HasseTreedepth and nine URMTreewidth. The traversal includes all 23 changed Lean files counting the audit itself. Across the project closure and audit the scan found zero occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The new audit section queues 38 statement checks and 80 axiom queries covering all 75 public `Shortcut` theorems and five shared results. Two examples instantiate the translation bound and the index-zero operation in the tree model. Two evaluation blocks exercise the empty tape expression, a cycle and a chain. A separate Python comparison using these fixtures reproduced the exact 17 instructions of the chain with zero, one or two insertions of the shortcut, including links $5\to79$ and $37\to5$ in that order. **The Lean audit and its evaluations have not run on this head.**

**All 41 Python replays exited zero.** The 40 previous scripts ran sequentially with default arguments under Python 3.14.4 and `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The new `python3 -B jump_dag_tape_replay.py` ran separately. I corrected an off-by-one in an expected total during development. The final enumeration includes the graph on zero vertices. The final run includes the alternate-presentation rank comparison.

| Check | Observations from the new replay |
|---|---|
| Strict paths | 4,166 labelled loopless digraphs through four vertices and 1,024 forward digraphs on five. The flood agreed with Warshall closure on all 5,190 inputs. The diagonal detected 3,593 cyclic graphs, leaving 1,597 DAGs. There were 29,892 repeated arc occurrences across the inputs. |
| Reduction | 31,157 local blocks and 97,760 emitted instructions on the small DAGs. A separate profile calculation and literal interpreter checked the instructions, colours and induced covers. There were 1,667 shortcuts and 9,288 frames with split colours. |
| Indexing | 600 numbered path orders, 13,380 round trips, 26,760 binary walks and 253,372 prefix queries. The explicit histogram matched before and after reduction. |
| Ranking an earlier list | For 997 alternate presentations, an independent counter from linear extensions respecting the current arcs recovered 1,806 indices with 17,124 prefix queries. |
| Reused colours | A 24-vertex transitive tournament given with two colours used 93 input instructions and emitted 405. Removing 253 shortcuts left the 23 covers of the chain. |

These comparisons use explicit families and finite interpreters. They establish neither Lean elaboration nor the machine bounds. The TeX source has balanced braces and environments, 150 resolved references among 56 distinct labels and matching axiom queries for all 40 theorem citations in the new subsection. The tracked PDF remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_dag_tape_replay.py) | `ad096a98a5ab49b450b7b0c2a76dbd7cf5aff120506e6c6eddd039401f37332d` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 48 | `698431dd63c45795483ffb7a30d9c3a4681b1a1f5850e9d6c2166786ae495468` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for one fresh `lake build MathProofs.HasseJump` on the pushed head, with Lean `-M49152` and a single build per worktree. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Revisit the four prior diagnostics, the shared stack with its orientation instance, the 16 new modules and both evaluation blocks. Record the build log, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with `leanchecker --fresh -v HasseJumpAudit`. Render the updated TeX and refresh the PDF and digests.

## Tranche 49

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The xanthe worktree was clean at `47ab1e22534c`. Fetching `origin research/hasse-jump-treewidth` and running `git merge --ff-only FETCH_HEAD` found it current. The checkpoints are on the branch of draft PR #196.

### Reinspection before tranche 49

Before adding code I compared `63176ae748af` with the starting head and checked the four proofs against their definitions. The source coordinates are from the [tranche 43 account](#tranche-43) of the bakkie log `~/projects/math/verify-20261226s/196.log`. The earlier `ExtremaShadow` diagnostic had cleared. **All four repairs are present by inspection.** Neither file changed in this tranche. A fresh build on bakkie is pending.

| Reported site | Inspection |
|---|---|
| [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean) `82:19` | `output_eq` applies `congrArg₂` to put the tail under the induction hypothesis. For the head, a false bit contributes zero and a true bit contributes the singleton product via `sign_address` and `addr`. |
| [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean) `16:2` | `relation_square` rewrites both indexed range entries in `Binary.product_cell` before reducing the length to the stride in `cell`. |
| SlotCorrect `31:62` | `forced_true` converts the unique column between natural and finite indices with `Fin.ext` and `congrArg Fin.val`. `relation_advance` uses the equivalence in both directions for `claimColumns`. |
| SlotCorrect `64:45` | `offset` uses lawful Boolean equality and `question_at` uses the same decidable equality as polymorphic `recover`. The seed in `run_eq` reads the cover test and slots $2x+1$ and $2y$. |

### G4 · A costed reduction from thin Hitting Set

* `446dac465`, `a25e81ca5` and `79ed5b19b` encode [both dimensions and the cells](lean/MathProofs/HasseJump/ThinInputData.lean), number the [source vertices](lean/MathProofs/HasseJump/ThinInput.lean) and [scan ordered pairs](lean/MathProofs/HasseJump/ThinInputCost.lean). For $q$ rows and $m$ sets, put $s=q+m+1$. The graph has $n=2q+1+2mq$ vertices. Its $a$ arcs in lexicographic order determine the numbering of the private pairs.
* `94761b5ef` and `a25e81ca5` compute the [start times and colours](lean/MathProofs/HasseJump/SixCycleLayoutCode.lean) from the numbering and [reuse the local names](lean/MathProofs/HasseJump/ThinLayout.lean) across sets. The [tape](lean/MathProofs/HasseJump/LinearTape.lean) agrees with the earlier sweep including the order of ties and links. The [cost proof](lean/MathProofs/HasseJump/LinearTapeCost.lean) uses stable partitions for the sort and position tests for the list of vertices already introduced.
* `7b3605375` constructs the [same linear expression](lean/MathProofs/HasseJump/ThinQuery.lean) on $8q+7$ colours for directed covers and undirected Hasse adjacency. The [query cost](lean/MathProofs/HasseJump/ThinQueryCost.lean) includes the matrix and the instructions. For $N=2n+4a$ target vertices and $L$ instructions, $N+1\le7s^4$, $L\le(N+1)^2$ and $N+L+1\le98s^8$.
* `eb0b94fbf` transports [maximum induced DAGs](lean/MathProofs/HasseJump/ThinProjection.lean) and tests $J+1+(2q+1+2m)=2n+2a$ for a value reply $J$. For an optimal list, the [word decoder](lean/MathProofs/HasseJump/ThinWord.lean) reads the least surviving demand of each row or falls back to the row index. It checks the resulting word on the original table. With zero rows the same target and reply arise for $m=0$ and $m=1$, with opposite answers.
* `65149fbf4` charges [both decoders](lean/MathProofs/HasseJump/ThinReadCost.lean) and [one solver call](lean/MathProofs/HasseJump/ThinMachine.lean). Each reply has code size at most $(N+1)^2$. The composed time is $p(I)+t(Q(I))$ where $p(I)$ is polynomial in $s$. `8055d70d5` uses the [common factor bound](lean/MathProofs/HasseJump/ThinBounds.lean) to [transfer the binary exponent](lean/MathProofs/HasseJump/ThinTime.lean) for either operation, either link mode and either size measure, $N+L$ or full code size. Three applications of `peak` avoid assuming a monotone parameter factor.
* `86339b175` [recovers the matrix](lean/MathProofs/HasseJump/ThinDirected.lean) from a valid directed linear tape and its dimensions. This identifies the earlier DAG report and first list on the same order. The [directed lower bound](lean/MathProofs/HasseJump/ThinDirectedTime.lean) works on this smaller code for both size measures and both reply formats. An undirected input still includes the order.
* `3120d75d2` and `79ed5b19b` add the [audit](lean/HasseJumpAudit.lean), [imports](lean/MathProofs/HasseJump.lean) and [replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_thin_tape_replay.py). `2d47f9484` shares [the arc lookup](lean/MathProofs/HasseJump/SixCycleCode.lean) between the matrix and interval constructions and shares the table lookup between construction and recovery. `bb2f71ef5` and `c292a0bb2` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-49-drafts), [proof map](lean/docs/hasse-jump.md#tranche-49-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-49-replay).

**Gap status.** No new verified closure. G1 awaits the automatic solver build and audit. Computing exact treewidth and outputting a decomposition remain open. G2 needs the interval-star hardness result from #194. G3 and G5 remain closed. G4 is partial. The draft now charges the thin-set query and decoders. Both `Thin.binary_lower` and `Thin.Directed.binary_lower` assume `¬ SixCycle.BinaryTime M Grid.answer Grid.size Grid.q` in the same cost model. The ETH implications for this premise and the directed feedback vertex set premise are external. The signed and clique-width algorithms await verification. Expression finding, the separate annotation automaton and arbitrary weights on this expression route remain open. Classical choices remain in semantic specifications. No executable for the full pipeline has been extracted.

### Tranche 49 checks

**No Lean invocation, build, installation or PDF render on xanthe.** Static import traversal from `HasseJumpAudit` found 390 project modules without cycles. The total includes 338 HasseJump modules counting the umbrella, 43 HasseTreedepth and nine URMTreewidth. The traversal covers all 20 changed Lean files including the audit. Scanning the closure and audit found no occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The new audit section queues 49 statement checks and 89 axiom queries. These cover all 86 public theorems in the 16 new modules, `SixCycle.Instance.edge_at`, `Thin.size_bound` and `Thin.call_bound`. Three examples specialize the query construction and lower bounds. Two evaluation blocks check zero rows, first and fallback demands, present and missing cells and directed matrix recovery. **The Lean audit and evaluations have not run on this head.**

**All 42 Python replays exited zero.** The scripts ran sequentially with default arguments using `python3 -B` under Python 3.14.4 in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_thin_tape_replay.py) also passed separately.

| Check | Observations from the new replay |
|---|---|
| Inputs | 193 tables, including 140 yes and 53 no. All tables through $m=3,4,2,1$ for $q=0,1,2,3$ respectively, plus two more with $q=2,m=3$. The arc scan found 6,660 arcs. |
| Linear expressions | 136,208 instructions, 26,836 retired vertices and up to 262 target vertices. An independent traversal checked the precise instruction sequence. Both interpretations agreed with the intended edges. |
| Directed input | Reverse topological closure reconstructed all 5,570,180 entries across the 193 target matrices. The earlier literal backward flood also agreed on the seven targets of size at most 30. |
| Optimum | All 542 maximum induced DAG projections were enumerated. There were multiple projections for 140 tables. Independent target checks covered 46 matching optima for $n\le11$ and five order-ideal optima for $N\le10$. The larger cases use the six-cycle identity and explicit realizing lists. |
| List recovery | 1,073 lists with all comparisons and exact bump sets checked, including 531 with off-diagonal bumps. The projection checks encountered 546 fallback rows and 88 rows with multiple demands. All word and value tests agreed with the direct hitting-word search. |

A separate Python comparison checked stable refinement against stable descending sort on all 9,841 start vectors of length zero through eight over three times. I also read the numerical list fixtures from the new audit section into Python. The empty cases shared the eight-instruction tape and jump count zero. The one-cell examples gave $N=30,L=126,J=14$ and $N=38,L=162,J=19$, with the expected acceptance bits. The two deletion fixtures gave words $[1,1]$ and $[0,1]$.

These finite checks cannot establish the Lean proofs, complexity bounds or source hardness. The TeX source has balanced braces and environments, 153 resolved references among 58 labels and matching axiom queries for all 37 theorem citations in the new proof. The PDF remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_thin_tape_replay.py) | `a6cab57e61dd615c6dafc389dce53375caefe29bf190722ec6f02a963f9d8c3c` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 49 | `1d592f91edc4dfb67edcb8334b9116739c88c9540a52c6f8ad2b552a8ac1876c` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** The last completed library audit covers tranche 21. Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` for one fresh `lake build MathProofs.HasseJump` on the pushed head. Use Lean `-M49152` with one build per worktree. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Revisit the four reported sites, the shared arc and table reads, stable sorting with ties, the two input codes and both evaluation blocks. Record the fresh log, prohibited marker scan, `#print axioms` and `collectAxioms` results allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with `leanchecker --fresh -v HasseJumpAudit`. Render the updated TeX and refresh the PDF and digests.

## Tranche 50

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The worktree on xanthe was clean at `2398063b833fe577012ef2147e892d9d93e2f721`. Fetching `origin research/hasse-jump-treewidth` followed by `git merge --ff-only FETCH_HEAD` confirmed it was current before edits. Checkpoints went to the existing draft PR #196.

### Reinspection before tranche 50

I compared the starting head with `63176ae748af` and inspected the four reported proofs against their definitions before adding code. The locations below are the old diagnostics from the [tranche 43 account](#tranche-43) of `~/projects/math/verify-20261226s/196.log` on bakkie. The preceding `ExtremaShadow` failure had cleared. **All four source repairs are present.** This was inspection only. Neither affected file changed in tranche 50.

| Previous site | What is present at the starting head |
|---|---|
| [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean) `82:19` | In `output_eq`, `congrArg₂` uses the induction hypothesis for the tail. Splitting the wire bit leaves zero in the false branch and a singleton product simplified by `sign_address` and `addr` in the true branch. |
| [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean) `16:2` | `relation_square` rewrites both `List.getElem_range` occurrences in `Binary.product_cell` before using `List.length_range` to match the row stride. |
| SlotCorrect `31:62` | The two directions of `forced_true` use `Fin.ext` and `congrArg Fin.val` to transfer uniqueness. `relation_advance` applies them in both directions of `claimColumns`. |
| SlotCorrect `64:45` | `offset` assumes lawful Boolean equality. `question_at` uses the decidable equality from polymorphic `recover`. The seed in `run_eq` uses the cover test and slots $2x+1$ and $2y$. |

### G1 · A tree decomposition from the order matrix

* `7c80abaf0` factors the search induction into [ScheduleRegions](lean/MathProofs/HasseJump/ScheduleRegions.lean). The [signed calculation](lean/MathProofs/HasseJump/RankAutomatic.lean) and the bag proof use the same accepted regions, overlap, child boundaries and edge routing.
* `1d6cbc495` identifies [positions by binary paths](lean/MathProofs/HasseJump/BagTree.lean). A vertex outside the parent bag stays in one child. A vertex in the parent reaches every child where it occurs. The resulting [highest occurrences and edge coverage](lean/MathProofs/HasseJump/BagCoverage.lean) give a [rooted decomposition](lean/MathProofs/HasseJump/BagForest.lean) on these positions, including distinct nodes with equal bags.
* `286caa75b` projects the [numerical journal](lean/MathProofs/HasseJump/BagOutput.lean) onto the completed job bit and root list. The output is the first accepted guess $t$, the measured width $b$ and a postorder tape. If $w$ is Hasse treewidth then $t\le w\le b\le5(t+1)$. The [machine bound](lean/MathProofs/HasseJump/BagOutputCost.lean) includes rejected guesses and the final traversal. It is $C((Q(5(w+1)+2)+1)(n+1))^E$ with $Q(i)=(i+4)^{2i+4}$.
* `4d6681f37` gives the [output specification and size](lean/MathProofs/HasseJump/BagOutputSize.lean) without requiring a supplied schedule. The tape has at most $2n+1$ records. The whole triple has code size at most $(2n+1)(n^2+n+4)+4n+6$. `18636066c` adds the converse for the [reader](lean/MathProofs/HasseJump/BagTape.lean). Rewriting the final tree recovers the entire accepted tape. The reader checks the structure. The region proof establishes graph validity.

### G4 · One conditional lower bound for several inputs

* `a3a0de6ad` shares the [one-call composition](lean/MathProofs/HasseJump/ThinMachine.lean) and [parameter transfer](lean/MathProofs/HasseJump/ThinTime.lean) between representations. For a table with $q$ rows and $m$ sets, the coded graph has $n=2q+1+2mq$ vertices and $a$ arcs. The [feedback test](lean/MathProofs/HasseJump/ThinFeedback.lean) accepts a minimum deletion count $d$ exactly when $d+2q+1+2m=n$. This handles impossible quotas at zero rows. The underlying pathwidth is at most $4q$. The Hasse treewidth of the order on $N=2n+4a$ vertices is at most $8q+1$.
* `52479b586` and `d8283075f` use [closed intervals](lean/MathProofs/HasseJump/Intervals.lean) and [numbered endpoints](lean/MathProofs/HasseJump/SixCycleLayoutCode.lean) to [emit every row](lean/MathProofs/HasseJump/PathBags.lean) from time zero through the last start. The [supplied path](lean/MathProofs/HasseJump/ThinPathBags.lean) has at most $(m+1)(a+1)$ bags and measured width at most $8q+5$. The [row cost](lean/MathProofs/HasseJump/PathBagsCost.lean) and [query bounds](lean/MathProofs/HasseJump/ThinPathCost.lean) charge both endpoint lists, all scans and the whole order and bag code.
* `aeafd2062` states the [joint implication](lean/MathProofs/HasseJump/ThinWidthTime.lean). The single premise is `¬ SixCycle.BinaryTime M Thin.Grid.answer Thin.Grid.size Thin.Grid.q`. It implies the feedback number premise of `SixCycle.binary_lower` in the same cost model. It excludes $2^{o(k\log k)}$ times a fixed polynomial for jump values and optimal lists on orders of height at most two. For the order alone, $k$ is actual treewidth or pathwidth and size is $N$. With the path supplied, size is the full code and $k$ may also be the width of that particular path. The earlier linear expression results, including directed tapes without the order matrix, share this premise.
* `24105bc83` adds the [audit](lean/HasseJumpAudit.lean). `50dc75f24`, `d8283075f`, `a7dbdbe23` and `18636066c` cover the [TeX](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-50-drafts), [proof map](lean/docs/hasse-jump.md#tranche-50-drafts), further audit checks and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-50-replays).

**Gap status.** No new verified closure. G1 awaits the solver and output audit. Computing exact treewidth in the same bound remains open. G2 needs the source hardness theorem for extension counting with a supplied deletion set to stars from #194. G3 and G5 remain closed. G4 is partial. The common premise has yet to be derived from ETH in the formal model. The signed and clique-width algorithms await verification. Expression finding, the separate annotation automaton and arbitrary weights on the DAG route remain open. Classical choices remain in semantic specifications. There is no extracted executable for the full pipeline.

### Tranche 50 checks

**No Lean invocation, build, installation or PDF render on xanthe.** Traversing imports statically from `HasseJumpAudit` found 404 project modules with no cycles, comprising 352 HasseJump modules including the umbrella, 43 HasseTreedepth and nine URMTreewidth. This includes all 23 changed Lean files when counting the audit itself. The closure and audit contain zero `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The new audit section queues 85 statement checks, 80 axiom queries, four examples and two evaluation blocks. Together with earlier queries it covers all 67 public theorems in the 14 new modules and the affected public lemmas in existing modules. The evaluations cover the empty order and two-chain, child order, a stack underflow and an extra subtree, zero-row tables and present and missing cells. **These Lean checks have not run on this head.**

**All 44 Python replays exited zero.** They ran sequentially with default arguments under Python 3.14.4 using `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). Both new scripts also passed separately. The final tree replay ran again after adding the code-size and exhaustive reader checks.

| Finite check | Observations |
|---|---|
| [Tree output](research/reports/2026-11-29-hasse-jump-treewidth/jump_decomposition_replay.py) | 4,601 inputs, 12,097 bags, 3,748 forks and 543 rejected guesses, including 11 rejections below the root. All vertex and leaf edge coverage, highest occurrence, connectivity and width checks passed. |
| Width and size | Exact elimination with fill edges on 4,595 inputs through 12 vertices. Six larger empty graphs, paths and stars use their known widths. The guess was strictly below treewidth on 4,589 inputs. The largest report cost 3,346 code units. Equality in the size bound occurred on the empty order. |
| Journal and reader | 410 comparisons with full zero-weight numerical journals. Larger examples simulate the job stack and bags. Every output round-tripped. On all 16,383 bit strings of lengths zero through 13, independent enumeration of tree shapes agreed with 197 acceptances and 16,186 rejections. The seven-chain gave $(t,w,b)=(0,1,4)$ and code size 82. |
| [Supplied path](research/reports/2026-11-29-hasse-jump-treewidth/jump_thin_path_replay.py) | 193 tables, 346 source bags and 11,400 target bags. The replay checked 6,660 source arcs and 42,265 target edges. The longest target list had 173 rows. Clipping at the last start shortened an interval on 192 inputs. |
| Width and feedback | Maximum widths were 12 and 29. The source and target bounds were attained on 190 and 186 tables respectively. Cycle branching and subset search agreed. The additive test matched 140 yes and 53 no instances, including four zero-row tables and three impossible quotas. |

The finite checks do not certify the proofs, asymptotic costs or source hardness. Static TeX checks found balanced braces and environments, 162 resolved references among 60 distinct labels and matching axiom queries for all 41 theorem mentions in the new proofs. The PDF is still the coordinator's 56-page tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Tree replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_decomposition_replay.py) | `edcb888af3ffb8feb4d14e733614b17e72d47d7d6a4cc16515b1e5eff184917e` |
| [Path replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_thin_path_replay.py) | `6d6d79c4accd9d251ef2447c642bf8b123377b31ab50a0d50c1dc3b9f8b7b683` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 50 | `ccc020794275ffbbbe0b12de5c3cdd0a5befddfc878f7fa62c6d31d27249264b` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run one fresh `lake build MathProofs.HasseJump` on the pushed head with Lean `-M49152` and one build per worktree. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Revisit the four reported sites, region induction, reader, path endpoints, machine composition and both evaluation blocks. Record the fresh log, prohibited marker scan, `#print axioms` and `collectAxioms` outputs allowing only `propext`, `Classical.choice` and `Quot.sound`. Replay the kernel with `leanchecker --fresh -v HasseJumpAudit`. Render and inspect the updated paper, then refresh the PDF and digests.

## Tranche 51

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The worktree on xanthe was clean at `057bc76adf6e8ec362e2e9267933e64ac69c9548`. Fetching `origin research/hasse-jump-treewidth` and running `git merge --ff-only FETCH_HEAD` confirmed that head before edits. Checkpoints went to the existing draft PR #196.

### Reinspection before tranche 51

I inspected the four [previously reported sites](#reinspection-before-tranche-50) first. [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean) still uses the tail induction hypothesis and splits the wire bit in `output_eq`. [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean) still rewrites both range indices before the row stride in `relation_square`, transfers uniqueness via `Fin.ext` and `congrArg Fin.val` in `forced_true` and requires lawful Boolean equality for `offset`. Neither file changed. The four repairs still need a fresh build.

### G2 · From interval items to one counting query

This addresses the forest, orientation and width claims in [section 3 of the research note](research/reports/2026-11-29-hasse-jump-treewidth/README.md#3-counting-stays-hard-when-every-optimal-block-is-known). No hardness premise is used in the new constructions.

* `4cfda8892` and `95f3338ab` give the [leaf argument](lean/MathProofs/HasseJump/ForestLift.lean), [coded equivalence](lean/MathProofs/HasseJump/Modulator.lean) and [minimum sizes](lean/MathProofs/HasseJump/PairFeedback.lean). Deleting both copies leaves a forest exactly when the original deletion does. For arbitrary deletions in the lift, project the deleted vertices by forgetting the copy bit. In the proof, retain just the surviving copies incident with lifted edges of the test subset. This rules out spurious private leaves. The two minimum undirected feedback vertex numbers satisfy $\tau(G)\le\tau(H)\le2\tau(G)$. G4 concerns directed feedback in a different graph.
* `3328f848c` chooses [one centre copy](lean/MathProofs/HasseJump/StarRadius.lean) per consistently oriented star. It lies within two steps of every surviving copy in its component. The [elimination forest](lean/MathProofs/HasseJump/StarWidth.lean) and [interval bags](lean/MathProofs/HasseJump/StarPath.lean) give treedepth at most $2K+4$ and treewidth and pathwidth at most $2K+3$ for any $K$ deletions to stars, independently of orientation.
* `fea531842` shares the [strict path matrix and cost](lean/MathProofs/HasseJump/StrictPath.lean) with [DagOrder](lean/MathProofs/HasseJump/DagOrder.lean) and [DagReach](lean/MathProofs/HasseJump/DagReach.lean). The [generator order](lean/MathProofs/HasseJump/AnchorOrder.lean) uses anchors, roots and a list of leaf owners. After deleting the anchors the covers are exactly the private predecessor arcs. `b4485f80e` derives the [star witness](lean/MathProofs/HasseJump/AnchorStars.lean) and [query specification](lean/MathProofs/HasseJump/AnchorQuery.lean). On $n$ original labels the query has $2n$ vertices, height at most two, $2K$ valid deletions, residual diameter at most four, the three width bounds, jump number $\max(0,n-1)$ and known private pairs.
* `90644c71b` and `6545d75ab` start from unary $(K,p,T)$ and a list of item triples $(s,t,d)$. The [expansion](lean/MathProofs/HasseJump/AnchorPadding.lean) computes dummy multiplicities by consecutive prefix differences and private multiplicities by $d-1$. The [cost](lean/MathProofs/HasseJump/AnchorCost.lean) includes the entire query. Its exact count is the number of [order-preserving bijections](lean/MathProofs/HasseJump/AnchorCount.lean) for the reflexive generator closure. For $K>0$, positive sizes and $p\ge T+1+\sum d$, the [output size](lean/MathProofs/HasseJump/AnchorSize.lean) satisfies $2n+2T=2(Kp+\sum_{t\ge K}d)$. A valid window has $0\le s<t\le K$, so only the sink contributes to that sum.
* `d3a212071` adds the two replays. `9469d5694` updates the [paper](preprints/hasse-jump-treewidth/paper.tex), including written sharpness examples. `7acb58af0` addresses namespace and rewrite issues by inspection. `52323c756` updates the [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-51-drafts), [proof map](lean/docs/hasse-jump.md#tranche-51-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-51-replays). `9d072fc62` tests equality at the padding threshold and corrects the description of [liftParent](lean/MathProofs/HasseJump/Treedepth.lean). A root path visits the lower copy before the upper one. The definition is unchanged.

**Gap status.** No new verified closure. G2 still needs an explicit identification of the numbered generators with the separate labels of [PR #194](https://github.com/derekblair/math-proofs/pull/194) and a formal reduction from graphs including the cost of generating the items, choosing primes, making the queries and recovering the count. The comparison with the companion branch was by inspection. G1 awaits the solver and output audit. Computing exact treewidth within the proposed bound remains open. G3 and G5 remain closed. G4 still needs the thin Hitting Set premise derived from ETH in the formal model. The signed and clique-width algorithms await verification. Expression finding, the separate annotation automaton and arbitrary weights on the DAG route remain open.

### Tranche 51 checks

**No Lean invocation, build, installation or PDF render on xanthe.** A static traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) found 417 project modules with no cycles, comprising 365 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth. This covers all 20 changed Lean files including the audit and the comment correction in Treedepth. The closure and audit contain zero `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

`PairForestChecks` queues 77 statement checks and 77 axiom queries including all 59 public theorems of the 13 new modules. Three examples exercise arbitrary projection, the assembled query and its polynomial cost. One evaluation block checks padding, owner multiplicity, doubled indices, reachability, redundant anchor edges, lift dimensions and the empty input. **These Lean checks have not run on this head.** The last completed library audit covers tranche 21.

**All 46 Python replays exited zero.** The 44 existing scripts ran sequentially with default arguments under Python 3.14.4 using `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). Both new scripts passed separately and again after extending the size check to equality.

| Finite check | Observations |
|---|---|
| [Paired deletions](research/reports/2026-11-29-hasse-jump-treewidth/jump_feedback_replay.py) | All 4,474 labelled orders through five vertices and two explicit examples. Of 139,207 paired tests, 2,294 retained a cycle and 9,472 left a forest outside the star case. Lifted star components attained diameter four on 13,125 tests and five on 12,275. |
| Arbitrary deletions | Of 4,406,517 masks, 4,369,381 left forests. Every such projection left a forest and cost at most the original deletion. The diamond and two joined diamonds attained $(\tau(G),\tau(H))=(1,1)$ and $(1,2)$. Sharpness is written and replayed only. |
| [Anchor builder](research/reports/2026-11-29-hasse-jump-treewidth/jump_anchor_replay.py) | 1,792 queries with up to 74 lifted vertices. Independently labelled generators and reachability agreed with the numerical versions. There were 936 queries with a redundant generator and 960 attaining diameter four. A separate malformed input tested ignored references and a backward exit. |
| Size, width and count | 532 exact size comparisons including 69 on the padding boundary. The constructed maximum bag size and ancestor depth both reached $2K+4$ on 1,552 queries. For 394 inputs with at most seven original labels, enumeration of bijections agreed with direct optimization on the lift, including the optimum and the union of optimal bump sets. |

The finite checks do not establish the proofs, cost bounds or source hardness. Static TeX checks found balanced braces and environments, 169 resolved references among 64 distinct labels and matching axiom queries for all 24 Lean mentions in the new subsection. The PDF is still the coordinator's 56-page tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Feedback replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_feedback_replay.py) | `d662dde18a1afd94deb318695d1d664dd5ac891412de82350c1d732b97a5843b` |
| [Anchor replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_anchor_replay.py) | `233e063746e8a1c91bcbcbb2e7f6acd38f6ce884301405223016422fd0fffac1` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 51 | `c6313f1fa2b227bccdf603d6ed16272095f4fb3861e4c5de819dd5c583fd22da` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run one fresh `lake build MathProofs.HasseJump` at the pushed head with Lean `-M49152` and one build per worktree. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true`. Revisit the four reported sites, forest projection, the shared DAG scan, star intervals, owner multiplicities, size and counting equivalence. Record the fresh log, prohibited marker scan, `#print axioms` and `collectAxioms` outputs allowing only `propext`, `Classical.choice` and `Quot.sound`. Replay the kernel with `leanchecker --fresh -v HasseJumpAudit`. Render and inspect the paper, then update the PDF and digests.

## Tranche 52

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The worktree on xanthe was clean at `81a35f1cd929829fc1ba1d780cfff2972a8ce43c`. Fetching `origin research/hasse-jump-treewidth` and running `git merge --ff-only FETCH_HEAD` confirmed that head before edits. Checkpoints went to the existing draft PR #196.

### Reinspection before tranche 52

I inspected all four [previously reported sites](#reinspection-before-tranche-50) first. In [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean), `output_eq` specializes the tail induction hypothesis and splits on the wire bit. In [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean), `relation_square` rewrites the two indices before the stride, `forced_true` uses `Fin.ext` and `congrArg Fin.val` for uniqueness and `offset` requires lawful Boolean equality. Both files are unchanged. These repairs still need a fresh build.

### G2 · From named items to the clique count

* `9ea16a5c5` and `30487bc14` count [occurrences of each owner](lean/MathProofs/HasseJump/AnchorFiber.lean), [serialize the items](lean/MathProofs/HasseJump/AnchorItems.lean) and [number all labels](lean/MathProofs/HasseJump/AnchorLabels.lean). Each owner gets a bijection from its child indices to the positions that carry its number. Distinct items with equal triples retain distinct roots. The sink sentinel contributes to no prefix below $K$. The padding identity includes negative values before truncation.
* `24200e730` identifies the [generators](lean/MathProofs/HasseJump/AnchorGenerator.lean) and [transports numberings](lean/MathProofs/HasseJump/AnchorTransport.lean) along the bijection. The count is independent of the enumeration. Finite exits must go forward. This part needs no primality, positivity of item sizes or lower bound on padding.
* `58f6f9785` and `14c6ca5c2` give the [bounded prime scan](lean/MathProofs/HasseJump/AnchorPrimes.lean) and [query list](lean/MathProofs/HasseJump/AnchorBatch.lean). For every $D>0$, Bertrand's postulate in the pinned Mathlib gives a fresh prime with each doubling. Thus $k$ entries are available through $2^kD$, even for $D=1$. There is no prime supply hypothesis or companion import in this proof. [Fixed-base powering](lean/MathProofs/HasseJump/PowerTime.lean) is shared with the [DAG cost proof](lean/MathProofs/HasseJump/DagTime.lean). For unary $x=(k,D,K,T,\text{triples})$, the time and full output size for all $k$ tagged queries are polynomial in $|x|+2^k$.
* `2f2dfff76` and `cc39b0863` bound the [input code](lean/MathProofs/HasseJump/AnchorBatchSize.lean) by $D(3D+6)+4D+9$ when the sizes are positive and $k,K,T,\sum_e d_e\le D$. The [diameter-four promise](lean/MathProofs/HasseJump/AnchorFour.lean) adds no symbols. Each call has parameter $2K$. For an FPT counter under that promise, [Batch.answers_fpt](lean/MathProofs/HasseJump/AnchorReplies.lean) charges the full list of tagged answers with parameter $k+K$.
* `585c5c094`, `2f2dfff76`, `cc39b0863` and `864febe8a` connect the [four label constructors and five rules](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarOracle.lean) to the [companion network](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarClique.lean) and the [actual answer list](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarBatch.lean). For $k\ge2$ and $S=2(k+1)(n+1)^2$, the $k$ primes are at most $2^k S^{56}$. The lifted orders have fewer than $2^{k+1}S^{59}$ vertices, their optimum and $2(k^2+1)$ supplied deletions. The decoder and Chinese remainder lift give $k!$ times the clique count. The statement `recover_answers` includes exact division. These three proof files import the actual [PR #194 definitions](https://github.com/derekblair/math-proofs/tree/69bc78a14908875dd53dc451f8cad5d2f47aa4e8/lean/MathProofs/HasseStarForest) separately from the PR #196 library.
* `22e85eba2` and `331fc5ffa` add the two audits. `ff2ddd993`, `14c6ca5c2`, `4e0a88865` and `864febe8a` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-52-drafts), [proof map](lean/docs/hasse-jump.md#tranche-52-drafts) and [replay instructions](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-52-replays).

**Gap status.** No new verified closure. G2 still needs a machine construction of the input from a graph. The network currently uses `Fintype.equivFin`. Its input size bound alone gives no running time. The cost of the decoder, Chinese remainder reconstruction and final division also remains open. This leaves the full source hardness result open in Lean. G1 awaits the solver and output audit. Exact treewidth determination within the proposed time remains open. G3 and G5 remain closed. G4 still needs the thin Hitting Set premise derived from ETH in the formal model. The signed and clique-width algorithms await verification. Expression finding, the separate annotation automaton and arbitrary weights on the DAG route remain open.

### Tranche 52 checks

**No Lean invocation, build, installation or PDF render on xanthe.** A static import traversal from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 428 project modules, comprising 376 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth. All 14 changed Lean files under `lean/` are covered, including the audit. Starting also from [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) added the three joint proof files, their audit and 30 companion modules read from the pinned git object. No import cycles, `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations were found in these sources.

`AnchorBatchChecks` queues 85 statement checks and 85 axiom queries including all 42 public theorems of the 11 new library modules. Four examples cover the count and size, prime selection and the two FPT statements. An evaluation block checks repeated triples, the sink, the leaf owners and the inclusive prime scan. The three joint proofs queue 24 axiom queries covering all 20 public theorems. The joint audit checks the extra 33 imported modules declaration by declaration. **None of these Lean checks ran here.** The last completed library audit covers tranche 21.

**All 48 Python replays exited zero.** The 46 earlier scripts and the label test ran sequentially with default arguments under Python 3.14.4 using `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The prime batch script ran separately. Both new scripts were checked again, including the expanded reconstruction cases.

| Finite check | Observations |
|---|---|
| [Named items](research/reports/2026-11-29-hasse-jump-treewidth/jump_labels_replay.py) | 724 inputs including three empty carriers, 307 with repeated triples, 323 with negative padding and 438 with a zero size. All 3,507 item enumerations and 15,001 label bijections preserved generator edges and reflexive reachability. |
| Numberings | On at most six original vertices, 835 whole extension sets agreed under relabelling and 731 lifted optima and counts agreed with direct enumeration of the original numberings. |
| [Prime batches](research/reports/2026-11-29-hasse-jump-treewidth/jump_prime_batch_replay.py) | All 350 scans for $k=0,\ldots,6$ and $D=1,\ldots,50$ agreed with an independent sieve, including the right endpoint at $D=k=1$. All 345 input size checks passed, with maximum 5,465. Ten batch codes reached size 965. |
| Replies | Twelve counts on lifts through 16 vertices agreed with independent enumeration. Ten signed residue tests covered $-2,-1,0,1$. Two named unit items going to the sink at $K=T=1,D=4$ gave 12 and 240 extensions at primes five and seven. |
| Exact division | All 1,100 labelled simple graphs on zero through five vertices at each of $k=2,3,4$. In 3,300 reconstructions the lifted ordered count divided exactly by $k!$ to give the ordinary count. There were 1,821 nonzero counts and 1,328 ordered counts at least the first prime. This check starts at the decoded residues using primes above the graph size. It does not construct the companion network. |

These finite tests do not establish the proofs, time bounds or hardness. Static TeX checks found balanced braces and environments, 175 resolved references among 68 distinct labels and corresponding axiom queries for all 23 Lean mentions in the new subsection. The PDF remains the coordinator's 56-page tranche 42 render at `498db6e48144`.

| File | SHA-256 |
|---|---|
| [Named labels](research/reports/2026-11-29-hasse-jump-treewidth/jump_labels_replay.py) | `a3da99c0b342a5366d93842790dda4ff3db3255b66fdf2ad32cb4e39033dbdd4` |
| [Prime batches](research/reports/2026-11-29-hasse-jump-treewidth/jump_prime_batch_replay.py) | `bfffeed1ca32eeb0c3f44bb605ea20e4892f4006675db1835201cc83a5ef2690` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 52 | `23ba39b5a7d07af69913808c4fbda40864d93b3d2dc347dc3b59857e6c2c936a` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use Lean `-M49152`, one build per worktree and fresh logs. Record the source scan, `#print axioms` and `collectAxioms` outputs. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Run one fresh `lake build MathProofs.HasseJump` on the pushed head. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true` and replay with `leanchecker --fresh -v HasseJumpAudit`. Revisit the four earlier sites, dependent leaf positions, padding and the sink, power cost shared with the DAG code, prime supply and the promise and reply codes.
2. The companion head is `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Its `lean-toolchain` and `lake-manifest.json` match this branch. For the additional check use the #196 Lake environment with the matching #194 `MathProofs/HasseStarForest` objects available on the import path. Keep the current #196 objects first among project libraries. Use a fresh absolute scratch directory on `LEAN_PATH` for the joint objects. From the [research directory](research/reports/2026-11-29-hasse-jump-treewidth), check `JumpStarOracle`, `JumpStarClique`, `JumpStarBatch`, then `JumpStarAudit` in that order with `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/$mod.olean" "$mod.lean"` for each module. Replay with `leanchecker --fresh -v JumpStarAudit`. Record this result separately. The main audit alone cannot certify these imports.
3. Render and inspect the tranche 52 TeX, then refresh the PDF and digests.

## Tranche 53

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The xanthe worktree was clean at `71ce5a4e526eb18e1717ebc9fa5c1f5e767706a4`. Fetching `origin research/hasse-jump-treewidth` and running `git merge --ff-only FETCH_HEAD` confirmed that head before edits. Checkpoints went to the existing draft PR #196.

### Reinspection before tranche 53

I inspected the [four previously reported sites](#reinspection-before-tranche-50) first. In [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean), `output_eq` specializes the tail induction hypothesis and splits on the wire bit. In [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean), `relation_square` rewrites both indices before the stride, `forced_true` uses `Fin.ext` and `congrArg Fin.val` for uniqueness and `offset` requires lawful Boolean equality. Both files are unchanged. No fresh bakkie diagnostics were supplied. These repairs still need a build.

### G2 · Proposed machine bounds from the graph through exact division

* `b716b720c` and `3fcb35ddc` add [BitPT](lean/MathProofs/HasseJump/BitTime.lean) and [fold bounds](lean/MathProofs/HasseJump/BitFolds.lean) under the unchanged PR #191 laws. Time and output bit length are polynomial in ordinary code size. A prefix argument controls the operands of every addition and multiplication, including products with a final zero. Exponents and factorial indices may vary in unary.
* `e6430aa3f` and `e059b4c24` give the [arithmetic algorithm](lean/MathProofs/HasseJump/AnchorArithmetic.lean), [Chinese remainder sum](lean/MathProofs/HasseJump/AnchorRemainders.lean) and [prime-field decoder](lean/MathProofs/HasseJump/AnchorDecoder.lean). `Arithmetic.reconstruct_time` is unconditional on the unary sizes and reports. Correctness uses distinct prime tags and the unit hypothesis. For $P=\prod_p p$, the coefficient $(P/p)^{p-1}$ is one at $p$ and zero at the other tags. The empty list gives zero and the inverse power covers $p=2$.
* `6b6a85977` shares the [batch cost proof](lean/MathProofs/HasseJump/AnchorReplies.lean) between full and [reduced reports](lean/MathProofs/HasseJump/AnchorReports.lean). On $N$ vertices the count uses at most $N^2+1$ bits. Keep only $(p,N/2,A_p\bmod p)$ after each call. [Batch.solve_time](lean/MathProofs/HasseJump/AnchorRecovery.lean) charges all work and bounds output bit length by polynomials in $\lvert x\rvert+2^k+f(2K)$ given the promised counter of cost $f(a)(N+1)^e$. `solve_fpt` uses $k+K$. These cost statements need no network validity proof.
* `73463dfe6` connects each [serialized packet](lean/MathProofs/HasseJump/AnchorPacket.lean) to [reconstruction on the named network](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarRecovery.lean). `read_one` matches the decoder at one tag. For $k>0$ and $U\ge1$, `read_join` recovers the multicoloured count for every enumeration. This step uses the [companion objects](https://github.com/derekblair/math-proofs/tree/69bc78a14908875dd53dc451f8cad5d2f47aa4e8/lean/MathProofs/HasseStarForest) in the separate joint check.
* `42b0a840c` and `f8a3dacc8` choose [vertex codes and injector order](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarGraph.lean), [read the two filtered products](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarLists.lean) and identify the [six name families](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarNames.lean) with the [emitted triples](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarEmit.lean). The matrix supplies both orientations when either entry is true, excluding loops. The network uses $x+1$ as the vertex code and increasing colour pairs in product order. Its parameter uses $K=k^2+1$ for $k\ge2$.
* `c684090a1` drafts [polynomial time and size for the whole packet](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCost.lean) from the matrix and [JumpStar.Matrix.clique_fpt](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarReduction.lean). The sole algorithmic premise is an FPT exact minimum-jump counter on `fours`. For $k\ge2$ there are $k$ calls, each of deletion length $2(k^2+1)$. The output counts ordinary cliques after division by $k!$. The small answers are one and the vertex count. Size is the vertex count and $k$ is the only parameter, even when charging both branches.
* `b40a4cb26` derives the [decision consequence](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarDecision.lean) in the W[1] model of PR #191. The test for a positive count costs at most $4(n+k+1)^2$. The proposed `w1_of_four` applies the existing `w1Hard_clique` reduction. The diameter-five variant `w1_of_five` forgets the stronger promise without changing the code. `w1_tree` specializes the diameter-four result to the tree machine.
* `332e1fafc` and `49fa12929` supply the finite checks. `0a959a60a`, `5352801ea` and `b40a4cb26` update the audit coverage and make the vertex instances and reply costs explicit. `597ceea7f`, `49fa12929` and `2bed00bfb` update the [paper](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-53-drafts), [proof map](lean/docs/hasse-jump.md#tranche-53-drafts) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-53-replays).

**Gap status.** No new verified closure. G2 has proposed machine proofs for both outstanding costs. The conditional counting and decision implications await the joint audit. Formal #W[1] completeness of counting cliques and any separation of classes are outside these statements. G1 awaits verification of the solver and decomposition output. Exact width determination within the proposed time remains open. G3 and G5 remain closed. G4 still needs the thin Hitting Set premise derived from ETH in the formal model. The signed and clique-width algorithms await verification. Expression finding, a separate annotation automaton and arbitrary weights on the DAG route remain open.

### Tranche 53 checks

**No Lean invocation, build, installation or PDF render on xanthe.** The static import walk from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 436 project modules, comprising 384 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth. Adding [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) reached 11 joint proofs and 30 companion modules from the pinned git object, giving 479 sources including the two audits. All 20 changed Lean files are covered and have balanced delimiters. No import cycle, `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declaration was found in those sources.

`AnchorArithmeticChecks` queues 52 statement checks and 52 axiom queries, three examples and boundary evaluations. The examples cover unconditional reconstruction time, conditional batch FPT and Chinese remainder correctness. The 101 explicit joint axiom queries cover all public declarations of the 11 proof files, including 57 theorems. The joint audit also queues the graph implication and a numerical check of the empty graph at $k=2$, pair order and matrix interpretation. Both declaration sweeps include private and generated declarations. **These checks have not run.** The last completed library audit covers tranche 21.

**All 50 Python replays exited zero.** The 48 earlier scripts ran sequentially with default arguments under Python 3.14.4 using `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The two new scripts ran separately and the arithmetic check ran again after adding the decision test.

| Finite check | Observations |
|---|---|
| [Matrix emitter](research/reports/2026-11-29-hasse-jump-treewidth/jump_network_replay.py) | 42 complete packets including 17 asymmetric matrices and 27 with loops. The largest list has 74,551 entries. The six family totals are 42 source, 102 edge, 1,327,516 carry, 151 left, 151 right and 184 selector rows. All matched the independently constructed multisets. |
| Selected items | All 20,592 ordered clique choices of size at least two across all simple labelled graphs through five vertices balanced at every internal anchor. This pass generates just the selected items. |
| [Arithmetic](research/reports/2026-11-29-hasse-jump-treewidth/jump_arithmetic_replay.py) | 6,742 Chinese remainder checks across all subsets and permutations of 2, 3, 5 and 7. There were 69,857 fold steps with a peak of 1,201 bits. The decoder reached 115,257 bits. |
| Direct counts | 25 labelled lifts on at most 16 vertices, including one at prime two and four with duplicate triples. Independent extension counts, optimum counts and both decoded signs agreed. |
| Synthetic replies | 3,300 cases for $k=2,3,4$ on 1,100 simple graphs through five vertices. In 150 cases the ordered count reached or exceeded the first surrogate prime. These tests use artificial representatives and small surrogate primes starting from ordered counts. They do not execute the large graph-generated queries. |
| Decision | 2,200 small-branch checks at $k=0,1$. All 5,500 counts for $0\le k\le4$ agreed in positivity with the tuple witness test and satisfied the comparison cost bound. |

The replays give finite evidence only. The TeX source has balanced braces and environments, 180 resolved references among 71 distinct labels and axiom queries for all 33 Lean mentions in the new subsection. The unchanged PDF remains the coordinator's 56-page tranche 42 render.

| File | SHA-256 |
|---|---|
| [Network](research/reports/2026-11-29-hasse-jump-treewidth/jump_network_replay.py) | `e97366a1524cac2e404e7462ba2e5609ba95d810e2f4dfa4cb213ff71b9864de` |
| [Arithmetic](research/reports/2026-11-29-hasse-jump-treewidth/jump_arithmetic_replay.py) | `571bfbc687b7eb27c348857f532aa7dcb0d4da1729c661178b2e95929d27ca37` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 53 | `d7206a2e83c5e210515a594e3248f4b08cdecd251c18573c65760883d25dab55` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** The pinned Lean version is 4.35.0 and Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use Lean `-M49152`, one fresh build per worktree and fresh logs. Record the source scan, `#print axioms` and `collectAxioms` results. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Run one fresh `lake build MathProofs.HasseJump` on the pushed head. Check `HasseJumpAudit` with `--trust=0 -DwarningAsError=true` and replay with `leanchecker --fresh -v HasseJumpAudit`. Check the four earlier sites, fold accumulators, prime-field casts, immediate remainder and batch cost composition.
2. The pinned PR #194 commit is `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Its toolchain and manifest match. Use the #196 Lake environment with #196 project objects first and the matching #194 `MathProofs/HasseStarForest` objects available. Put the joint objects in a fresh absolute scratch directory on `LEAN_PATH`. From the [research directory](research/reports/2026-11-29-hasse-jump-treewidth) check the modules in the order below using `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/$mod.olean" "$mod.lean"` for each. Replay with `leanchecker --fresh -v JumpStarAudit`. Record the joint result separately. Check enumeration order, dependent item types, the packet threshold, both small branches and the decision comparison.
3. Render and inspect the tranche 53 TeX, including the six-row table and the radix display. Refresh the PDF and digests after rendering.

```text
JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
JumpStarReduction JumpStarDecision JumpStarAudit
```

## Tranche 54

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** On xanthe the worktree was clean at `a4f3ff3c2b3469735fae44fc4492e6807c21a230`. Fetching `origin research/hasse-jump-treewidth` and running `git merge --ff-only FETCH_HEAD` confirmed the same head before edits. Checkpoints went to the existing draft PR #196.

### Reinspection before tranche 54

The [four previously reported sites](#reinspection-before-tranche-50) were inspected first. In [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean), `output_eq` specializes the induction hypothesis on the tail before the wire-bit split. In [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean), `relation_square` rewrites the indexed reads before the stride, `forced_true` uses `Fin.ext` and `congrArg Fin.val` for uniqueness, and `offset` assumes lawful Boolean equality. Both files are unchanged from the fetched head. No new bakkie diagnostics were supplied. Inspection cannot certify those repairs.

### G2 · Polynomial work outside the oracle

* `4e149be4f` replaces the exponential search budget in the [implementation](lean/MathProofs/HasseJump/AnchorWindowCost.lean) of the same batch function. For $b=D+24k$, $m=D+20k$ and $L=(32(b+1))^4$, the [prime bound](lean/MathProofs/HasseJump/AnchorWindow.lean) uses $L^k\le 2^{24k}(m+1)^{4k}\le 2^b b!$. If fewer than $k$ primes lie in $(D,L]$, their product is small enough for `HasseTreedepth.exists_prime_not_dvd` to supply a prime in that interval missing from the product. The first $k$ tags agree with the doubling scan for positive $D$. At $D=0$ the emitter keeps the original dummy tags. `Batch.pts_requests` bounds time and total query code size in the ordinary unary input size. The literal doubling scan retains its previous cost.
* `357461cf8` separates the [immediate remainder](lean/MathProofs/HasseJump/AnchorReports.lean) from computing the reply. The [transcript machine](lean/MathProofs/HasseJump/AnchorTranscript.lean) receives the original input and the questions paired with their exact answers. The $N^2+1$ bit bound on each answer suffices for a polynomial cost on genuine transcripts. Only reduced reports need a polynomial unary size bound.
* `499a945f2` gives [Matrix.countReduction](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTranscript.lean). The sum of generation time, total query code size and recovery time on correct answers is polynomial in $n+k+1$. There is no oracle time premise. The output is the ordinary clique count. For $k=0,1$ the exact procedure asks nothing and returns one or $n$, respectively.
* `1d3edb241` carries the polynomial implementation through [Batch.gather](lean/MathProofs/HasseJump/AnchorReplies.lean), [Batch.solve_time](lean/MathProofs/HasseJump/AnchorRecovery.lean) and [Matrix.clique_fpt](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarReduction.lean). Under the counter hypothesis $f(a)(N+1)^e$, the batch time is polynomial in $\lvert x\rvert+f(2K)+1$. `answers_by_anchors` and `solve_by_anchors` use $K$ alone as parameter, even on arbitrary unary batches. The earlier $k+K$ conclusions remain available. Network validity enters when identifying the quotient.

### G2 · A decision reduction asking one bit per query

* `0332e08f3` defines [divFour](lean/MathProofs/HasseJump/AnchorDivisibility.lean). A unary prime $p$ accompanies a promised height-two instance with the optimum, known private pairs and a deletion list leaving forest components of diameter at most four. Ask whether $p$ divides the number of optima. Size is $N+p$. Only the deletion length is a parameter. [Testing divisibility](lean/MathProofs/HasseJump/AnchorDivCost.lean) given an exact counter costs an additional $O((N+p+1)^4)$.
* `d3cb65739` uses [the companion residue formula](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarDivisor.lean) to cancel nonzero factors. For $k\ge2$ all $k$ answers are affirmative exactly when the ordered clique count vanishes, since the distinct primes have product greater than $n^k$. [Matrix.tests](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTests.lean) asks about the empty lift at prime two on the accepting small branches and asks nothing on the rejecting one. [Matrix.primeReduction](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTruthTable.lean) uses the PR #191 truth-table reduction type and its linear combiner. The reduction has no counter premise. The implication for W[1] assumes an FPT algorithm for this variable-prime problem or an FPT exact counter. There is no claim for any fixed prime.
* `5ef1dc761` gives [Matrix.tests_jobs and Matrix.test_bounds](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarShared.lean). For $k\ge2$ erasing primality proofs gives the counting list in the same order. Each test has $2(k^2+1)$ deletions, $D<p\le L$ and $N<2(k^2+2)p$.
* `686208715`, `6fd3c75f5` and `1159b9eb5` supply and extend the [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/jump_truth_table_replay.py). The middle checkpoint also matches the list product notation of the cost rules and queues the PR #191 prime lemma. `fb26139c8`, `b65203d67` and `1159b9eb5` update the [TeX](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-54-drafts), [proof map](lean/docs/hasse-jump.md#tranche-54-drafts) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-54-replays).

**Gap status.** No new verified closure. G1 awaits checks of the solver and decomposition output. Exact width determination in the proposed time remains open. G2 awaits both audits, including its joint dependency on PR #194. No class separation or formal #W[1] completeness theorem for counting cliques is asserted. G3 and G5 remain closed. G4 needs verification of the signed and clique-width algorithms, a formal derivation of the thin Hitting Set premise from ETH, expression finding, a separate annotation automaton and arbitrary weights for the DAG route.

### Tranche 54 checks

**No Lean invocation, build, installation or PDF render on xanthe.** The static import walk from [HasseJumpAudit](lean/HasseJumpAudit.lean) found 441 project modules, comprising 389 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth. Adding [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) reached 16 joint proofs and 30 companion modules from the pinned git object, giving 489 sources including the two audits. The walk found no cycles. All 19 changed Lean files are covered and have balanced delimiters. No `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declaration was found in these sources.

The three new library sections queue 37 statement checks, 37 axiom queries, seven examples and an evaluation of both window branches and the Boolean combiner. The 127 explicit joint axiom queries cover all public declarations of the 16 proof files, including 78 theorems. Both audit sweeps include private and generated declarations. **These Lean checks have not run.** The last completed library audit covers tranche 21.

**All 51 Python replays exited zero.** The 50 earlier scripts ran sequentially with default arguments under Python 3.14.4 using `python3 -B` from the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The new script ran separately and passed again after extending the direct comparisons and vertex bounds.

| Check | Observations |
|---|---|
| Prime prefixes | 1,818 windows, including 18 at threshold zero. The quartic endpoint is smaller in 300 positive-threshold cases and the doubling endpoint in 1,500. The script stops after the required prefix. |
| Small source orders | 44 exact extension counts agreed with signed subset sums on divisibility, four divisible and 40 nondivisible. In 25 cases a separate enumeration of extensions and a count of optimal lifted orders on at most 16 vertices also agreed. |
| Graph with zero vertices, $k=2$ | $D=491$. Primes 499 and 503 gave lifts of 5,170 and 5,210 vertices and exact replies of 25,505 and 25,731 bits. |
| Graph with zero vertices, $k=3$ | $D=3858$. Primes 3,863, 3,877 and 3,881 gave lifts of 77,860, 78,140 and 78,220 vertices and exact replies of 537,246, 539,382 and 539,992 bits. |
| Synthetic tests | For all 1,100 labelled simple graphs through five vertices, the 3,300 cases at $k=2,3,4$ used ordered counts, smaller surrogate primes and all nonzero scales. In 120 cases the first bit alone would miss a clique. The 2,200 small branches also agreed with the independent witness test. |

The five graph-generated replies use the actual emitted rows and primes. A recurrence on subsets of anchors and item roots counts the labelled source extensions independently of the residue formula. It uses the lift correspondence for the optimum counts and avoids constructing the large matrices. All five counts were positive and divisible by their tags. Both reconstructed quotients were zero. The synthetic cases give no direct evidence about large nonempty graph-generated queries. These are finite checks only.

The TeX has balanced braces and environments, 191 resolved references among 76 distinct labels and axiom queries for all 38 Lean mentions in the new subsection. The PDF remains the coordinator's 56-page tranche 42 render.

| File | SHA-256 |
|---|---|
| [Prime and transcript replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_truth_table_replay.py) | `83c7332893367a0afa572b6ac353f24a9bd0299c0b3a77ae6ed82018cb3e8c98` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 54 | `7b7d282cccbfb13df4a9464b924a1c7cb4ed7d859c124ac257889400c859d756` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with Lean `-M49152`. Use one fresh build per worktree and keep fresh logs. Record the source scan, `#print axioms` and `collectAxioms` results. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Run one fresh `lake build MathProofs.HasseJump` on the pushed head with the memory setting above. Check `HasseJumpAudit` with `lean -M49152 --trust=0 -DwarningAsError=true` and replay with `leanchecker --fresh -v HasseJumpAudit`. Recheck the four earlier sites, the factorial inequality, filtered prefixes, erasure, the changed batch allowance and the time charged for paired replies.
2. The companion commit is `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Its toolchain and manifest match this head. Use the #196 Lake environment with current #196 project objects first and matching #194 `MathProofs/HasseStarForest` objects available. Use a fresh absolute scratch directory on `LEAN_PATH` for the joint objects. From the [research directory](research/reports/2026-11-29-hasse-jump-treewidth), check the modules in the order below using `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/$mod.olean" "$mod.lean"` for each. Replay with `leanchecker --fresh -v JumpStarAudit`. Record the joint result separately. Pay particular attention to the two enumerations, unit cancellation, the decision branches, the two reduction runs and the shared query sizes.
3. Render and inspect the tranche 54 TeX, including the new prime window, anchor parameter and shared query bound. Refresh the PDF and digests after rendering.

```text
JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
JumpStarTruthTable JumpStarTranscript JumpStarShared JumpStarAudit
```

## Tranche 55

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** The worktree on xanthe was clean at `43e6dd5c3990d9d90e5a2deb9e0dfefdd6d482dc`. Fetch and fast-forward pull from `origin research/hasse-jump-treewidth` confirmed that head before editing. Checkpoints went to the existing draft PR #196.

### Reinspection before tranche 55

No new bakkie diagnostics were supplied. The [four earlier repairs](#reinspection-before-tranche-50) are still present. In [CountOutput](lean/MathProofs/HasseJump/CountOutput.lean), `output_eq` specializes the tail hypothesis before splitting on the bit. In [SlotCorrect](lean/MathProofs/HasseJump/SlotCorrect.lean), `relation_square` rewrites the indexed reads before the stride, `forced_true` uses `Fin.ext` and `congrArg Fin.val`, and `offset` requires lawful Boolean equality. Neither file changed in this tranche. This was a source inspection only.

### G2 counting source and oracle reduction

The obstacle to counting with the existing wide decision graph is multiplicity. With one variable, no clauses and weight one, the graph allows four choices for the unused endpoints of the slot certificate and two choices for the unused value of each gap certificate. There is one satisfying set and there are sixteen cliques. The new graph leaves the vertex numbering intact and removes every edge incident to a certificate with a nonzero unused digit. A mandatory selector enforces this even when the weight is zero.

| Checkpoints | Proposed result |
|---|---|
| `1d5e8dab2`, `c427c4dc7` | [CountingClass](lean/MathProofs/HasseJump/CountingClass.lean) uses count-preserving FPT maps to a signed CNF problem of fixed positive width. The weight is the only parameter. [CliqueClauses](lean/MathProofs/HasseJump/CliqueClauses.lean) forbids selecting both ends of a nonedge by two negative literals. It preserves the actual subsets. |
| `cb7b873ee`, `e615ca1ba` | [ClauseDigits](lean/MathProofs/HasseJump/ClauseDigits.lean) proves uniqueness of the padded digits. [ClauseModels](lean/MathProofs/HasseJump/ClauseModels.lean) puts witnesses for a false clause into one word of slot and gap indices. [ClauseGraph](lean/MathProofs/HasseJump/ClauseGraph.lean) and [ClauseBijection](lean/MathProofs/HasseJump/ClauseBijection.lean) match increasing true-variable lists with full unordered cliques. |
| `9e95ef7c3` | [ClauseMatrix](lean/MathProofs/HasseJump/ClauseMatrix.lean) charges both padding checks during matrix emission. [ClauseReduction](lean/MathProofs/HasseJump/ClauseReduction.lean) transports the count through numbering and combines both directions in `cliques_complete`. |
| `1d03222e0`, `d04d32890` | [CountingOracle](lean/MathProofs/HasseJump/CountingOracle.lean) pays twice for the source map, once in each run. [JumpStarCounting](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) composes with PR #194. [JumpStarFormula](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarFormula.lean) specializes the parameters and cost directly to formulas. |
| `3f4116820`, `a92536ed0`, `c18dc5cf6` | Finite replay, audit coverage and explicit witnesses, indices and cost expressions for the proofs. |
| `7f8d8db24`, `b268e4897` | [Paper](preprints/hasse-jump-treewidth/paper.tex), [preprint notes](preprints/hasse-jump-treewidth/README.md#tranche-55-drafts), [proof map](lean/docs/hasse-jump.md#tranche-55-drafts) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-55-replays). |

For fixed width $d$ and weight $k$, the formula construction has exactly $r=k+1+(2k+1)^d$ questions. Each comes with a list of $2(r^2+1)$ deletions to a forest of component diameter at most four. Preparation, total question size and recovery on genuine answers have a polynomial bound in the code size. For a general class member, `Matrix.sharp_hard` gives parameter bounds and FPT overhead without a counter hypothesis. Only `sharp_of_four` and `sharp_of_five` assume an FPT exact counter for their respective class-wide algorithmic conclusions.

**Scope and gaps.** The class follows the bounded-clause convention in [Flum and Grohe, Definition 13](https://people.csail.mit.edu/rrw/presentations/counting-k-paths.pdf#page=10) with the numerical majorants of PR #191. The model has no separate computability field for these majorants. No equivalence with every machine convention, membership of the jump problem or class separation is claimed. G2 awaits both audits. G1 needs verification of the solver and decomposition output, and exact width in the stated time remains open. G4 still needs verification of the signed and clique-width algorithms, the implication from ETH to the thin Hitting Set premise, expression finding, the separate annotation automaton and arbitrary weights for the DAG route. G3 and G5 remain closed. No new verified closure.

### Tranche 55 checks

**No Lean invocation, build, installation or PDF render on xanthe.** A static import walk from [HasseJumpAudit](lean/HasseJumpAudit.lean) found 450 project modules, comprising 398 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth. Adding [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) reached 18 joint proofs and 30 HasseStarForest sources read from the pinned companion commit. This gives 500 sources including both audit roots. All 14 changed Lean files were covered and had balanced delimiters. The scan found no cycles, `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations.

The nine library modules add 93 named declarations with corresponding statement and axiom queries. The audit also queues three examples and a matrix evaluation covering weight zero, empty clauses and padding. Joint checks include 140 explicit axiom queries across the 18 proof modules, covering 85 theorems, and two new examples. Both sweeps visit private and generated declarations. **All Lean checks are pending.** The last completed library audit covers tranche 21.

**All 52 Python replays exited zero.** The 51 earlier scripts ran sequentially with their default arguments via `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new Python replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_clause_replay.py) ran separately with assertions enabled. Both runs used Python 3.14.4. It checks multiplicity per true set and separately counts cliques in small full graphs without using the level structure.

| Finite test | Result |
|---|---|
| Widths one and two, zero to two variables, up to two clauses, weights zero through $n+1$ | 1,246 cases, 496 with solutions, 542 satisfying sets. All multiplicities matched. |
| Full graphs | 198 padded and 86 unpadded controls agreed. With one variable and no clauses the raw counts at weights zero and one were 2 and 16. Both padded counts were 1. |
| Width three | 144 signed triple, tautology and weight combinations agreed. |
| Reverse map | All 66,067 Boolean square matrices through order four, including loops and asymmetries, agreed on 395,848 matrix and weight pairs. |

These comparisons test the counting source. They do not evaluate the large minimum-jump instances generated from those formulas. Static TeX checks found balanced braces and environments, 196 resolved references among 79 distinct labels and matching axiom query names for all 34 Lean mentions in the new subsection. The PDF remains at tranche 42.

| File | SHA-256 |
|---|---|
| [Counting replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_clause_replay.py) | `84ff2b28ff5f3091d2c282550dd19d9ce71a6ed2890149d284fe14a55b0bcc77` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 55 | `4d6b4c2473131da79666f9686237ac668fa3af8a9f8d7a065dbe4d72467f2921` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and Lean `-M49152`. Keep fresh logs, one build per worktree and distinct results for the two audits. Record the source scan, explicit `#print axioms` and both `collectAxioms` sweeps. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. On the pushed head, run one fresh `lake build MathProofs.HasseJump` with the memory setting above. In the Lake environment use a fresh absolute scratch directory on `LEAN_PATH`. Check `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and replay `leanchecker --fresh -v HasseJumpAudit`. Recheck the four earlier sites and the [outstanding tranche 54 checks](#tranche-54-checks). Inspect the digit proof at base one, the selector at zero weight, the two bijections, both matrix maps and the cost of precomposition.
2. Use #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Its toolchain and manifest match this head. Use the #196 Lake environment with the current #196 objects first and matching #194 `MathProofs/HasseStarForest` objects available. Put a fresh absolute scratch directory on `LEAN_PATH` for the joint objects. From the [research directory](research/reports/2026-11-29-hasse-jump-treewidth), check each module in the order below with `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/$mod.olean" "$mod.lean"`. Replay `leanchecker --fresh -v JumpStarAudit`. Inspect the swap of the input fields, the two size conventions, the formula parameters and the recovery time on genuine replies.
3. Render and inspect the tranche 55 TeX, especially the new subsection labelled `sec:clause-count`, its example and the bounds in the displayed formulas. Refresh the PDF and digests.

```text
JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
JumpStarTruthTable JumpStarTranscript JumpStarShared
JumpStarCounting JumpStarFormula JumpStarAudit
```

## Tranche 56

**27 December 2026 UTC · PARTIAL and UNVERIFIED.** This entry reconstructs the handoff from the pushed head `3acf7a1ee5480983df895462930bc6e346ef43f7`, the predecessor's recorded results and the coordinator's failure report. The [fourteen modules](lean/docs/hasse-jump.md#tranche-56-drafts) and [TeX](preprints/hasse-jump-treewidth/README.md#tranche-56-drafts) were already present. No part of this reduction was redone in tranche 57.

In the same cost model, `ThreeSAT.lower` takes ETH for legal Boolean 3-SAT inputs and transfers it through a batch of thin Hitting Set queries. Requiring every column to occur forces a permutation. The outer enumeration then needs only multisets of block values. Three synchronized copies allow a clause to refer to the same block in several positions. Both the enumeration overhead and a putative sublinear exponent for the target are charged in the source variable count. The proposed conclusions include both jump outputs, the supplied path variants and supplied linear expressions. These lower bounds are conditional.

### Tranche 56 checks

The predecessor reported 53 Python replays passing and a static walk of 514 sources with no markers. The [finite source replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-56-replays) compared 210,750 formulas to direct evaluation after grouping cut words. It did not enumerate every hitting word on the full grids.

**Bakkie failed.** The coordinator reported `verify-20261227a`, Lean `-M49152`, exit 1 and 18 errors at `3acf7a1ee548`. The supplied list identifies 17 different file and line locations in 13 modules. The full diagnostic log was unavailable in the editing worktree, so the mapping between the 18 messages and these 17 locations is unresolved. No successful build or new verified closure is recorded. The tranche 56 TeX digest was `7d6d1631497e0f596d28473a9a2bda3f9ee9b87e4d6c47a6f9016ac53b1ebbf9`. Its PDF remained at tranche 42.

## Tranche 57

**27–28 December 2026 UTC · PARTIAL and UNVERIFIED.** The worktree was clean on xanthe at `3acf7a1ee5480983df895462930bc6e346ef43f7`. There was no configured remote. A command-scoped `origin` for `https://github.com/derekblair/math-proofs.git` fetched `research/hasse-jump-treewidth` and the fast-forward check confirmed the same head. Checkpoints went to that branch of draft PR #196.

### Repairs before new modules

All locations below refer to the failing head. The first four checkpoints precede any new module. Their changes are proof attempts by inspection. A fresh build must determine which diagnostics clear and which downstream targets still fail.

| Checkpoint | Reported locations | Source change |
|---|---|---|
| `5a8921f42` | BitFolds 47, LinearTapeCost 45, OrientPalette 29 | Simplify mapped length against the environment bound. Read Boolean totality as a disjunction at both uses. Split pair equality before finite extensionality. |
| `57a2ae5a1` | CountingClass 42, AnchorPrimes 61, PairFeedback 67 | Transport positivity along the count equality. Project the prime index in the original finite type. Transport each feedback inequality through the relabelling equality. |
| `57a2ae5a1` | AnchorStars 44 and 46 | Split on the full private-predecessor condition and use its dependent branches explicitly. |
| `d10052b6f` | PowerTime 23 and 31, BagOutputSize 77 | Apply addition and successor monotonicity to the input and output charges. Bound the tape before combining the two numerals and pair nodes. |
| `d10052b6f` | ThinInputData 41, PathBags 76 | Identify the finite index under the mapped lookup. Rewrite the two endpoints before simplifying membership. |
| `d6b36453e` | CountIndex 39, SlotCorrect 46, 91 and 109 | Expose the Cartesian product for the row-major length. Unpack the column claim and prove the decoder on a general enumeration before specializing it to finite indices. |

The fourth checkpoint reuses `CountProgram.pairs_length` in CountTemplate, CountTemplateSize and CountWindowSize. AnchorFiber and AnchorLabels separate extraction of the natural value from equality in a different finite type. The public decoder statements and the size allowances are unchanged.

### G4 finite verification of an annotated expression

The [ten-module proof map](lean/docs/hasse-jump.md#tranche-57-drafts) gives the interfaces. The two relations are the original presentation and the proposed selection. The [new paper subsection](preprints/hasse-jump-treewidth/paper.tex) is labelled `sec:annotation-verifier`.

| Checkpoints | Proposed result |
|---|---|
| `c6a0eff24`, `7ece46648` | Closed-set reachability and the return-path criterion. Base tests for occupied and repeated colours and both relations. The set of all possible next marks composes by disjoint union and palette updates. |
| `20de30753`, `229514fcf` | Three singleton markers and one cut read the cover, degree and reachability tests. A guarded union checks endpoints before pairing and capacity after consumption. The finite replay includes shortcuts and competing flags. |
| `be92994e8`, `cc979cf95`, `c9deedefe` | The run on anonymous leaf positions carries a validity bit. `Script.pass_realized` identifies acceptance with local legality, root closure and a single dense position map realizing the selection. It needs no separate order, acyclicity promise or Boolean selection input. |
| `01f2aab05`, `c9deedefe`, `f30785675` | Updated TeX, preprint notes, library map and replay coverage. The displayed numerical bound on the number of reports is written only. |

| Gap | Status after tranche 57 |
|---|---|
| G1 | Open. The automatic solver, costs and explicit decomposition output await verification. Exact width determination in the proposed time remains open. |
| G2 | Open. Both the library and the joint proof with pinned PR #194 require verification. |
| G3 | Previously closed. The counting implication for Hasse treewidth is unchanged. |
| G4 | Partial. The conditional ETH transfer and the verifier join the unverified drafts. The latter uses propositions and classical choices. Effective transition tables, a bijection to the earlier named annotation words and a costed count in that order remain open, as do expression finding and fast general weight queries. |
| G5 | Previously closed. Height-two hardness, the known optimum and the forced optimal bump set are unchanged. |

### Tranche 57 checks

**No Lean invocation, build, installation or PDF render on xanthe.** A static import walk reached 474 project modules from [HasseJumpAudit](lean/HasseJumpAudit.lean), comprising 422 HasseJump including its umbrella, 43 HasseTreedepth and nine URMTreewidth. [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) adds 18 joint proof files and 30 companion sources from PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Including both audit roots gives 524 sources. The companion manifest and toolchain match. The walk covered all 30 changed Lean files and found no import cycles. Delimiters balanced in those files. The source scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declaration.

The library audit queues 103 statement checks and 103 explicit axiom queries for the new verifier declarations, four examples, and separate statement and axiom queries for `CountProgram.pairs_length`. Both audits still sweep private and generated declarations. **No Lean check ran on this increment.** The most recent completed library audit is tranche 21.

**All 54 Python replays exited zero on xanthe.** The 53 earlier scripts ran sequentially with default arguments and assertions enabled under Python 3.14.4 using `python3 -B` from the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new verifier replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_cuts_replay.py) ran separately with the same options and passed again after adding the port tests.

| Comparison | Observations |
|---|---|
| Closed sets versus enumeration of linear extensions | 1,100 forward DAGs through five vertices, all 59,810 selections among their input arcs and 10,262 realizable selections. |
| Four layers alone | 62 decorated cases through three vertices and eight probes. The complete bipartite matching obstruction fails. The selected chain with an extra transitive arc passes. |
| Union and palette updates | 513 unions and 15,360 updates at depth two. At depth four, 33 unions and 540 updates on at most two vertices. |
| Port operations | 832 splices with exact state agreement. Unsupported entries rejected 534 cases, then 59 exceeded capacity. Of 239 remaining cases, 227 needed the check after consumption and 54 had no residual flags. |

The first row tests a direct cut calculation. Only the smaller cases exercise the nested states. Passing local port checks alone is insufficient for root acceptance. These finite tests supply no machine running time or Lean verification.

Static TeX checks found balanced braces and environments and 203 resolved references among 84 distinct labels. All 22 declaration mentions in the new subsection have axiom queries in the audit. The current source still needs rendering.

| File | SHA-256 |
|---|---|
| [Verifier replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_cuts_replay.py) | `29cc7378790872c0706a06cf018d15abfabc955f096f6fe4d588c7ae8aeeb00e` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 57 | `747c73eb3c89b9f530487f3bb42b4118bc7c3a43d1f26fae41f7dad3c6df256a` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean `-M49152`, one fresh build per worktree and separate logs for the two audits. Repeat the source checks. Record the explicit `#print axioms` outputs and the `collectAxioms` sweeps. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once on the pushed head. Compare to all diagnostics in the original `verify-20261227a` log, including any repeated or unlisted site. In the Lake environment with a fresh absolute scratch directory on `LEAN_PATH`, check `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and replay `leanchecker --fresh -v HasseJumpAudit`. Inspect the finite-instance arguments, slot decoder, grouped SAT reduction, marked-set operations, state finiteness, port guards and the cyclic and acyclic branches of the realization proof.
2. Follow the [joint procedure and module order from tranche 55](#tranche-55-checks) against the pin above with current #196 objects first. Use fresh joint scratch objects, `lean -M49152 --trust=0 -DwarningAsError=true` and `leanchecker --fresh -v JumpStarAudit`. Record the result separately, including the outstanding #194 checks.
3. [Render the TeX](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) and inspect the two new subsections since tranche 55, including the shortcut example, report bound and the two sublinear exponents. Refresh PDF and digests together.

## Tranche 58

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The lane on xanthe already had a clean worktree at `d11e4691e506903fc839339eeeb2da0a86ca971a`. The checkout had no configured remote. With a command-scoped `origin` for `https://github.com/derekblair/math-proofs.git`, fetching `research/hasse-jump-treewidth` returned exactly that commit. The fast-forward check was already up to date. No reset was necessary. The draft branch received the checkpoints below. No previous repair was reverted.

### G4 counting in annotation order

The [proof map](lean/docs/hasse-jump.md#tranche-58-drafts) covers 18 new modules. The [paper source](preprints/hasse-jump-treewidth/paper.tex) adds the subsection labelled `sec:annotation-count`. The assumptions are a valid directed term presenting a DAG on the named vertices and a list covering its palette. The theorem uses the reachability order in the specification. The query reads the term, palette list, chronological prefix and requested size.

| Checkpoints | Proposed result |
|---|---|
| `24a29be03`, `9862b0bd9`, `0828f4c26` | Transport the four marked layers along the name bijection. Count the full report and temporary state types. Reconstruct both child flags from the crossings and the remaining flags. The guard forces both matrices to be exact. |
| `646da923d` | `accepted_unique` identifies the accepted words with feasible selections. Choosing one realizing permutation is unnecessary. The ascending and descending arguments allow shortcuts and future links. |
| `3a616090a`, `a2642630e`, `3cbe53141` | Multiply choices at products and sum coincident keys. Read the selection size once per outgoing leaf flag. `Counter.count_eq` gives the size of the feasible family at each prefix, including zero for an overlong request. |
| `bfaf8191d`, `c90b57de2`, `7bf9d7051`, `186d63499` | Bound the stored keys and total multiplicity, identify the maximum bump column and draft both binary index walks. The existing `Slots.Machine.value_digits` proof is unchanged and now public. The final proof edits make the prefix length and conditional rewrites explicit. |
| `398b8d876`, `bfaf8191d`, `b6d12a1c6`, `4722b65bc` | Python comparisons, TeX, proof map and reading notes. |

| Gap | Status after tranche 58 |
|---|---|
| G1 | Open. The automatic algorithm and decomposition output await verification. Exact width in the proposed time remains open. |
| G2 | Open. Verification of the library and the joint reduction with PR #194 remains pending. |
| G3 | Previously closed. No change to the Hasse treewidth counting implication. |
| G4 | Partial. The word correspondence, report counts and binary walks are drafts. The transitions use classical predicates. Effective transition generation and the machine cost of the annotation tables, expression finding and fast arbitrary-weight expression queries remain open. Earlier signed, expression and conditional ETH drafts still require verification. |
| G5 | Previously closed. No change to height-two hardness, the known optimum or the forced optimal bump set. |

### Tranche 58 checks

**No Lean invocation, build, installation or PDF render on xanthe.** The last completed library audit covers tranche 21. The [failure and repair history](#tranche-57) still needs comparison against the original bakkie log. No successful build of the tranche 57 or tranche 58 sources is claimed.

A static walk from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 492 project modules, comprising 440 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth. The [joint audit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) adds 18 joint proofs and 30 HasseStarForest modules from PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The toolchain and manifest match. Including the two audit roots gives 542 sources. All 21 changed Lean files were covered and their delimiters balanced. The walk found no cycles and no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The library audit queues 109 new names plus the reused digit theorem for both `#check` and `#print axioms`, and adds six examples. These are source checks only.

**All 55 Python replays exited zero.** The 54 earlier scripts ran sequentially with default arguments from the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_words_replay.py) ran separately and passed again after the four-layer checks were added. Runs used Python 3.14.4, `python3 -B` and assertions enabled.

| Comparison | Observations |
|---|---|
| Anonymous positions versus permutations of named vertices | 164 instances, 713 accepted words and 69,095 nonzero prefix and size pairs summed over the instances. |
| Exhaustive raw words on eight single-fork controls | 4,212,992 trials. Inconsistent repeated cells accounted for 4,190,208, unsupported requests for 22,650, open slots for 111 and failed root tests for 13. Ten passed. The larger cases pruned unsupported and overcapacity choices. |
| Grouped four-layer reports | 99 histograms across five terms, including six zero answers. Of 98 accepted rows, one carried two selections. Pinning both flags of the first leaf to zero removed one of them. |

The [test notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-58-replays) distinguish direct root tests from grouped reports. The tests do not establish the Lean proofs or running time. The TeX source has balanced braces and environments and 210 resolved references among 87 labels. The 32 Lean mentions in the new subsection have corresponding axiom queries.

| File | SHA-256 |
|---|---|
| [Word and table replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_words_replay.py) | `813b6fa433780f54e603635a360ab4da7a92e3744cd618b303071cc9ca6a1b60` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 58 | `7cb598579d90f3ffeacb9de3e1967aee81d796171e8390c0c208f8a69c081642` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Keep one fresh build per worktree, Lean 4.35.0 with `-M49152`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and separate logs for the two audits. Repeat the source checks and retain both the explicit axiom outputs and the `collectAxioms` sweeps. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once on the pushed head. Compare against all original `verify-20261227a` diagnostics. In the Lake environment with fresh absolute scratch on `LEAN_PATH`, check `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and replay `leanchecker --fresh -v HasseJumpAudit`. Inspect the marked graph transport, tower arithmetic, consumption in each direction, matrix serialization with repetitions, products and sums over images, the table bound and both inverse laws.
2. Repeat the [joint check and module order](#tranche-55-checks) with the pinned companion above and current #196 objects first. Use fresh joint scratch objects, `lean -M49152 --trust=0 -DwarningAsError=true` and `leanchecker --fresh -v JumpStarAudit`. Record each result separately.
3. [Render the TeX](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) and inspect the grouped SAT proof, shortcut example, two boundary equivalences and report sizes. Refresh the PDF and digests together.

## Tranche 59

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The clean worktree on xanthe started at `1a4014db0848832f4034ecb5d04d62eef328dc6c`. This checkout had no registered remote. A command-scoped `origin` for `https://github.com/derekblair/math-proofs.git` fetched `research/hasse-jump-treewidth` at the same commit. The fast-forward check was already up to date. The checkpoints below went to that draft branch.

### G4 finite annotation tables

The [proof map](lean/docs/hasse-jump.md#tranche-59-drafts) covers 19 new modules in `HasseJump.Clique.Verifier.Sparse`. The [TeX](preprints/hasse-jump-treewidth/paper.tex) adds `sec:annotation-sparse`. The data operations use decidable equality and a finite enumeration of labels. The counting specification assumes a valid named directed term presenting a DAG, a list containing every label and the strict reachability order. Checking one annotated input has no DAG premise.

| Pushed checkpoints | Proposed result or change |
|---|---|
| `44e4cf3c8`, `acb5f7819`, `89c56bd32` | Occupancy, distinct-vertex pairs and two arc projections suffice for every base question. Lift finite operations through four Boolean marks. Read the two path predicates and the root test. |
| `eb92d17ed`, `ec391fda7` | Test support, insert requested pairs, consume flags and check capacity. `Input.check_iff` connects the Boolean procedure to the existence of a common realizing permutation. |
| `8dd49baa6`, `eb2c882c0`, `7112954dc`, `0c38b7eb6` | Materialize positive multiplicities and compare evaluations against all functions of a decoded key. Read all sizes from one query, account for the failure key and recover the optimum. Use the finite counter in both binary walks. |
| `b953f6ffd`, `7112954dc`, `0c38b7eb6` | Count the physical report type. Bound rows, weights and fork inputs. At $k$ labels, the total number of initial choices and inputs to report transitions is at most $C(k)s(n+1)$ for $s$ nodes and $n$ vertices. |
| `c4e38b022`, `9c05e5659`, `0c38b7eb6` | Make source rewrites explicit, remove redundant section instances from `unary_inside`, `inside_fork` and `covers_arc`, extend the library imports and queue the audit. |
| `8b3204f13`, `ae7920a22`, `38b6bf8be`, `839cb8a2f` | Paper, proof map, finite comparisons including binary walks and the control retaining failed rows. |

| Gap | Status after tranche 59 |
|---|---|
| G1 | Open. Verification of the automatic solver, its costs and the decomposition output is pending. Exact width in the proposed time remains open. |
| G2 | Open. The library and the joint proof with pinned PR #194 still need verification. |
| G3 | Previously closed. The Hasse treewidth implication is unchanged. |
| G4 | Partial. The finite implementation, counts and indexing are drafts. The candidate bound excludes the cost of panel enumeration, transitions, key comparisons, grouping, arithmetic and root tests. A machine bound for this counter, expression finding and fast arbitrary-weight expression queries remain open. Earlier signed, clique-width and conditional ETH drafts await verification. |
| G5 | Previously closed. No change to height-two hardness, the known optimum or the forced optimal bump set. |

### Tranche 59 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render on xanthe. The last completed library audit covers tranche 21. The [reported failures and source repairs](#tranche-57) still require comparison against the original bakkie log.

A static walk from [HasseJumpAudit](lean/HasseJumpAudit.lean) reached 511 project modules, comprising 459 HasseJump including its umbrella, 43 HasseTreedepth and nine URMTreewidth. The [joint audit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) adds 18 joint proofs and 30 HasseStarForest modules from PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The manifests and toolchains match. Including the audit roots gives 561 sources. The walk covered all 24 changed Lean files and found no import cycles. Delimiters balanced in the changed files. A source scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The library audit queues 157 new names for both `#check` and `#print axioms`, five examples and a `#eval` block. These checks have not run in Lean.

**All 56 Python replays exited zero.** The scripts in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth) ran sequentially with Python 3.14.4, `python3 -B`, default arguments and assertions enabled. The [sparse replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_sparse_replay.py) passed again separately after adding the indexing and unpruned comparisons. The final Lean and replay sources are at `0c38b7eb64d2d2921e16a86921ff30606f9ea9f5`.

| Comparison | Observations |
|---|---|
| Four-layer splice against explicit graphs | All 64 one-label assignments. Support failed in 39 cases and capacity failed in a further seven. One case passed at the root without a presentation arc. |
| Retaining failures at a two-label fork followed by a link | Six prefix queries. At the empty prefix 4,096 choices produced 50 fork rows. Of those choices 4,094 failed, leaving one selection of size zero and one of size one. A conflicting repeat and an overlong prefix gave different failure counts. |
| Pruned sparse queries against permutations | Eight terms and 209 histograms, including 102 zero replies and six overlong prefixes. The 113 accepted rows include a row of multiplicity two. |
| Binary rank and recovery | Five round trips including index one. The two walks made 180 zero-branch calls. The cache held 84 distinct term and prefix pairs including initial queries. |

The [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-59-replays) distinguish the unpruned control from the larger pruned comparisons. The runs do not verify Lean or prove a running time. Static TeX checks found balanced braces and environments, 90 unique labels and 216 resolved references. All 27 declarations named in the new subsection have axiom queries.

| File | SHA-256 |
|---|---|
| [Sparse replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_sparse_replay.py) | `4b16405433bcf105565d1d294ffe0e209f35c1ba26e110637c26cfff29c3e5b8` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 59 | `37f5fd48b3525a86f9817c3f17a68b743401336612c2f8048dbd728e5ffed643` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0 with `-M49152`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, one fresh build per worktree and separate logs for each audit. Repeat the source checks. Retain all explicit axiom reports and both `collectAxioms` sweeps. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once at the pushed head. Compare with every original `verify-20261227a` diagnostic. In the Lake environment with fresh absolute scratch on `LEAN_PATH`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and `leanchecker --fresh -v HasseJumpAudit`. Inspect the instances for finite operations, marked-set images, both directions of port consumption, evaluation over fibres, cardinalities and the charging induction. Record the singleton, loop, overlong prefix, binary walk and two-vertex execution checks.
2. Follow the [joint procedure and module order](#tranche-55-checks) against the pin above with current #196 objects first. Use fresh joint scratch objects, `lean -M49152 --trust=0 -DwarningAsError=true` and `leanchecker --fresh -v JumpStarAudit`. Record the result separately.
3. [Render the TeX](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) and inspect the new finite-record and candidate-count arguments together with the earlier pending sections. Refresh the PDF and digests together.

## Tranche 60

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The clean worktree on xanthe started at `c5b3b4cffdffbd0a0c6523c4332d09957e7c31bd`. No remote was registered. A command-scoped `origin` at `https://github.com/derekblair/math-proofs.git` fetched `research/hasse-jump-treewidth`. The fast-forward check confirmed the same head. The checkpoints went to that branch of draft PR #196. Earlier solver and proof repairs are unchanged.

### G1 reports and G2 audit

The [proof map](lean/docs/hasse-jump.md#tranche-60-drafts) covers ten new library modules. Section `sec:solution-check` of the [TeX](preprints/hasse-jump-treewidth/paper.tex) states the acceptance theorem, the paired output and the two cost comparisons.

| Pushed checkpoints | Proposed result or change |
|---|---|
| `4604578f2`, `814d6acf6` | Decode every bag into bounded indices. Check running intersection by all intervening prefixes, distinctness within a bag and coverage of every vertex and edge. The least passing width allowance for a given valid tape is its measured width. |
| `302d9d7c0` | Check the claimed first success and all smaller probe failures. The first successful guess and the measured width of independently supplied valid bags bound true treewidth from below and above. Equality of the endpoints gives exact width. |
| `85e5d490f`, `dec275979` | Check the list and its actual jump count. Pair both existing outputs. Charge both searches. A passing message has at most $(2n+1)(n^2+n+4)+n^2+6n+10$ code nodes, even for a suboptimal list. |
| `363505abf`, `90a8ba08b` | Extend the joint G2 sweep to all project imports and restate formula recovery. Add a focused G1 audit and queue the full-library queries. |
| `2b44085b2`, `4eacee262`, `cc2739a7b` | Implement the list check by bounded numerical scans, including malformed lists. Compare optimality or first success via a paired run charged at the true width. Give the combined acceptance equivalence and add tied and suboptimal controls. |
| `f4d69964b`, `2b44085b2` | Add a backwards tape parser with an independent connectivity check and compare both list tests with literal extensions. |
| `e500368e1`, `c3249d818`, `7b54ba31d`, `cc2739a7b` | Update TeX, citation, digests, proof map and replay notes. |

| Gap | Status after tranche 60 |
|---|---|
| G1 | Open pending verification of automatic recovery, both outputs, their bounds and the new checks. A machine bound for checking an arbitrary tree of bags remains open. Exact treewidth determination in the proposed time remains open in general. |
| G2 | Open pending verification of the library and the joint proof with the pinned companion. The widened audit changes coverage only. |
| G3 | Previously closed. The Hasse treewidth implication is unchanged. |
| G4 | Partial. No change to the outstanding signed, clique-width and conditional ETH checks. The annotation candidate count still excludes machine costs. Expression finding and fast arbitrary-weight expression queries remain open. |
| G5 | Previously closed. Height-two hardness, the known optimum and the forced optimal bump set are unchanged. |

### Tranche 60 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render on xanthe. No new verified closure. The last completed library audit covers tranche 21. The [tranche 56 failure and tranche 57 repairs](#tranche-57) still require comparison with the original bakkie log.

The source walk below uses the final Lean and replay sources at `cc2739a7b9c6920f1677062a7f519d77b13cca9e`. The companion is PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Its manifest and toolchain match.

| Audit root | Project imports by source inspection | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 154 consisting of 103 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 33 explicit axiom queries, six examples, execution controls and the imported-declaration sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 166 consisting of 75 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 18 joint proofs | Three additional statement and axiom queries, formula recovery example and extended sweep including all 118 local dependencies |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 521 consisting of 469 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 80 additional statement and axiom queries, three examples, paired execution and the full sweep |

Including the three roots there were 572 distinct sources. The static import walk found no cycles. All 14 changed Lean files were reachable and had balanced delimiters. A scan excluding comments and strings found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. All 78 new public names have both queries in the full audit. The other two queries cover `pts_report` and `minimumJumps_size`. Static TeX checks found balanced braces and environments, 92 distinct labels and 224 resolved references. The 38 distinct Lean names in the new subsection have axiom queries.

**All 57 Python replays exited zero** on xanthe under Python 3.14.4 with default arguments and assertions enabled. The 56 prior scripts ran sequentially with `python3 -B` in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth). The [new Python replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_solution_replay.py) ran separately with `python3 -B -u`, including the final numerical scans. These finite tests do not verify Lean or establish running times. See the [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-60-replays) for the input families and limits.

| Comparison | Observations |
|---|---|
| Forward stack and path prefixes against backwards parsing and graph traversal | All 105,308 tapes agreed. Exactly 6,085 passed. The passing tapes gave 30,251 allowance trials. Of the failures, 52,059 involved disconnected occurrences. |
| Both list tests against literal extensions | All 1,048,044 list and count pairs on 408 orders agreed. Of the passing pairs, 2,650 were optimal and 3,740 were suboptimal. The message size bound was attained on the empty input. |
| First success, exact elimination width and measured width | The four triples were $(0,1,4)$, $(1,3,6)$, $(1,3,8)$ and $(2,6,11)$. Only the correct first guess passed on each tape. |

| File | SHA-256 |
|---|---|
| [Report replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_solution_replay.py) | `69077f3bcf7c4eda6139c682cb022e822da80ffc8806bf26a4f9f1be2fd25ac8` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 60 | `c1cf595d3a256cc912785d258635387a1ac5b35326e45f518d371dd7e27c21cb` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0 with `-M49152` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Retain separate logs for the build, each audit and its kernel replay. Repeat the source scan. Inspect every explicit axiom report and each `collectAxioms` sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once from fresh objects on the pushed head. Compare against every original `verify-20261227a` diagnostic. Run the audits below only with current dependencies from that build. If another branch fails, the focused audits can still run where all their own imports were produced. Record any missing objects. Keep the full library status separate.
2. In the Lake environment with fresh absolute scratch on `LEAN_PATH`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpSolutionAudit.olean" HasseJumpSolutionAudit.lean` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Inspect finite decisions, the intermediate prefixes, bounded reads, numerical pair scans and composition of the two time bounds. Record the empty order, two-chain, alternate bags, malformed tapes and tied optima controls.
3. Follow the [joint procedure and module order](#tranche-55-checks) against the pin above with #196 objects first. Use fresh joint scratch objects, `lean -M49152 --trust=0 -DwarningAsError=true` and `leanchecker --fresh -v JumpStarAudit`. Check all three module counts and the formula statements.
4. Run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and `leanchecker --fresh -v HasseJumpAudit` against the full library. Include the [pending tranche 59 checks](#tranche-59-checks).
5. [Render and inspect the TeX](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including the new report theorem, both corollaries and earlier pending sections. Refresh the PDF and digests together.

## Tranche 61

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The clean xanthe worktree started at `c7464eae06d1fb2e43beeca48eaf701ff43fec84`. No remote was registered. A command-scoped `origin` at `https://github.com/derekblair/math-proofs.git` fetched `research/hasse-jump-treewidth`. The fast-forward check confirmed the starting head. All checkpoints went to that branch of draft PR #196. The earlier solver and repair modules are unchanged.

### G1 tape costs and the range of report widths

The [proof map](lean/docs/hasse-jump.md#tranche-61-drafts) covers the 17 new modules. Section `sec:bag-scan` of the [TeX](preprints/hasse-jump-treewidth/paper.tex) describes the checks, bounds and certificate constructions.

| Pushed checkpoints | Proposed result or change |
|---|---|
| `a6ed945bf`, `56df46390` | Simulate the postorder reader on every prefix by a stack of bounded summaries. A failed pop is permanent. Charge the entire fold, including the cost of each intermediate stack. |
| `37a6b3019`, `109246d1a`, `8443c6e34` | Check index ranges, distinctness and edge coverage numerically. For each vertex, track root membership, presence anywhere and connectivity allowing absence. Relate the bits to the highest occurrence and intervening prefixes. The stack after $m$ records uses at most $9m+4$ code nodes. |
| `d7b979418`, `704e24a09` | Check a width allowance or the exact width field in polynomial time even on malformed tapes. Return validity and optimality together with one reference run in time $C((w+2)^{73(w+1)}(s+1))^E$ at actual Hasse treewidth $w$, including the received message in $s$. Tied optimal lists are allowed. |
| `a90e2063e`, `332b14e31` | Split a forest at a maximal subtree to obtain a binary certificate with $2n+1$ records. The least passing width is $w$. One valid report attains both the minimum jump count and $w$ with the producer's first successful guess. |
| `c65f243d6` | Enlarge all bags missing a chosen vertex while preserving the tape shape. At first success $t_*$, a report of measured width $b$ exists exactly for $w\le b\le\min(\max(n-1,0),5(t_*+1))$. |
| `240a5a736`, `1c85c2dbb`, `c65f243d6` | Compare stack checks with backwards parsing and graph traversal. Compare forest certificates with elimination and test every larger width. |
| `24a9cbdce`, `2286ca4f6`, `57e2b6025`, `a8ac7886a` | Extend the library and both G1 audits. Add the earlier `Frontier.complete` statement and axiom query. Make stack and width arguments explicit. |
| `cbb0d0d6f`, `57e2b6025`, `8902272a8` | Update the TeX, citation, digests, proof map and replay notes. |

| Gap | Status after tranche 61 |
|---|---|
| G1 | Open pending verification of automatic recovery, both outputs, their costs and the new checks. The minimum-width construction is existential. Finding the exact width within the proposed time remains open. |
| G2 | Open pending the library and joint proof checks against the pinned PR #194. The joint sources are unchanged. |
| G3 | Previously closed. The Hasse treewidth implication is unchanged. |
| G4 | Partial. The signed, clique-width and conditional ETH checks remain outstanding. Machine costs for annotation operations, expression finding and fast arbitrary-weight expression queries remain open. |
| G5 | Previously closed. Height-two hardness, the known optimum and the forced optimal bump set are unchanged. |

### Tranche 61 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render on xanthe. No new verified closure. The last completed library audit covers tranche 21. The [tranche 56 diagnostics and tranche 57 repairs](#tranche-57) still need comparison with the original bakkie log.

The final Lean and replay sources are at `a8ac7886ae5f373b4ef18a645df80f176b5d60fa`. The companion for the joint audit is PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` with the same toolchain and manifest.

| Audit root | Project imports by source inspection | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 171 consisting of 120 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 76 explicit axiom queries, 12 examples, two execution blocks and the imported-declaration sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 166 consisting of 75 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 18 joint proofs | Eight explicit axiom queries, formula recovery example and joint sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 538 consisting of 486 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 2,496 explicit axiom queries in total. This tranche adds 90 statement and axiom pairs, three examples and an execution block. Repeat the full sweep. |

The static import walk reached **589 distinct sources** including the three roots, with no cycles. All 20 changed Lean files were reachable and had balanced delimiters. A scan excluding comments and strings found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The 90 pairs cover all 89 new public names and `Frontier.complete`. Static TeX checks found balanced braces and environments, 95 distinct labels and 233 resolved references. All 43 distinct Lean names in the new subsection have both queries.

**All 59 Python replays in the [research directory](research/reports/2026-11-29-hasse-jump-treewidth) exited zero** on xanthe with Python 3.14.4, `python3 -B`, default arguments and assertions enabled. The 57 prior scripts ran sequentially and the two new scripts ran separately. See the [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-61-replays) for the input families. These comparisons do not verify Lean or the claimed time bounds.

| Comparison | Observations |
|---|---|
| Shape and vertex signals | 197 of 16,383 tag strings gave one tree. The 93,898 placements included 65 absent, 8,908 connected and 84,925 disconnected cases. All 50 reachable fork inputs occurred. |
| Numerical checks and full messages | 1,456 of 69,394 short tapes passed. Among 2,832 complete messages, seven were optimal, two feasible but suboptimal and 2,823 rejected. The reference value came from literal enumeration, so these trials check the comparison with the optimum only. |
| Exact width | On all 408 reduced forward inputs through five vertices, the minimum width agreed with elimination. All 105,828 compatible forest and input pairs produced $2n+1$ records. Of these, 49,036 attained the minimum. |
| Larger widths | The seven-vertex chain and complete bipartite controls had first guess, true width and produced width $(0,1,4)$ and $(1,3,6)$. The 410 initial minima and 1,102 enlargements all passed the bag check. Exactly 1,511 passed the report check. The chain at width six exceeded its cutoff of five. |

| File | SHA-256 |
|---|---|
| [Signal replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_bag_signals_replay.py) | `6f5acf321648c9905630da1ba5c7de0d16d8881121a52b23848ed402b0c6bc93` |
| [Width replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_bag_exact_replay.py) | `760a48622c990508bf104a152fb90423703fd7f33fd88b23628be99aabfda804` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 61 | `53b279274ac4e9914e8026ce0f44c40fc48bbd855897f95e6aa35fc87c4472b0` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0 with `-M49152` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Retain separate logs for the build, each audit and its kernel replay. Repeat the source scan, inspect every explicit axiom report and review each `collectAxioms` sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once from fresh objects on the pushed head. Compare against every original `verify-20261227a` diagnostic. Use only current objects from that build for the audits. If an unrelated dependency fails, the focused audits can run when their own imports are available. Record any missing objects and keep the full library status separate.
2. In the Lake environment with fresh absolute scratch on `LEAN_PATH`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpSolutionAudit.olean" HasseJumpSolutionAudit.lean` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Inspect prefix simulation, summary sizes, the path-prefix equivalence, the cost model compositions, forest splitting, exact widths and enlargement. Include malformed tapes, tied lists and the [pending tranche 60 controls](#tranche-60-checks).
3. Follow the [joint procedure and module order](#tranche-55-checks) against the companion pin above with #196 objects first. Use fresh joint scratch objects, `lean -M49152 --trust=0 -DwarningAsError=true` and `leanchecker --fresh -v JumpStarAudit`. Check the module counts and formula recovery.
4. Run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and `leanchecker --fresh -v HasseJumpAudit` against the full library. Check `BagScanAudit` and include the [pending tranche 59 checks](#tranche-59-checks).
5. [Render and inspect the TeX](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:bag-scan`, the interval of report widths and earlier pending sections. Refresh the PDF and digests together.

## Tranche 62

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The checkout was clean at `db5602e704b2876c85974e491f709c8b9d8bb815` after fetching and pulling with fast-forward only. Checkpoints went to `research/hasse-jump-treewidth` on draft PR #196. See the [proof map](lean/docs/hasse-jump.md#tranche-62-drafts) and [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-62-drafts).

| Gap | Status | Scope |
|---|---|---|
| G1 | Open for verification | The written solver, cost, tree decomposition, report checks and short witnesses still need bakkie. Finding a least-width certificate within the proposed time remains open. |
| G2 | Open for joint verification | In addition to exact counting and divisibility for decision, the new reduction recovers exact source counts from replies modulo supplied primes. The graph and counting arguments require the pinned PR #194 modules. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | The new cost covers the prepared annotation program. Generating it with a machine bound, finding expressions and fast arbitrary-weight queries on this route remain open. The signed and clique-width drafts and conditional lower bounds still need verification. |
| G5 | Closed earlier | Height-two counting with the optimum and private bump set fixed. |

**G2.** For each member of the bounded clause width counting class, the exact reduction bounds the total binary length of its answers and charges list evaluation if an FPT counter is supplied. The new [residue reduction](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarResidueCost.lean) has a stronger storage bound in the ordinary code. The prime is a unary part of the question. The parameter is only the supplied deletion length. Each residue is smaller than its prime. Including the original questions, the whole reply list costs at most twice the question-list size. The [reader](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarResidues.lean) uses the prime, half the vertex count and the reply to reproduce the old report. On a matrix input there are zero calls below clique size two and otherwise $k$ calls with $2(k^2+1)$ deletions apiece. Recovery of the source count from genuine replies and the size bound require no efficient oracle hypothesis. Executing the reduction in FPT time assumes an FPT answering procedure. The counting argument uses varying primes and full residues.

**G4.** The [program](lean/MathProofs/HasseJump/AnnotationProgram.lean) keeps the keys from the empty prefix. A prefix can suppress products without changing any address. The root directory needs only the positive address, pass bit and size. For $d$ questions, $d+1$ bits suffice for every prefix count. One memory evaluation answers a list of size queries. The empty-prefix histogram determines the jump number. Rank and recovery in named annotation order each use $d$ zero-branch queries on the same packet. The indices count feasible required sets. The [size bound](lean/MathProofs/HasseJump/AnnotationPacketSize.lean) and [time bound](lean/MathProofs/HasseJump/AnnotationPreparedTime.lean) include the directory and all masked lines, with the auxiliary input also charged for queries. The semantic construction uses a noncomputable ordering of finite keys. The composition lemma assumes a separate generator run.

| Pushed checkpoints | Change |
|---|---|
| `09e497308`, `1ed15ab1a` | Key support, coefficient expansion, signed cells and literal masks |
| `028f8270c`, `4b612abe8` | Exact transcript execution, residue plans and joint recovery |
| `7d624d55b`, `41705c421`, `953c99292` | Compiler, query costs, size, optimum and preparation interface |
| `205b5d80f`, `d33c7d050`, `6b2303f0c` | Integration, audits, replays and generator composition for varying vertex and label types |
| `5a4317419`, `6ed5085c9` | TeX, preprint index, proof map and replay notes |

### Tranche 62 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render on xanthe. The last completed library audit covers tranche 21. The [repairs following the failed coordinator run](#tranche-57) are still pending verification. The final Lean and replay sources are at `6b2303f0c5b8ab9585525dca25b2830db5052885`. The companion is PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The toolchain file and Lake manifest agree.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 171 with 120 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 76 explicit axiom queries, 12 examples, two execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 171 with 78 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 20 joint proofs | 16 explicit axiom queries, nine examples, one execution block and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 554 with 502 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 2,597 explicit axiom queries, 193 examples, 55 execution blocks and the sweep. The new block covers masks, stable addresses, repeated columns, overlong prefixes, both walks and zero questions. |

The source walk reached **607 distinct files** including the three roots. No import cycle was found. All 22 changed Lean files were reachable and had balanced delimiters. Excluding comments and strings, the scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. All 101 new public names in the 16 library modules had both statement and axiom queries. The TeX had balanced braces and environments, 99 distinct labels and 244 resolved references. All 32 distinct Lean names cited in the two new subsections had both queries in the audit roots.

**All 61 Python replays exited zero** on xanthe with Python 3.14.4, `python3 -B`, default arguments and assertions enabled. The 59 earlier scripts ran sequentially. The two new [replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-62-replays) ran separately. These finite comparisons do not check Lean proofs or running times.

| Comparison | Observations |
|---|---|
| Prime replies | 402 questions across 177 batches of small interval-star instances. The largest exact answer had 432 bits. In 176 batches the full transcript exceeded twice the question-list size. All retained residue transcripts met that limit, including duplicated questions. The item controls test the arithmetic independently of clique network generation. |
| Shared program | Eight expressions, 89,088 instructions and 351 root rows. All 428 histogram probes agreed with named enumeration, including 20 inconsistent and eight overlong prefixes. The 11 round trips used 22 walks and 292 calls, including one nonzero rank. |

| File | SHA-256 |
|---|---|
| [Residue replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_residue_plan_replay.py) | `a742eff7c93a183cda823915b02a0386d424bbf452520da180a5c48989a284e9` |
| [Program replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_program_replay.py) | `1117252fb35d223c7b1ae7b466d2dd5031bca12af49559f4b3eb0a3bec135db8` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 62 | `e453fc3a0e787e9fc39a9cb65b592fc2f707d52f3e1caf7fa3d965e4200d58b5` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0 with `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep separate build, audit and kernel replay logs. Use the Lake environment with fresh absolute scratch on `LEAN_PATH`. Repeat the prohibited-marker scan, inspect every explicit axiom report and check each imported-declaration sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once from fresh objects on the pushed head, one build per worktree. Compare with all original `verify-20261227a` diagnostics. Use only current objects. If a separate dependency fails, distinguish any focused audit with available imports from the result for the entire library.
2. From `lean/`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpSolutionAudit.olean" HasseJumpSolutionAudit.lean` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Retain the [tranche 61 controls](#tranche-61-checks) on checking messages and widths.
3. Follow the [joint setup](#tranche-55-checks) with the companion pin above, current #196 objects first and fresh joint scratch. From the [research directory](research/reports/2026-11-29-hasse-jump-treewidth) run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/$mod.olean" "$mod.lean"` in the updated order below. Replay `leanchecker --fresh -v JumpStarAudit`. Inspect the empty small branch, proof erasure, equality of arithmetic reports, both size conventions, parsimonious precomposition and the conditional transfers.
4. From `lean/`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and `leanchecker --fresh -v HasseJumpAudit`. Inspect `ResidueAndCircuitAudit`, the two prefix offsets at products, preservation of prior cells, directory readout, mass bound, binary fibres and the generator premise. Include the [earlier checks](#tranche-61-checks).
5. [Render and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:annotation-program`, `sec:prime-residues` and earlier sections pending since tranche 42. Refresh the PDF and digests together.

```text
JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
JumpStarTruthTable JumpStarTranscript JumpStarShared
JumpStarCounting JumpStarFormula JumpStarResidues JumpStarResidueCost
JumpStarAudit
```

## Tranche 63

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** After fetching `research/hasse-jump-treewidth`, the local branch still pointed at `3acf7a1ee548`. All 129 changed or untracked paths matched the files from the intervening PR commits byte for byte, with the same path set. The index was reconciled to those objects and the branch fast-forwarded to `8678c8d12ee6786f5041f3547fcaef616f2f961a`, preserving the files. Work began from that clean checkout. Checkpoints went to the same branch on draft PR #196. See the [proof map](lean/docs/hasse-jump.md#tranche-63-drafts) and [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-63-drafts).

| Gap | Status | Scope |
|---|---|---|
| G1 | Open for verification | The written solver, costs, decomposition and report checks still need bakkie. This tranche drafts exact width search in time polynomial in $3^n+n$ and exact width within the proposed parameterized time on a restricted range. The all-input version of the latter question remains open. |
| G2 | Open for joint verification | The exact counting, divisibility and residue reductions still need the joint audit with pinned PR #194. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | Generating the shared annotation program with a machine bound, finding expressions and fast arbitrary-weight queries remain open. The prepared-query, signed, clique-width and conditional lower-bound drafts still await verification. |
| G5 | Closed earlier | Height-two counting with the optimum and private bump set fixed. |

**Exact search.** The [region check](lean/MathProofs/HasseJump/BagRegion.lean) uses edges induced from the original Hasse graph. For fixed allowance $k$, each of $n+1$ rounds visits all $3^n$ choices of interior, root and omitted vertices. At each key the [table](lean/MathProofs/HasseJump/BagTable.lean) keeps the first passing leaf or ordered pair of previous entries joined under that root. The [completeness argument](lean/MathProofs/HasseJump/BagTableProof.lean) uses a width witness only to exhibit successful keys. A stored tape with the right region, root, length and width allowance can replace either child. Count failed allowances below $n$ and probe at that count. The [minimum](lean/MathProofs/HasseJump/BagMinimum.lean) has $2n+1$ records and its measured width equals the Hasse treewidth $w$. Pairing it with the original jump output and first successful guess gives both minima in one passing report.

**Cost.** Write $Q(i)=(i+4)^{2i+4}$. The [joint search](lean/MathProofs/HasseJump/BagAdaptiveTime.lean) costs a polynomial in $Q(5(w+1)+2)+3^n+n$. To retain the proposed time $C((w+2)^{73(w+1)}(n+1))^E$, the [adaptive version](lean/MathProofs/HasseJump/BagCutoff.lean) tests $3^n\le Q(5(t_*+1)+2)$ using the first guess $t_*$ and $n$ divisions by three. Both branches are charged. On rejection the exact search receives the empty order and the output keeps the original decomposition. The list and guess stay fixed and the width cannot increase. Exact width is guaranteed when $3^n\le (w+2)^{2(w+1)}$. Even a table accepted by this asymptotic test can be impractically large.

| Pushed checkpoints | Change |
|---|---|
| `d9ec4fc7d`, `bebfcebba` | Region scans and costs, public tree lemmas, ternary table and zone induction |
| `de0cd1cdb`, `46f851559` | Minimum and joint reports, finite comparisons, intermediate table sizes and search cost |
| `f5269c722`, `58512ff69`, `7231b83b8` | Cutoff, joint bounds, integration, both solver audit blocks, replay controls and inspection fixes |
| `b7f6e283c`, `6c55f650b` | TeX, paper index, proof map and replay notes |

### Tranche 63 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render on xanthe. The last completed library audit covers tranche 21. The [earlier repairs](#tranche-57) after the failed `verify-20261227a` still need a fresh build. The final Lean and replay sources are at `7231b83b80b027635759d3e8d8496019f51988a9`. The PR #194 companion pin is `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The toolchain file and Lake manifest match.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 183 with 132 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 158 explicit axiom queries, 18 examples, three execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 171 with 78 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 20 joint proofs | 16 explicit axiom queries, nine examples, one execution block and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 566 with 514 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 2,679 explicit axiom queries, 200 examples including one with the statement on the next line, 56 execution blocks and the sweep |

The static import walk reached **619 distinct Lean files** including the three roots. It found no cycle. All 17 changed Lean files were reachable and had balanced delimiters. Excluding comments and strings, the source scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. All 79 public names in the twelve new modules and three newly public lemmas have statement and axiom queries in the full audit and axiom queries in the focused audit. The TeX has balanced braces and environments, 102 distinct labels and 251 resolved references. All 35 distinct Lean names cited in the new subsection have both queries in the full audit.

**All 62 Python replays exited zero** on xanthe with Python 3.14.4, `python3 -B`, default arguments and assertions enabled. The sweep ran sequentially. The final expanded table replay also passed a separate run.

The [new Python comparison](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-63-replays) agreed with elimination on all 27,952 final keys across 56 orders and 268 width allowances. It checked 135 rounds against literal pair enumeration. At minimum width, 53 tapes improved on the original report and three tied. The cutoff agreed with direct exponentiation on 14,412 inputs. The 40-vertex chain and antichain exercised rejection at guess zero without constructing a large table. These finite tests cannot establish the Lean statements or cost bounds.

| File | SHA-256 |
|---|---|
| [Table replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_bag_table_replay.py) | `f7e7345a0deab261dc1878d16093e49237eb318efc5183e45f9165892aa24360` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 63 | `2ea02cd104ea3549714577faeae51d082fc219c75affab316256cf6cbfca2d4d` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0 with `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep fresh build, audit and kernel replay logs. In the Lake environment put fresh absolute scratch on `LEAN_PATH`. Repeat the prohibited-marker scan, read every explicit axiom report and check the imported-declaration sweeps. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once from fresh objects on the pushed head, one build per worktree. Compare with all diagnostics from `verify-20261227a`. Use only current objects. If unrelated dependencies fail, report any focused audit separately from the full library result.
2. From `lean/`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpSolutionAudit.olean" HasseJumpSolutionAudit.lean` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Inspect `TernaryWidthAudit` including the empty leaf, two-vertex chain, rejected allowance, bad root, missing induced edge, extra vertex and the division boundary at 39 and 40. The latter tests only the arithmetic. Check the zone induction, table bounds at every prefix, both minima and the empty input to the unused branch.
3. Follow the [joint setup](#tranche-55-checks) and [tranche 62 module order](#tranche-62-checks) with the PR #194 pin above, fresh joint scratch and current #196 objects first. From the [research directory](research/reports/2026-11-29-hasse-jump-treewidth) run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/$mod.olean" "$mod.lean"` for each module and `leanchecker --fresh -v JumpStarAudit`. Preserve the residue, transcript and conditional transfer checks.
4. From `lean/`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and `leanchecker --fresh -v HasseJumpAudit`. Inspect the second `TernaryWidthAudit` block, including the statement and axiom queries. Retain [all earlier checks](#tranche-62-checks).
5. [Render and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:bag-table`, `thm:bag-table`, `cor:bag-cutoff` and the earlier sections pending since tranche 42. Refresh the PDF and digests together.

## Tranche 64

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetching `research/hasse-jump-treewidth` and checking the fast-forward showed that the clean worktree and PR branch already agreed at `ec8ca302d23ca2315f52b8a52d80cb318eb215db`, seven commits beyond the stated predecessor `d3593aabad3a`. Those commits supplied the semantic search, test tally, prepared-input costs and original replay. The successor adds the machine construction and bounds starting from the order, extends the indexing results and expands the replay and audit. All checkpoints went to draft PR #196. See the [proof map](lean/docs/hasse-jump.md#tranche-64-drafts) and [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-64-drafts).

| Gap | Status | Scope |
|---|---|---|
| G1 | Open for verification | The solver, costs, decomposition and report checks await bakkie. Exact treewidth within the proposed parameterized time for every input remains open. |
| G2 | Open for joint verification | Exact counting, divisibility and residues still need the audit against the pinned PR #194. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | The new search bound is exponential in the vertex count. The rank-width route to fixed-parameter expression finding remains written only. Generating the shared annotation program within its proposed cost and fast arbitrary-weight queries remain open. The signed, clique-width and conditional ETH drafts still await verification. |
| G5 | Closed earlier | Height-two counting with the optimum and private bump set fixed. |

**Search.** Write $H=n^2+3n+1$ and $M(n,k)=(k+1)^n2^{k^2}$. At each of $M$ keys a [partial colouring](lean/MathProofs/HasseJump/ExpressionKey.lean) specifies the support and a [future matrix](lean/MathProofs/HasseJump/ExpressionFuture.lean) specifies the joins still to come. A fork passes the same matrix to both children. This allows terms to differ on edges later supplied by a join. [Compression](lean/MathProofs/HasseJump/ExpressionLength.lean) and [replacement](lean/MathProofs/HasseJump/ExpressionComplete.lean) give completeness after $H$ rounds. The [minimum](lean/MathProofs/HasseJump/ExpressionMinimum.lean) minimizes palette size, then instruction count. The symmetric and directed minima satisfy $k_U\le k_D\le4k_U$.

**Cost from the order.** The [numerical iteration](lean/MathProofs/HasseJump/ExpressionIteration.lean) matches the typed lists at every round, including repeated entries and ties. Intermediate tables have at most $M$ tapes of length at most $H$, and [unscreened candidates](lean/MathProofs/HasseJump/ExpressionPoolCode.lean) can have $2H+1$ instructions. The [test tally](lean/MathProofs/HasseJump/ExpressionTrials.lean) for the short-circuit scan is separate from the [machine cost](lean/MathProofs/HasseJump/ExpressionSynthesisTime.lean). The latter includes construction of both powers, all $n+1$ ticks even if they repeat the winning test, and the final probe that writes the answer even at an untested endpoint. Time and encoded output are bounded by a polynomial in $M(n,k)+n$ at each interpretation’s own minimum.

With $k=k_U$ the [same budget](lean/MathProofs/HasseJump/ExpressionFromOrder.lean) absorbs the supplied-expression compiler allowance at $4k$ and $4k+2$. This pays for the histogram, jump number and first optimal list. Add the request size for prefix counts, ranking or unranking and indexed recovery. [Both inverse laws](lean/MathProofs/HasseJump/ExpressionQueries.lean) concern feasible required sets at each size. At an optimal index the actual bumps of the returned list have the requested rank. Multiple lists can realize one set.

| Checkpoints | Scope |
|---|---|
| `2a74e317f`, `b4c33c427`, `45524da29`, `041361b42`, `3177c4354`, `92688aa79`, `ec8ca302d` | Already on the PR at fetch, including 17 search modules |
| `6feab47ed`, `4717b6937`, `b153d6a0b` | Numerical legality, candidates, tie handling, partial graph scan and ordered key generation |
| `98e4572e5`, `74096e850`, `df4e4bca6` | Numerical tests and iteration, replay, intermediate sizes, both powers, palette scan and tape output |
| `cbeba2b95`, `485f78f80` | Composition with all five query operations, audit integration, import guard and inspection fixes |
| `c0b699b68`, `0e3e76a72` | TeX, inverse laws at every size and explicit arguments in the iteration proof |
| `5baaf721e`, `0415378d9` | Paper index, finite comparisons and proof map |

### Tranche 64 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render on xanthe. The last completed library audit covers tranche 21. The [repairs](#tranche-57) following the failed `verify-20261227a` still await a fresh build. The Lean, replay and TeX sources for this handoff are at `0e3e76a7264d34c301306c20c4a3796e0a22a0a7`. The toolchain file and Lake manifest agree with companion PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 183 with 132 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 158 explicit axiom queries, 18 examples, three execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 171 with 78 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 20 joint proofs | 16 explicit axiom queries, nine examples, one execution block and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 598 with 546 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 2,891 explicit axiom queries, 211 examples, 58 execution blocks and the sweep |

A static import walk reached **651 distinct Lean files** including the three roots, using the pinned companion sources. It found no cycle. All 34 Lean files changed since `d3593aabad3a` were reachable and had balanced delimiters. With comments and strings excluded, the scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. All 212 named public declarations in the 32 expression modules have both `#check` and `#print axioms` in `ExpressionSearchAudit`. This block adds eleven examples and two execution blocks. The TeX has balanced braces and environments, 105 distinct labels and 258 resolved references. The 59 distinct Lean names cited in the new section all have both queries.

**All 63 Python replays exited zero** with Python 3.14.4, `python3 -B`, default arguments and assertions enabled on xanthe. The sequential sweep began at `ec8ca302d`. The [expression comparison](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-64-replays) was the only Python file subsequently changed, and the expanded version passed separately. The exhaustive cases compared 122,530 keys over 522 trials. Literal pools through two vertices produced 1,141,610 candidates in 1,122 rounds. All 54,954 ordered row results agreed, including 8,080 ties between distinct shortest tapes. On the three-element chain the symmetric minimum used two colours and six instructions, the directed minimum three colours and seven instructions. These finite tests cannot establish the Lean claims or costs.

| File | SHA-256 |
|---|---|
| [Expression replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_expression_search_replay.py) | `c4ea02500c8fddbbc3c5c9d74a9a14926b7fa0307815ff7fad74c07d23739bcf` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 64 | `c4a879dfea6f9fb5fba0e6102132dc517f7b1e28f3700b4164353744d0fa814f` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use Lean 4.35.0 with `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the fresh build, audit and kernel replay logs. In the Lake environment put fresh absolute scratch on `LEAN_PATH`. Repeat the prohibited-marker scan and inspect every explicit axiom report and imported-declaration sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once from fresh objects on the pushed head, one build per worktree. Check all diagnostics from `verify-20261227a`. Use only current objects and record any focused result separately if a different part of the library fails.
2. From `lean/`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpSolutionAudit.olean" HasseJumpSolutionAudit.lean` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Preserve the [tranche 63 solver and cutoff checks](#tranche-63-checks).
3. Use the [joint setup](#tranche-55-checks) and [tranche 62 module order](#tranche-62-checks) with the pinned PR #194, current #196 objects first and fresh joint scratch. From the [research directory](research/reports/2026-11-29-hasse-jump-treewidth) run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/$mod.olean" "$mod.lean"` for each module and `leanchecker --fresh -v JumpStarAudit`. Retain the exact counting, divisibility, residue and transcript checks.
4. From `lean/`, run `lean -M49152 --trust=0 -DwarningAsError=true -o "$scratch/HasseJumpAudit.olean" HasseJumpAudit.lean` and `leanchecker --fresh -v HasseJumpAudit`. Preserve the earlier checks. Inspect `ExpressionSearchAudit` including zero colours, the empty term, one-colour failure, the future join, missing colour, reversed link, nested invalid link, repeated name, later improvement and equal-length tie. Check ordered simulation, all intermediate bounds, padding, the final probe, both inverse laws and the cost composition from the order.
5. [Render and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:expression-search`, `thm:expression-search`, `cor:expression-queries` and earlier sections pending since tranche 42. Refresh the PDF and digests together.

## Tranche 65

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The fetched branch and PR #196 agreed at `54370fce881a922e49af1c46534aa08ca4743277`. The worktree was clean after resetting to that commit before writing. All checkpoints went to the existing draft branch. See the [proof map](lean/docs/hasse-jump.md#tranche-65-drafts) and [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-65-drafts).

| Gap | Status | Scope |
|---|---|---|
| G1 | Open for verification | The solver, decomposition, reports and costs await bakkie. The new family criterion concerns when exact treewidth search runs. Exact width for every input within the proposed time remains open. |
| G2 | Open for joint verification | Exact counting, divisibility and residues still need the pinned PR #194. The audit now checks both diameter-five consequences and rejects unlisted joint imports. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | The new expression table optimizes arbitrary nonnegative edge weights. The candidate bound is polynomial for each fixed palette. Machine costs for weighted queries and generating the shared annotation program, weighted indexing and the rank-width route to fixed-parameter expression finding remain open. The signed, clique-width and conditional ETH drafts await verification. |
| G5 | Closed earlier | Height-two counting with the optimum and private bump set fixed. |

**Exact branch.** Fix a natural degree $d$ before receiving the input. For the first successful guess $t$, [the test](lean/MathProofs/HasseJump/BagPowers.lean) divides $Q(5(t+1)+2)^d$ by three $n$ times. A positive result enables exact search. Degree one recovers the old solver and suffices for all $n\le39$. [The family criterion](lean/MathProofs/HasseJump/BagPowerRange.lean) says that some fixed degree always enables exact search precisely when a constant $c$ satisfies $3^n\le(w+2)^{c(w+1)}$ on the whole family, with $w$ the Hasse treewidth. A fallback can still attain the optimum. [The cost](lean/MathProofs/HasseJump/BagPowerCost.lean) includes both outputs and allows the polynomial constants and degree to depend on $d$.

**Weighted expressions.** Each [row](lean/MathProofs/HasseJump/WeightedRows.lean) stores a finite report, the optional name in each of $2k$ ports and a score. The fork charges both directions between its children. [Pruning](lean/MathProofs/HasseJump/WeightedOptimum.lean) compares scores only at identical keys. [Recovery](lean/MathProofs/HasseJump/WeightedRecovery.lean) uses pair bits to realize exactly the decoded bumps for nonnegative weights. With the listing fixed, [the output](lean/MathProofs/HasseJump/WeightedPresentation.lean) is independent of the presenting DAG. For signed weights the guarantee covers a required subset after trimming. The realizing extension may contain additional negative bumps.

For an expression with $s$ nodes and $k$ colours, the [upper bounds](lean/MathProofs/HasseJump/WeightedBounds.lean) are $L=R'(k)(n+1)^{2k}$ rows per table and $s(4+L+L^2 2^{2k^2})$ candidate transitions. An [edgeless example](lean/MathProofs/HasseJump/WeightedLower.lean) with $m$ vertices of each colour produces at least $(m+1)^{2k}$ rows before root filtering. This explains the exponent for this particular table. The lower bound does not extend to other algorithms. The transition tally omits the costs of computing and pruning candidates.

| Commits | Contents |
|---|---|
| `33c20d061`, `ac7cdc0cf`, `ec5ee2d6a` | Named ports, charges, correctness, pruning and weighted replay |
| `fb9eafb42`, `206735e94` | Recovery, presentations, signed subsets, upper bounds and edgeless lower bound |
| `e114e42b3`, `dfce6b6d0` | Fixed powers, family criterion, costs, joint audit and finite controls |
| `b3612cf97`, `70867c27f`, `f880c9661` | Focused and full audits, explicit proof arguments, TeX and proof map |

### Tranche 65 checks

**UNVERIFIED.** No Lean invocation, build, installation or paper render on xanthe. The last completed library audit covers tranche 21. The [repairs](#tranche-57) after `verify-20261227a` still need a fresh build. The Lean, Python and TeX sources are at `70867c27f0b3a1a00221b737662d5500ca37c9e5`. The toolchain file and Lake manifest match PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 186 with 135 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 183 explicit axiom queries, 21 examples, four execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 171 with 78 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 20 joint proofs | 18 explicit axiom queries, 11 examples, one execution block and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 612 with 560 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 2,985 explicit axiom queries, 219 examples, 60 execution blocks and the sweep |

The static import walk reached **665 distinct Lean files** including the three roots and the pinned companion sources. It found no cycles. All 19 Lean files changed since `54370fce881a` were reachable and had balanced delimiters. After excluding comments and strings the scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The 25 declarations in `PowerCutoffAudit` and 69 in `WeightedPortAudit` each have both `#check` and `#print axioms`. The TeX has balanced braces and environments, 110 distinct labels and 267 resolved references. All 48 newly cited Lean declarations have both queries.

**All 64 Python replays exited zero** on xanthe under Python 3.14.4 with `python3 -B`, default arguments and assertions enabled. The first sweep began at `ac7cdc0cf` with the weighted script present. Results were retained for the first 47 scripts in filename order. The final 17 passed again in a separate run. Each of the three changed scripts also passed in its final form.

The [finite comparisons](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-65-replays) cover 1,344 power boundaries, 27,952 final ternary keys, seven synthetic emitter rows and 42 network packets. The weighted replay compared 92 matrices on 11 terms with independent enumeration of extensions and bump subsets. It found three same-key merges with unequal scores and 27 proper subsets after trimming. The separate no-pair control recovered 21,549 register assignments over 15 cases. The weighted replay skips some rejected states and restricts requests on three vertices. These finite checks do not establish the Lean statements or their costs.

| File | SHA-256 |
|---|---|
| [Ternary replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_bag_table_replay.py) | `de51ad0f3f47696119624f5fdcc2421fc1fd3800facd9ac51c55a6695e4a6fa7` |
| [Network replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_network_replay.py) | `02d55140a51f654307bdc40c1faf50faa29b7dc19c46ea17415c385869513cae` |
| [Weighted replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_weighted_ports_replay.py) | `7352dcd7271d32979b66b0696f56194411fd1c435af85695991436988a55ae11` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 65 | `1d04e6a438aeb5511791fb86c32b6a694ec0a8c8eabf7bb1db9aefcd2810bec4` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Follow the [tranche 64 commands and earlier checks](#tranche-64-checks) at the pushed head, with the import counts above. Use Lean 4.35.0 with `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Build `MathProofs.HasseJump` once from fresh objects, one build per worktree. Revisit all diagnostics from `verify-20261227a`. Preserve the fresh build, audit and kernel replay logs. Repeat the prohibited-marker scan. Inspect every explicit axiom report and imported-declaration sweep for dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

1. Run `HasseJumpSolutionAudit` and its fresh kernel replay. In `PowerCutoffAudit` inspect degree zero, the 39/40 and 78/79 boundaries, the rounding of the least guess, both directions of the family criterion and both branches of the time proof.
2. Run the [joint modules in order](#tranche-62-checks) against the pinned PR #194 with fresh scratch and current #196 objects first. Check `JumpStarAudit` and its fresh kernel replay, including the 20-module guard, both diameter-five implications, all six emitter families and both carry destinations.
3. Run `HasseJumpAudit` and its fresh kernel replay. Check the second `PowerCutoffAudit` and the `WeightedPortAudit` examples and execution block. Inspect different charges for vertices of one colour, reversed direction, clearing both endpoints, pruning, optimality, exact recovery, signed trimming, candidate bounds and the edgeless construction before root filtering.
4. [Render and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper). Include `sec:power-cutoff`, `thm:power-cutoff`, `sec:weighted-ports`, `thm:weighted-ports`, `lem:weighted-registers` and all earlier changes pending since tranche 42. Refresh the PDF and digests together.

## Tranche 66

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The branch fetched from GitHub was `b3570ef6fbf42d0121fc1220146f987e8ba09611`. The worktree was clean after the requested hard reset. PR #196 and the branch pointed to that commit before the first push. The checkpoints went to the existing draft branch `research/hasse-jump-treewidth`. See the [proof map](lean/docs/hasse-jump.md#tranche-66-drafts) and [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-66-draft).

| Gap | Status | Scope |
|---|---|---|
| G1 | Open for verification | Solver, joint reports, decomposition and costs still need bakkie. Exact width within the proposed time on all orders remains open. |
| G2 | Open for joint verification | The reductions for exact counting, divisibility and residues still need the pinned PR #194. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | Signed winner counts, matrix indexing, list recovery and query costs on supplied numerical packets are drafted. Generation time for the weighted and unweighted annotation packets, fixed-parameter expression finding and fixed-parameter performance for arbitrary weights remain open. Earlier signed, clique-width and conditional ETH results still await verification. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set. |

**Counting ties.** [Clipping](lean/MathProofs/HasseJump/WeightedDebits.lean) supplies the target gain. A signed winner must attain that gain without selecting a negative edge. [Every derivation of a retained row](lean/MathProofs/HasseJump/WeightedTight.lean) uses retained child rows. [The ledger](lean/MathProofs/HasseJump/WeightedLedger.lean) checks the unconditional maximum at each node. It tests the debit where each pair is formed, multiplies counts at forks and sums ties. All rejections share one cell. [The resulting count](lean/MathProofs/HasseJump/WeightedCount.lean) is the number of distinct winning required subsets with a given annotation prefix. A prefix excluding all global winners gives zero even if it admits other feasible sets.

**Queries.** [One packet](lean/MathProofs/HasseJump/WeightedProgram.lean) answers all prefixes and serves both [binary walks](lean/MathProofs/HasseJump/WeightedIndex.lean). The [matrix interface](lean/MathProofs/HasseJump/WeightedMatrix.lean) round-trips numerical indices and represented relations. A realizing list can have additional negative bumps. The [query bound](lean/MathProofs/HasseJump/WeightedPacketTime.lean) is polynomial for each fixed palette with the packet and relevant auxiliary lists supplied. Its degree may grow with the palette. The statement excludes preparation from the raw input.

| Commits | Contents |
|---|---|
| `4431e6e21`, `faf26c9a1`, `a1d5c969b` | Retention, signs, grouped prefix counts and initial finite comparison |
| `0487c8e4b`, `19e227148`, `8d4342e86` | Two directions of the word proof, numerical compilation, count equality, packet size and query costs |
| `6bc4d5d6a`, `6000cb04d`, `8a5a971a8` | Word indices, flag projection, matrix rank and unrank, list output and extended controls |
| `cd1376193`, `010675e02`, `3eb82b30d`, `cc79fb5e3` | Audit, TeX, explicit length proofs, proof map and replay notes |

### Tranche 66 checks

**UNVERIFIED.** No Lean invocation, builds, installs or PDF rendering on xanthe. The last completed library audit covers tranche 21. The [tranche 57 repairs](#tranche-57) following `verify-20261227a` still require a fresh build. The Lean, Python and TeX sources are at `3eb82b30ddb225361b367206311562ee9b341aa9`. The toolchain and Lake manifest agree with PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 186 with 135 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 183 explicit axiom queries, 21 examples, four execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 171 with 78 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 20 joint proofs | 18 explicit axiom queries, 11 examples, one execution block and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 627 with 575 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 3,079 explicit axiom queries, 226 examples, 62 execution blocks and the sweep |

The static import walk covered **680 distinct Lean files** including the audit roots and pinned companion sources. It found no cycles. All 18 changed Lean files were reachable and had balanced delimiters. After excluding comments and strings, no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations were found. The full audit adds 94 paired `#check` and `#print axioms` queries, seven examples and two execution blocks in `WeightedIndexAudit`. The TeX has balanced braces and environments, 112 distinct labels and 272 resolved references. The 41 declarations cited in the new proof each have both queries.

**All 65 Python replays exited zero** under Python 3.14.4 on xanthe with `python3 -B`, assertions enabled and default arguments. The sequential sweep began at `a1d5c969b`. The only changed Python file, [jump_weighted_index_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_weighted_index_replay.py), passed in final form both separately and as script 62 in that sweep.

[The new replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-66-replay) checked 81,422 prefix queries on 12 terms and 156 signed matrices against independent enumeration. All 233 winning selections survived unranking, slot decoding and ranking back from the matrix. Of their realizing lists, 86 had extra bumps, including 46 with extra negative bumps. A separate two-by-three product passed 127 prefix checks. The replay skips unsupported panels, failed capacities and open terminal forks. On three and four vertices it restricts requests to presentation arcs. These are finite controls for the recurrence and interfaces. They do not certify the Lean compiler, machine bounds or kernel proofs.

| File | SHA-256 |
|---|---|
| [Weighted index replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_weighted_index_replay.py) | `b006ce79d66b1f98ba9a6514b818d791ea938d846b74c79eff497f9ea1157c67` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 66 | `72fc3b3f99004afd39018789370ae36fcbdb3b2746fefa722db1a9ff2595f9ce` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [tranche 64 commands](#tranche-64-checks) with the current import counts and retain the [tranche 65 checks](#tranche-65-checks). Use Lean 4.35.0 with `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Build `MathProofs.HasseJump` once from fresh objects on the pushed head, one build per worktree. Recheck all `verify-20261227a` diagnostics. Preserve the build, audit and fresh kernel replay logs. Repeat the prohibited-marker scan and inspect the explicit axiom reports and all imported-declaration sweeps. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Run `HasseJumpSolutionAudit` and its fresh kernel replay, including the power cutoffs and their two branches.
2. Run the [joint modules in order](#tranche-62-checks) with the pinned PR #194, current #196 objects first and fresh scratch. Run `JumpStarAudit` and its fresh kernel replay, including both diameter-five consequences and both carries.
3. Run `HasseJumpAudit` and its fresh kernel replay. In `WeightedIndexAudit` inspect preservation of every tie, zero debit at both children, the rejection cell, full and overlong prefixes, both matrix round trips and every size and time bound. Check the singleton, synthetic multiplicities, reversed panel, permuted leaves and ignored diagonal. Keep any partial audit result separate from the full library result.
4. [Render and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) including `sec:weighted-index`, `thm:weighted-index` and all earlier changes pending since tranche 42. Refresh the PDF and digests together.

## Tranche 67

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The fetched base was `5206b75fc0475e4818c28de728a4c1d38148b815`. The worktree was clean after the requested reset. The checkpoints went to the existing draft PR #196 branch `research/hasse-jump-treewidth`. See the [proof map](lean/docs/hasse-jump.md#tranche-67-drafts) and [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-67-draft).

| Gap | Status | Scope |
|---|---|---|
| G1 | Open for verification | The new machine criterion is for a complete ternary table, including failed keys. The solver, reports and costs still need bakkie. Exact width or one optimal tape within the proposed time on all orders remains open. |
| G2 | Open for joint verification | Exact binary reply lists and their decoding are charged for every counting reduction. The reductions for exact counts, residues and divisibility still need the pinned PR #194 and fresh joint checks. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | Matrix lookup lists now have a generation bound. The cardinality queries have a uniform degree after preparation. The full signed directory has a length obstruction on the tree machine. Generation of numerical packets in polynomial time at fixed palette, FPT expression finding and FPT algorithms for arbitrary weights remain open. The earlier clique-width, signed and conditional ETH results still await verification. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set. |

**G1.** [Output depth](lean/MathProofs/HasseJump/PacketDepth.lean) accounts for fixed program literals, pair construction, loops and list tails. [The full table criterion](lean/MathProofs/HasseJump/BagBankTime.lean) applies on any family of orders. With $U=(w+2)^{w+1}$ it equates a time polynomial in $U+n$ for a total tree program on that family with one exponent activating the exact branch on the whole family. [Absorption](lean/MathProofs/HasseJump/BagPowerGrowth.lean) removes the vertex polynomial in the necessary condition.

**G2.** [Binary digits](lean/MathProofs/HasseJump/CountingBinary.lean) replace the oracle's natural answer at the boundary. [The caller cost](lean/MathProofs/HasseJump/CountingBinaryCost.lean) includes both runs and the full code sizes of questions and replies with repeated tags and saved questions. The original reader runs on the genuine decoded transcript. [The joint result](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) is `JumpStar.Matrix.sharp_binary`. The bound does not pay for computing the counts inside the oracle.

**G4.** [The postorder machine](lean/MathProofs/HasseJump/AnnotationRouteTime.lean) prepares the masks and offsets from a vertex count, colour list and named tape. [Both inverse laws](lean/MathProofs/HasseJump/AnnotationMatrixSpec.lean) use this input and the appropriate prepared numerical packet. At the [largest occupied size](lean/MathProofs/HasseJump/AnnotationMaximum.lean) the selected matrix contains exactly the bumps of the returned minimum-jump list. Signed winners may have extra bumps in their realizing list. [The cardinality time bound](lean/MathProofs/HasseJump/AnnotationUniform.lean) uses a single degree across palettes. The signed degree may grow. [The directory lower bound](lean/MathProofs/HasseJump/WeightedLayout.lean) includes retained rows that fail the final test. The [tree-machine impossibility](lean/MathProofs/HasseJump/WeightedLineTime.lean) concerns writers emitting at least that many entries on the specified zero-weight lines. Smaller outputs and other algorithms remain possible.

| Commits | Contents |
|---|---|
| `c422f8fff`, `6bff8f669`, `4c3690d97` | Matrix replay, singleton tests, leaf tags and generation cost |
| `53ea94f2a`, `f3256b180` | Directory inclusion, depth, obstruction and named inputs |
| `5b2c4249d`, `624458bec` | Matrix operations, largest column and cardinality cost |
| `0067f5cbb`, `4055b4df3` | Exact-width table criterion and explicit proof terms |
| `80252caa0`, `791b25569` | Binary answer lists, joint reduction and three audit paths |
| `8c521ad2d`, `e291e190b`, `b20200b2e` | TeX, output checks, proof map and replay notes |

### Tranche 67 checks

**UNVERIFIED.** No Lean invocation, builds, installs or paper rendering ran on xanthe. The last completed library audit covers tranche 21. The [tranche 57 repairs](#tranche-57) after `verify-20261227a` still need a fresh build. The Lean, TeX and Python sources are at `e291e190bd659e165b37c6d43dac6ca44ce7174b`. The Lean toolchain and Lake manifest match PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 189 with 138 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 205 explicit axiom queries, 23 examples, five execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 173 with 80 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 20 joint proofs | 20 explicit axiom queries, 11 examples, one execution block and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 645 with 593 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 3,213 explicit axiom queries, 233 examples, 65 execution blocks and the sweep |

The source import walk reached **698 distinct Lean files** including all three roots and the pinned companion. It found no cycles. All 23 changed Lean files were reachable and had balanced delimiters. Scanning outside comments and strings found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The full audit pairs `#check` and `#print axioms` for the 134 public declarations in the 18 new modules. The focused audit pairs 22 of these. The joint audit queries both `binary_cost` and `sharp_binary`. The TeX has balanced braces and environments, 119 distinct labels and 282 resolved references. All 42 declarations cited in the new sections have both queries.

**All 67 Python replays exited zero** under Python 3.14.4 on xanthe with `python3 -B`, assertions enabled and default arguments. The sequential sweep started at `6bff8f669` and covered all 66 scripts then present. The only subsequent Python change was the addition of the output replay. Both new files also passed separately in final form.

* [Matrix replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_routes_replay.py) compared 1,006 masks and 106 offsets on 22 terms. It ran 24,852 matrix scans and 463 round trips across size classes and signed winners. Prefix counts came from enumeration.
* [Output replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_output_cost_replay.py) checked 3,451 bank cells including 493 failures, 23 actual reply occurrences, 1,028 integer tests up to 1,684 bits and 21,549 register witnesses on 15 named lines. The replay converts list bags back to tuples for the existing cell validator. These are [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-67-replays). They do not verify Lean, execute the encoded tree programs or establish asymptotic bounds.

| File | SHA-256 |
|---|---|
| [Matrix replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_routes_replay.py) | `138330691be26811739e40190dbd48c1ba972be2d73ecfebbf118e6461ff8e02` |
| [Output replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_output_cost_replay.py) | `5b7e4b4a171d8a967b64d9b07956c40e1adb8061ecef5f9a7ef6f3b8475a2f63` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 67 | `7dbe13a2d08cc92a90d3aa9aca7ed811481e0d2584b815402645e6234975a915` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [tranche 64 commands](#tranche-64-checks) with these new import counts. Retain the [tranche 66 checks](#tranche-66-checks). Use Lean 4.35.0 with `-M49152` throughout, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and one fresh build of `MathProofs.HasseJump` per worktree at the pushed head. Recheck all `verify-20261227a` diagnostics. Save build, audit and fresh kernel replay logs. Repeat the source scan and inspect every explicit axiom report and imported-declaration sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. In `BankTimeAudit` check literal and loop costs, full bank lengths 1 and 9, absorption and both directions of the family criterion.
2. Run the [joint modules in order](#tranche-62-checks) with the pinned PR #194, current #196 objects first and fresh joint scratch. Run `JumpStarAudit` and `leanchecker --fresh -v JumpStarAudit`. The guard expects 123 current, 30 companion and 20 joint modules. Inspect the full tagged lists, time on genuine answers, precomposition and all previous residue and divisibility controls.
3. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. In `MaterializationAudit` and `RouteReplay` check zero and padded digits, duplicate colours, repeated paints and links, child order, missing and trailing bits, the empty expression and the zero-weight lines. Inspect both matrix round trips, exact bumps at the top size, the uniform degree, ledger inclusion and the explicit directory length hypothesis. Report partial audit outcomes separately.
4. [Render and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) including `sec:bank-time`, `sec:matrix-routes`, `thm:directory-time`, `sec:binary-replies` and all earlier changes pending since tranche 42. Refresh the PDF and digests together.

## Tranche 68

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** The worktree was clean after fetching and resetting to `71307b0eb3f29bb0bd086ebffc0f11b524d548e9`. Checkpoints went to the existing draft PR #196 branch `research/hasse-jump-treewidth`. See the [proof map](lean/docs/hasse-jump.md#tranche-68-drafts) and [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-68-draft).

| Gap | Status | Scope |
|---|---|---|
| G1 | Open for verification | The table criterion now allows any width-dependent factor. The automatic solver, reports and cost proofs await a fresh build. Computing exact width or one minimum-width tape within the proposed bound on all orders remains open. |
| G2 | Open for joint verification | Exact binary transcripts have a linear code size bound. Running the counter is charged under an FPT hypothesis. The joint counting, residue and divisibility reductions still need the pinned PR #194 and fresh checks. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | Direct cardinality queries bypass packet preparation at each fixed palette. The new solver recovers the order and checks the optimum index. A uniform FPT bound for this construction, polynomial generation of the shared packet at fixed palette, FPT expression finding and general signed-weight FPT algorithms remain open. Earlier clique-width and conditional ETH results still await verification. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set. |

**G1.** [BagBankFPT](lean/MathProofs/HasseJump/BagBankFPT.lean) permits a different polynomial and program on each fixed-width slice. The tree-machine depth bound forces an exponent activating exact search throughout each slice, hence a bound on order size there. Conversely a size bound gives degree zero in every model for the same total writer. Antichains rule out FPT writing of even arbitrary banks matching the required list length on just these width-zero inputs.

**G2.** [CountingOracleCost](lean/MathProofs/HasseJump/CountingOracleCost.lean) charges a tagged list map for any coded answer. [CountingBinaryRun](lean/MathProofs/HasseJump/CountingBinaryRun.lean) bounds the code of every genuine binary transcript by twice the question list code. Under the FPT hypothesis on a counter returning only the answer digits, the two runs include all calls, every repeated tag and question, decoding and source recovery. [JumpStarCounting](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) gives `JumpStar.Matrix.sharp_binary_run` for every source in the project's bounded clause width definition of #W[1]. Existence of the counter is a hypothesis.

**G4.** [The direct scan](lean/MathProofs/HasseJump/AnnotationDenseTape.lean) multiplies binary rows and [regroups them](lean/MathProofs/HasseJump/AnnotationDenseGrid.lean) over a fixed report set and sizes zero through $n$. [Stack growth](lean/MathProofs/HasseJump/AnnotationDenseTime.lean) bounds all tape prefixes. [The matrix interface](lean/MathProofs/HasseJump/AnnotationDenseSpec.lean) agrees with the prepared cardinality interface on valid full terms. [The checked solver](lean/MathProofs/HasseJump/AnnotationDenseAnswer.lean) takes the vertex count, a list covering the palette, the named tape and a binary index. It rejects cycles or out-of-range indices. On success it returns the jump number, the matrix at that index and a minimum-jump list with exactly those bumps. Indices enumerate distinct maximum-cardinality feasible selections in annotation order. Several lists can have the same bump matrix. The finite transition tables and program may depend on the palette size.

| Commits | Contents |
|---|---|
| `081c12220`, `e14e05c44` | Width slices, binary mail and counter execution |
| `c93b4a68a`, `4ad0df862` | Binary ledger operations, regrouping, primitive costs and two replays |
| `0367fda39`, `20dfe51b5` | Direct scan, fixed finite lookup and prefix cost bounds |
| `1256a80ed`, `bf4c3182c` | Histogram, matrix operations, joint counting result and audit integration |
| `3b4080894`, `de44beaa3` | Checked optimum solver, audit and recovery replay |
| `400e34d1d`, `a0a50a149`, `d963986a8` | TeX, proof map, replay notes, explicit witnesses and palette assumptions |

### Tranche 68 checks

**UNVERIFIED.** No Lean invocation, build, installation or paper render ran on xanthe. The last completed library audit covers tranche 21. The [repairs following the failed `verify-20261227a` run](#tranche-57) still need verification. The Lean, TeX and Python sources are at `d963986a80e727504118a9aafeba3d6e09e03f2e`. The toolchain file and Lake manifest match PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 190 with 139 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 220 explicit axiom queries, 25 examples, six execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 174 with 81 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 20 joint proofs | 31 explicit axiom queries, 13 examples, one execution block and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 658 with 606 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 3,366 explicit axiom queries, 241 examples, 67 execution blocks and the sweep |

The import walk reached **711 distinct Lean files** including all three roots and the pinned companion. It found no cycles. All 19 changed Lean files were reachable and had balanced delimiters. Scanning outside comments and strings found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The full audit pairs `#check` and `#print axioms` for all 153 new public library declarations. The focused audit pairs the 15 G1 declarations. The joint audit pairs the ten G2 declarations and `sharp_binary_run`. The TeX has balanced braces and environments, 125 distinct labels and 291 resolved references. All 47 declarations cited in the three new subsections have both queries in the audit roots.

**All 69 Python replays exited zero** under Python 3.14.4 on xanthe with `python3 -B`, assertions enabled and default arguments. The sequential sweep covered all scripts. The only Python file subsequently expanded was the direct scan replay. Its final version also passed separately.

* [Bank and mail](research/reports/2026-11-29-hasse-jump-treewidth/jump_bank_mail_replay.py) checked 9,841 antichain cells with 7,537 failures, 32 sampled depth bounds, 408 lifted orders, 1,226 tagged occurrences in four batches and 325 factorial and digit controls.
* [Direct scan](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_dense_replay.py) checked 460 prefix histograms and 2,012 node grids on nine terms, plus 32 shorter precision runs. It passed 18 optimum round trips including two nonzero indices and rejected 32 out-of-range indices and one cycle. The replay uses reachable reports plus a zero row, skips zero factors and uses masked Python integers. These [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-68-replays) do not run the coded tree programs, verify Lean or prove time bounds.

| File | SHA-256 |
|---|---|
| [Bank and mail](research/reports/2026-11-29-hasse-jump-treewidth/jump_bank_mail_replay.py) | `0e5700ea49f73562eae77c3531bbc5b588d97f946a41338a1da61f09a64f4d8e` |
| [Direct scan](research/reports/2026-11-29-hasse-jump-treewidth/jump_annotation_dense_replay.py) | `4a67b45f63c8bd1db0e3cfa6347fc7e4b0df2a0bafb297482e9b7b8f96902465` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 68 | `f834c8540a4f9bd5030e14793b799d97bde13ad66ca67b35684d803f0edcf6b2` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [tranche 64 commands](#tranche-64-checks) with the new counts above and retain the [tranche 67 checks](#tranche-67-checks). Use Lean 4.35.0 with `-M49152` throughout, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and one fresh build of `MathProofs.HasseJump` per worktree at the pushed head. Recheck all diagnostics from `verify-20261227a`. Save the build, audit and fresh kernel replay logs. Repeat the source scan and inspect every explicit axiom report and imported-declaration sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Record partial outcomes separately.

1. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Inspect `WidthSliceAudit`, including the three-vertex antichain bank of length 27, the slice-to-total construction and the contradiction on width zero. Check that the lower bound concerns explicit output.
2. Use the [joint module order](#tranche-62-checks) with the pinned PR #194, current #196 objects first and fresh joint scratch. Run `JumpStarAudit` and `leanchecker --fresh -v JumpStarAudit`. The guard expects 124 current, 30 companion and 20 joint modules. Check `BinaryMailAudit`, the factorial and matrix inequalities, repeated questions, the cost on genuine replies and the conditional `sharp_binary_run`.
3. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Check `DenseTapeAudit` and `TapeOnlyAudit`, including zero precision, collisions, modular overflow, repeated colours, a padded zero index and the solver cost. Inspect the scoped codes, arbitrary starting stack and offset, order of the two panels, prefix size estimates, exact root counts, matrix round trips, cycle and range failures and exact bumps at the largest size.
4. [Render and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:bank-slices`, `sec:binary-run`, `sec:dense-tape` and all earlier changes pending since tranche 42. Refresh the PDF and digests together.

## Tranche 69

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched the PR ref and its branch, reset to `062f3a90e95bf6b6013eaa90bb012ab267417716` and confirmed a clean worktree before editing. Checkpoints went to the existing draft PR #196 branch `research/hasse-jump-treewidth`. See the [proof map](lean/docs/hasse-jump.md#tranche-69-drafts), [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-69-draft) and [replay details](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-69-replays).

| Gap | Status | Scope |
|---|---|---|
| G1 | Open for verification | The automatic solver, reports and costs still await a fresh build. The exact branch now works on the nonisolated vertices. Computing exact width or a single minimum-width tape in the proposed time on all orders remains open. |
| G2 | Open for joint verification | The draft charges binary output at both counting interfaces. Running a counter requires the FPT hypothesis. The joint exact counting, divisibility and residue reductions need fresh checks with pinned PR #194. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | With palette data supplied or hardwired the numerical queries have a common polynomial degree. Uniform FPT still requires a machine generating correct data from the palette size. Polynomial generation of the shared packet at fixed palette, FPT expression finding and arbitrary signed-weight FPT algorithms remain open. The earlier clique-width and conditional ETH claims still await verification. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set. |

**G1.** [Minimum width](lean/MathProofs/HasseJump/BagActiveMinimum.lean) uses original vertex names and a table of $3^m$ cells for the $m$ vertices incident to covers. Every isolate adds a singleton tip and an empty fork. The [guarded solver](lean/MathProofs/HasseJump/BagActiveCutoffCost.lean) retains every earlier exact case and the automatic time bound. [Table emission](lean/MathProofs/HasseJump/BagActiveFPT.lean) on a family is FPT on the tree machine exactly when $3^m\le h(w)(n+1)^e$ at width $w$, for a common exponent $e$. This suffices for exact joint recovery in every model. [Matchings](lean/MathProofs/HasseJump/BagActiveMatching.lean) force exponential output for this table even at width at most one. This lower bound applies only to explicit output of that length.

**G2.** [The writer](lean/MathProofs/HasseJump/CountingEncodeTime.lean) runs in time polynomial in the leaf’s bit length plus a supplied width. [The two interfaces](lean/MathProofs/HasseJump/CountingEncodeEnds.lean) compute sufficient widths from the order size and the variable count in a parsimonious formula. [The combined run](lean/MathProofs/HasseJump/CountingEncodeRun.lean) returns the tagged replies and the source digits together. [JumpStarEncode](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarEncode.lean) specializes this to the bounded clause width counting class. Recovery on genuine binary replies is charged even without a counter assumption.

**G4.** [The directory](lean/MathProofs/HasseJump/AnnotationGenerate.lean) is a concrete list construction from the palette alone. [The simulation](lean/MathProofs/HasseJump/AnnotationAgreement.lean) permits arbitrary injective numbering, reordered lists and repeated colours. [The query proofs](lean/MathProofs/HasseJump/AnnotationReaderSpec.lean) recover the path order from the full named expression, count selections, rank and seek, reject cycles and bad optimum indices, and recover the jump number, an exact bump matrix and an optimal list. The indices distinguish maximum-cardinality feasible selections. Several lists can realize the same selection. [The cost proof](lean/MathProofs/HasseJump/AnnotationReaderTime.lean) charges a single call to any correct generator running in the model. `generate_good` proves a property of a Lean function. It supplies no `M.Runs` witness.

| Commits | Contents |
|---|---|
| `4d003091de`, `4ccd464a29`, `c4b8b9c62e` | Reindexing, digit writer and incident-vertex search |
| `4d0ad8c838`, `fd98dd1f52`, `ae53f4552e` | Interpreter, simulation, both counting interfaces, joint theorem and digit replay |
| `515564b3ff`, `7201b26fd0`, `48b901f394` | Common degree, conditional generator cost, guarded width search, active replay and concrete table construction |
| `21599e63e4`, `0f0752ee73`, `4371c2d670` | FPT criterion, matching obstruction, reader replay, audit roots and TeX |
| `329d2d5f80`, `154a4672ed`, `19895ea3bf` | Explicit proof arguments and namespace qualifications by inspection, paper and replay notes, proof map |

### Tranche 69 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render ran on xanthe. The last completed library audit covers tranche 21. The [repairs following the failed `verify-20261227a` run](#tranche-57) still need a fresh build. The Lean, Python and TeX sources are at `329d2d5f80d889e85bd1f07b7657e0b3c3e245f8`. The toolchain file and Lake manifest match PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 201 with 150 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 303 explicit axiom queries, 27 examples, seven execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 180 with 86 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 21 joint proofs | 58 explicit axiom queries, 15 examples, two execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 687 with 635 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 3,613 explicit axiom queries, 247 examples, 70 execution blocks and the sweep |

The static import walk reached **741 distinct Lean files** including the three roots and the pinned companion. It found no cycles. All 37 changed Lean files were reachable and had balanced delimiters. The scan outside comments and strings found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The full audit pairs `#check` and `#print axioms` for all 247 new public library declarations. The focused audit pairs all 83 G1 declarations. The joint audit pairs all 26 G2 library declarations and `JumpStar.Matrix.sharp_word`. The TeX has balanced braces and environments, 132 distinct labels and 299 resolved references. All 68 declaration citations in the new subsections have both queries.

**All 72 Python replays exited zero** on xanthe under Python 3.14.4 with `python3 -B`, default arguments and assertions enabled. The sequential run covered 71 scripts including the new width and digit checks. The numerical reader replay passed separately.

* [Active search](research/reports/2026-11-29-hasse-jump-treewidth/jump_active_replay.py) checked 201 orders, 1,127 width probes, 5,079 rounds, 331,879 cells and 620 cutoff controls. All 1,354 literal comparisons through three incident vertices agreed. Larger tables use compatible pairs.
* [Binary output](research/reports/2026-11-29-hasse-jump-treewidth/jump_encode_replay.py) checked 4,128 boundary values through 2,049 bits with 12,384 sufficient and 8,253 short widths. The two interfaces covered 1,225 tagged occurrences across 408 lifts and 7,605 weighted formulas, including 3,584 zero counts.
* [Numerical directories](research/reports/2026-11-29-hasse-jump-treewidth/jump_reader_replay.py) checked 9,460 frames and 1,928 histograms across four shuffled directories at one and two colours. The script uses all panels, reachable reports and transitions on a small corpus, omits zero entries and uses masked integers. These finite checks do not run the cost-model programs, verify Lean or prove time bounds.

| File | SHA-256 |
|---|---|
| [Active search](research/reports/2026-11-29-hasse-jump-treewidth/jump_active_replay.py) | `7c81a30e812a10e71ef77ea072ebbe9c9825990e22a21bbb455f977269a0f2b3` |
| [Binary output](research/reports/2026-11-29-hasse-jump-treewidth/jump_encode_replay.py) | `14bd77d25a6d00907ca1b895cb9dac4c64a4742a095d08b76e3d1e1bd7026241` |
| [Numerical directories](research/reports/2026-11-29-hasse-jump-treewidth/jump_reader_replay.py) | `50710547bccaa96ed1d34174cad5aabbc5d16b376db3bb2a76ba2ec29014303c` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 69 | `5b7b6b273ab922622ddcf01aa2abfee284ece77407a7173926e782b07700735b` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [tranche 64 commands](#tranche-64-checks) with the new joint order below and retain the [tranche 68 checks](#tranche-68-checks). Use Lean 4.35.0 with `-M49152` throughout, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and one fresh build of `MathProofs.HasseJump` per worktree at the pushed head. Recheck every diagnostic from `verify-20261227a`. Use fresh scratch and `--trust=0 -DwarningAsError=true` for the audits. Save build, audit and kernel replay logs, with partial results recorded separately. Repeat the source scan and inspect every explicit axiom report and imported-declaration sweep. Allow only `propext`, `Classical.choice` and `Quot.sound`.

1. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Inspect `ActiveWidthAudit`, including the one-cell table and seven records on the three-vertex antichain. Check the empty boundary, reconstruction, the budget on both branches, common exponent and the matching obstruction.
2. Use the [joint setup](#tranche-55-checks) with pinned PR #194 and current #196 objects first. Compile the following modules in order in fresh joint scratch and run `leanchecker --fresh -v JumpStarAudit`. The guard expects 129 current, 30 companion and 21 joint modules. Inspect `WordOutputAudit`, both computed widths, the caller’s charge on genuine mail, the single transcript run and `sharp_word`.

   ```text
   JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
   JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
   JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
   JumpStarTruthTable JumpStarTranscript JumpStarShared JumpStarCounting
   JumpStarEncode JumpStarFormula JumpStarResidues JumpStarResidueCost JumpStarAudit
   ```

3. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Check `PaletteReaderAudit`, especially the domain enumeration, both directions at a fork, collisions, default lookups, underflow, agreement on typed inputs, common degree and the remaining generator hypothesis. Use the small lookup controls for execution. The full directory grows too quickly to materialize.
4. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:active-width`, `sec:word-output`, `sec:palette-reader` and the earlier changes pending since tranche 42. Refresh the PDF and digests together.

## Tranche 70

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched `research/hasse-jump-treewidth`, reset the designated worktree to `01130c332e96223a298b1a4e225ed087e2e42df2` and confirmed clean status before editing. All checkpoints went to draft PR #196. See the [proof map](lean/docs/hasse-jump.md#tranche-70-drafts), [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-70-draft) and [finite controls](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-70-replays).

| Gap | Status | Result and remaining work |
|---|---|---|
| G1 | Open for verification | The component search uses time polynomial in $3^b+n$ at largest component size $b$. The automatic solver now includes every matching among its exact cases. Exact width or a single minimum-width decomposition in the proposed time on all inputs remains open. |
| G2 | Open for joint verification | The reduction now asks individual binary positions. Caller costs are independent of a counter hypothesis on genuine replies. An FPT target digit solver is assumed for the full FPT run. The joint arguments need fresh checks with PR #194. |
| G3 | Closed earlier | Counting implication at Hasse treewidth. |
| G4 | Partial | The generator hypothesis of tranche 69 has a proposed machine proof. The draft includes generation in the uniform FPT cost of direct cardinality queries. Efficient preparation of the shared packet, finding expressions in FPT time and arbitrary signed weights remain open. Earlier expression and conditional ETH results await verification. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set. |

**G1.** [Component labels](lean/MathProofs/HasseJump/BagBlocksRows.lean) are the greatest names reachable in the looped undirected Hasse graph. The [first split](lean/MathProofs/HasseJump/BagBlocksSplit.lean) of each nonempty component has an empty right region. One fork connects the left child to the remaining suffix, keeping exactly $2n+1$ records. [The table](lean/MathProofs/HasseJump/BagBlocksFPT.lean) has $n+1+\sum_{i<n}3^{b_i}$ cells, counting unused labels of size zero and all repetitions. On the tree machine its FPT emission criterion is $3^b\le h(w)(n+1)^e$. [The guard](lean/MathProofs/HasseJump/BagBlocksGuardCost.lean) compares $3^b$ to nine times the preceding allowance by repeated division. Both branches are charged. The returned width never exceeds that of the previous guarded solver.

**G2.** [A position](lean/MathProofs/HasseJump/CountingPosition.lean) adds only its bit length to the size. Clamp the index to the length of the digit list before reading. [The converse](lean/MathProofs/HasseJump/CountingScan.lean) uses a computed sufficient width to enumerate all required decisions at the original parameter. [The joint reduction](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarPosition.lean) has at most $Q$ calls, at most $Q(2Q+5)$ code size for the questions and at most $4Q$ for the padded tagged replies, where $Q$ is the original tagged batch code size. Each position gets its own instance copy. The number of calls can grow with the input. [The combined run](lean/MathProofs/HasseJump/CountingBitRun.lean) returns the transcript and canonical source digits.

**G4.** The [palette lists](lean/MathProofs/HasseJump/AnnotationExpand.lean) are generated by folds and products in the unchanged cost model. [Comparison](lean/MathProofs/HasseJump/AnnotationCompare.lean) reads lists as sets and natural colours modulo positive $k$. This handles unsorted transition results with repeated entries. [The fork](lean/MathProofs/HasseJump/AnnotationSplice.lean) reads old labels and clears slots using the outer occupied list. [Tabulation](lean/MathProofs/HasseJump/AnnotationFill.lean) gives the precise directory of tranche 69, including address order. [`Wire.generate_runs`](lean/MathProofs/HasseJump/AnnotationUniformReader.lean) uses a fixed value at zero and the numerical algorithm on positive palettes. `uniform_queries` charges generation once before each complete query. `uniform_solver` gives one implementation agreeing with the earlier solver for every positive palette. The generator's cost depends only on $k$ and can be enormous. The semantic results still require valid full named expressions and a covering list of colours. Indices distinguish selections. Different optimal lists can share an index.

| Pushed commits | Contents |
|---|---|
| `5558a1495a`, `5ef85df166`, `00db1bc224` | Position reading and reconstruction, component search, list domains and address comparison |
| `96b4895d38`, `f8c1599bc9`, `c3e8ece4bc` | Joint digit theorem, numerical transitions, directory cost, uniform queries, audit roots and replays |
| `13d2441ce1`, `fdedfde798`, `543f82b04f` | Explicit marking levels, paper subsections and automatic component guard |
| `180014b2b2`, `7b7c8d1967` | Proof map and replay notes, explicit deduplication and typed scan environments |

### Tranche 70 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render ran on xanthe. The last completed library audit covers tranche 21. The [repairs following the failed `verify-20261227a` run](#tranche-57) remain pending. The Lean, Python and TeX sources are at `7b7c8d19673f5ba3262c6c199dd7a252473bdde8`. The toolchain file and Lake manifest agree with PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 214 with 163 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 386 explicit axiom queries, 30 examples, eight execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 186 with 91 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 22 joint proofs | 92 explicit axiom queries, 17 examples, three execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 725 with 673 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 3,967 explicit axiom queries, 254 examples, 73 execution blocks and the sweep |

The source import walk reached **780 distinct Lean files**, including the three roots and the pinned companion, with no cycles. All 43 changed Lean files were reachable and had balanced delimiters. Outside comments and strings the scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or explicit axiom declarations. The full audit pairs `#check` with `#print axioms` on 354 new public library declarations, comprising 83 G1, 33 G2 and 238 G4 declarations. The focused audit pairs all 83 G1 declarations. The joint audit pairs the 33 G2 declarations and `JumpStar.Matrix.sharp_position`. The TeX has balanced braces and environments, 139 distinct labels and 309 resolved references. The 80 declaration citations in the new subsections have both queries.


**Finite controls on xanthe.** **All 75 Python replays exited zero.** The three new replays also passed individually. The sequential sweep used Python 3.14.4 with `python3 -B`, default arguments and assertions enabled. The guard was added to the component replay after that script passed in the sweep. The expanded script passed separately. These comparisons do not execute Lean or prove machine bounds.

* The [component replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_blocks_replay.py) tested 240 orders, including 214 disconnected orders, at 1,421 width probes. It checked 621,499 cells over 9,091 rounds, with 816 literal comparisons, 234 independent whole-graph width checks and nine matching controls. In 720 guard tests at degrees zero through two the fallback ran 186 times. The component branch ran in 46 cases where the earlier test would have skipped exact search. A fallback can also produce the exact width.
* The [position replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_position_replay.py) checked 30,682 probes on 1,052 values including 3,156 large-index probes up to 4,097 bits. Four batches from 408 lifts had 1,226 occurrences and 116,970 positions, including 111,952 padding positions. Of 8,201 formula controls, 5,103 had zero count.
* The [palette replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_wire_replay.py) compared lists with sparse sets for one through three colours on 36 leaves, 15 merges, 45 rewrites and 375 forks. It checked eight controls for the use of old labels and 142 address lookups including 12 misses. The controls used small report pools.

| File | SHA-256 |
|---|---|
| Component replay | `f212f1e8e6f836501632be8ad10d294b2ed8c13ac48567ca858431e6e10fea4a` |
| Position replay | `f7cc16f37863a1cc536a7b741af76852e45192a7af0d5fb931b7230c4d56d8ac` |
| Palette replay | `acf945fc2209627f9abc2f8780349db50629e91b64aa1cd5a1e1b58b8ba9c5fc` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 70 | `a26966bc1729a4cc8f73400e7e84dc884d59d504a1705b7159e4c54ee0bbbaa5` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [build and audit commands](#tranche-64-checks) with Lean 4.35.0, `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Retain the [tranche 69 checks](#tranche-69-checks) and use the new joint order below. Compile audits with `--trust=0 -DwarningAsError=true` into fresh scratch on `LEAN_PATH`. Save build, audit and kernel logs separately. Repeat the marker scan and inspect all `#print axioms` results and import sweeps for dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

1. Build `MathProofs.HasseJump` from fresh objects at the pushed head, once per worktree. Revisit every diagnostic from `verify-20261227a`. Record any focused result separately from the full build.
2. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. In `ComponentWidthAudit` check the single key on the empty order and 13 keys on three isolates. Inspect the $2n+1$ tape invariant, exact matching case, threshold boundaries and both branches of the automatic solver.
3. Follow the [joint setup](#tranche-55-checks) with PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`, current #196 objects first and fresh joint scratch. Compile the 22 proofs and audit in this order, then run `leanchecker --fresh -v JumpStarAudit`. Inspect `PositionAudit` and `JumpStar.Matrix.sharp_position`, including the computed widths, zero padding, large positions and charges for repeated instances.

   ```text
   JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
   JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
   JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
   JumpStarTruthTable JumpStarTranscript JumpStarShared JumpStarCounting
   JumpStarEncode JumpStarPosition JumpStarFormula JumpStarResidues
   JumpStarResidueCost JumpStarAudit
   ```

4. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Inspect `GeneratedPaletteAudit`, nested `Ops.lift` and `Matches.store`, comparison and deduplication, `fill_eq`, `generate_runs` at zero and positive palettes, `uniform_queries` and `uniform_solver`. Exercise small masks and the selected pair before and after linking. Avoid materializing the entire directory.
5. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:component-width`, `cor:component-guard`, `sec:count-position`, `sec:palette-machine` and all other changes since tranche 42. Refresh the PDF and digests together.

## Tranche 71

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched `research/hasse-jump-treewidth`, reset the designated worktree to `c9d0e598addd5e6859e0d931c86db2a727bb116d` and confirmed clean status before editing. Pushed the checkpoints to draft PR #196. See the [proof map](lean/docs/hasse-jump.md#tranche-71-drafts), [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-71-draft) and [finite controls](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-71-replays).

| Gap | Status | Result and remaining work |
|---|---|---|
| G1 | Partial | Exact width in XP time and more exact cases at the earlier automatic time bound. Finding one minimum-width decomposition within that bound on every order remains open. |
| G2 | Open for joint verification | The caller has a proposed cost bound on every Boolean reply tape. Correctness requires genuine answers. A full FPT run assumes an FPT target digit solver. |
| G3 | Closed earlier | Counting implication at Hasse treewidth, unchanged. |
| G4 | Partial | The cost of preparing a reusable dense grid program includes generating the directory. Efficient compilation of the previous sparse and signed formats, FPT discovery of minimum expressions and arbitrary signed weights remain open. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set, unchanged. |

**G1.** [Two boundaries](lean/MathProofs/HasseJump/BagSlicesKeys.lean) specify an interior by one component after the earlier deletion and a suffix of component labels after the current deletion. The [split](lean/MathProofs/HasseJump/BagSlicesSplit.lean) takes the first remaining component, removes its forest maximum and provides both child keys. One passing tape per key suffices over $n+1$ rounds. With cutoff $L$ the failed trials count $\min(w,L+1)$. When $w\le L$ the tape has $2n+1$ records at minimum width. The [unconditional search](lean/MathProofs/HasseJump/BagSlicesTime.lean) uses $L=5(t_*+1)$ from the automatic guess. The [adaptive solver](lean/MathProofs/HasseJump/BagSlicesAdaptive.lean) chooses this limit or $K$ for fixed $K,d$, retaining the earlier exact cases and time bound. It is exact if $w\le K$ or $n+1\le(w+6)^d$. On the tree machine [`writer_iff`](lean/MathProofs/HasseJump/BagSlicesWriter.lean) characterizes families on which writing the entire final table, repetitions included, fits a polynomial in $(w+2)^{w+1}+n$. The criterion is $w\le K$ or $n+1\le(w+2)^d$ throughout the family for some fixed $K,d$. It applies only to this output.

**G2.** [Tagged replies](lean/MathProofs/HasseJump/CountingMail.lean) are reduced immediately after decoding each digit list. This charges arbitrary mail with its actual size, avoiding unary storage of a large decoded value. For [untagged rows](lean/MathProofs/HasseJump/CountingTapeCost.lean) the caller regenerates each address from the source and samples with two index-bounded reads. Missing bits default to false. No supplied length enters this bound. For source question code size $Q$, [`JumpStar.Matrix.sharp_tape`](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarTape.lean) gives at most $Q$ nonadaptive bit questions, position code size at most $Q(2Q+5)$ and internal mail size at most $4Q$ for every tape. [`tape_run`](lean/MathProofs/HasseJump/CountingTapeSolve.lean) supplies the conditional execution.

**G4.** [Gate emission](lean/MathProofs/HasseJump/AnnotationGates.lean) resolves transitions and both panel words while the directory is available. [Stack simulation](lean/MathProofs/HasseJump/AnnotationGateSpec.lean) includes repeated keys and missing frames. The [packet](lean/MathProofs/HasseJump/AnnotationGatePacket.lean) retains the grid, panel area, program, root tests, both address lists, path matrix and cycle test. [`build_time` and `all_batches`](lean/MathProofs/HasseJump/AnnotationGateBatch.lean) charge preparation including output size and one compilation per list of queries of one kind. The interpretation uses a positive palette, a covering colour list and a supplied named expression. A prefix evaluation serves many requested sizes. The indices distinguish selections, each of which may have several realizing extensions.

| Pushed commits | Contents |
|---|---|
| `ea7de758a7`, `6553f35a67`, `9599e30042` | Numerical gates, tagged digit recovery, stack simulation and finite gate replay |
| `fd45467c92`, `ff7e70bd33`, `4bff3539b5` | Boundary keys, gate generation and execution costs, exact tape and sampling |
| `d2878ef126`, `c1289e9eb8`, `a85e5451d9` | Total caller cost, automatic report, shared packet and conditional digit run |
| `c21500295b`, `b511849d11`, `dd25849f66` | XP and adaptive search, cutoff and tape controls, full table output criterion |
| `9a2ffb8aae`, `aee724b884`, `87a90af5fa` | Audit integration, TeX, proof map and replay notes |

### Tranche 71 checks

**UNVERIFIED.** No Lean command, build, installation or PDF render ran on xanthe. The Lean, Python, TeX and proof map are at `87a90af5fa46e15fdb0a458317547b309a3ce17d`. The last completed library audit covers tranche 21. The [repairs following the failed `verify-20261227a` run](#tranche-57) still await a fresh build.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 227 with 176 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 474 explicit axiom queries, 33 examples, nine execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 194 with 97 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 24 joint proofs | 131 explicit axiom queries, 19 examples, four execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 751 with 699 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 4,175 explicit axiom queries, 261 examples, 76 execution blocks and the sweep |

**Source checks.** The import walk reached 808 distinct Lean files across the three roots including the pinned companion, with no cycles. All 32 changed Lean files were reachable and had balanced delimiters. Outside comments and strings the scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom`. Toolchain and manifest matched the companion pin. The full audit pairs `#check` and `#print axioms` for 208 new public declarations across 26 library modules. The focused audit covers all 88 G1 additions. The joint audit covers the 35 G2 library additions and four joint additions. The other 85 library additions are G4. These are counts of queries in source. No audit command has run here. The TeX source had balanced braces and environments, 146 distinct labels and 320 resolved references. All 66 distinct declarations cited in the three new subsections have paired queries.

**Finite controls on xanthe.** All 78 Python replays exited zero under Python 3.14.4 with `python3 -B`, default arguments and assertions enabled. A sequential run covered the previous 75 scripts and the gate replay. The width and reply replays passed separately. These checks exercise finite models and do not validate the Lean proofs or asymptotic costs.

* The [width replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_slices_replay.py) checked 417 orders against elimination, 70 bank probes and 24 literal round comparisons. It counted 227,183 keys with 225,689 duplicates and checked 2,512 fixed and 3,753 adaptive cutoffs. Of the adaptive probes 3,268 took the exact branch and 485 fell back.
* The [reply replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_tape_replay.py) checked 63 tapes and 794,169 sampled cells, as well as 3,905 arbitrary digit rows. In 27 quotient controls, 18 altered replies changed the output.
* The [gate replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_gate_replay.py) checked 38,556 gates in 84 small packets over 3,404 comparisons and 16,869 frames. The star cases used a four-state directory, with 2,196 permutation comparisons and 36 rank round trips. No full palette was materialized.

| File | SHA-256 |
|---|---|
| Width replay | `beb965ed5035b5dfd97ff40eedfc54976880e93c668f9223e7e127ce55307b2c` |
| Reply replay | `64bbd7d8e12328cf8c2c317adb6bad1992c299b1d353c419d3cce610e50ff1b5` |
| Gate replay | `f48c56d850090f4bd061918ed4f87076411ba7b969a77378f0ff9a17e72c3d71` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 71 | `35857f3647992632e277cff0f779efc4716ce0123e967dadcee973fc76d7925d` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [build and audit commands](#tranche-64-checks) with Lean 4.35.0, `-M49152` throughout, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the new joint order below. Retain [earlier checks](#tranche-70-checks). Keep separate build, audit and kernel logs. Run the audits with `--trust=0 -DwarningAsError=true`, repeat the prohibited-marker scan and inspect every explicit axiom report and imported-declaration sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` from fresh objects at the pushed head, once per worktree. Retain the diagnostics from `verify-20261227a` and compare each with the new log. Record any focused result separately from the full build.
2. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Inspect `BoundaryWidthAudit`, including seven words, 16 singleton keys and the cutoff dropping from five to one at the tested threshold. Check the child boundaries, strict decrease, exact tape size, fallback and full table depth argument.
3. Use the [joint setup](#tranche-55-checks) with PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`, fresh joint scratch and current #196 objects first. Compile the 24 joint proofs and the audit in this order, then run `leanchecker --fresh -v JumpStarAudit`. Inspect `UntaggedTapeAudit`, dependent rewrites in `read_row` and `fill_tape`, both index charges and the solver hypothesis in `tape_run`.

   ```text
   JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
   JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
   JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
   JumpStarTruthTable JumpStarTranscript JumpStarShared JumpStarCounting
   JumpStarEncode JumpStarPosition JumpStarMail JumpStarTape
   JumpStarFormula JumpStarResidues JumpStarResidueCost JumpStarAudit
   ```

4. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Check both focused sections again and `GatePacketAudit` for repeated keys, distinct panel offsets and missing frames. Inspect `scan`, the offset and sheet size bounds, `build_time` and the single preparation in `all_batches`.
5. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper). Check `sec:boundary-width`, `thm:boundary-writer`, `sec:count-mail`, `sec:gate-packet` and all other changes since tranche 42. Refresh the PDF, page count, digests and status only after checking the results.

## Tranche 72

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched `research/hasse-jump-treewidth`, reset the designated worktree to `9586f2b46127ceb9b170947627758efc8925c0be` and confirmed clean status before editing. Pushed checkpoints to draft PR #196. See the [proof map](lean/docs/hasse-jump.md#tranche-72-drafts), [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-72-draft) and [finite controls](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-72-replays).

| Gap | Status | Result and remaining work |
|---|---|---|
| G1 | Partial | The largest component replaces the order size in the power test. The cost of a single minimum-width decomposition within the automatic time bound on every order remains open. |
| G2 | Open for joint verification | One decision list and one Boolean reply list suffice in the draft. The caller accepts any list and is correct on genuine replies. A complete FPT run assumes an FPT digit decider. |
| G3 | Closed earlier | Counting implication at Hasse treewidth, unchanged. |
| G4 | Partial | Signed batches from the order are FPT in the palette and maximum balanced biclique side in the draft. The palette alone for general signed weights, efficient compilation of the earlier sparse and signed formats and FPT discovery of minimum expressions remain open. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set, unchanged. |

**G1.** In the [key invariant](lean/MathProofs/HasseJump/BagDistrictKeys.lean) both words lie in one original component, with global thresholds. The [split](lean/MathProofs/HasseJump/BagDistrictSplit.lean) may change components when the current boundary is empty. Write $m$ for the largest component size, $n$ for the order size and $w$ for treewidth. The [exact search](lean/MathProofs/HasseJump/BagDistrictTime.lean) includes the power $(m+1)^{5(w+1)+1}$ in its cost. For fixed $K,d$, [guarded search](lean/MathProofs/HasseJump/BagDistrictRange.lean) returns an exact tape with $2n+1$ records if $w\le K$ or $m+1\le(w+6)^d$, within the automatic time bound. It preserves the earlier exact cases. On families, testing at one fixed degree always succeeds exactly when $(m+1)^{w+1}$ is polynomial in $(w+2)^{w+1}+n$. This also characterizes [writing the entire final list](lean/MathProofs/HasseJump/BagDistrictWriter.lean) on the tree machine within that polynomial allowance. With [arbitrary width dependence](lean/MathProofs/HasseJump/BagDistrictFPT.lean) the corresponding condition is $(m+1)^{w+1}\le f(w)(n+1)^e$. The necessity proofs count repeated output rows.

**G2.** [Offsets](lean/MathProofs/HasseJump/CountingLayout.lean) recover the original rows from one Boolean list. Missing bits give false and extras are ignored. [WordTable](lean/MathProofs/HasseJump/CountingWordTable.lean) separates written code from the target size and parameter bounds. For original batch code size $Q$, [`JumpStar.Matrix.sharp_flat`](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarFlat.lean) asks at most $Q$ untagged digit questions of total code size at most $Q(2Q+5)$. Caller time plus written output size is bounded in the source alone. The conditional execution retains both the Boolean list and the canonical source digits. [Substitution](lean/MathProofs/HasseJump/CountingReplace.lean) by a decision truth table gives the same interface exactly when that particular concatenation has FPT-bounded written size on actual sources. The forward direction is an explicit charge in the interface.

**G4.** For minimum undirected Hasse palette $k$ and maximum balanced biclique side $s$, put $p=k\max(1,s)$. The [width comparison](lean/MathProofs/HasseJump/CliqueBagSide.lean) gives $s\le w\le 3p-1$ using a deepest home bag and the [Gurski–Wanke bound](https://doi.org/10.1007/3-540-40064-8_19). Only the proof uses an expression. [`deliver_time`](lean/MathProofs/HasseJump/CliqueSignedExport.lean) charges running time plus written size of the packet and answers together by $C((3p+2)^{73(3p+1)}(D+1))^e$ for $D$ equal to vertex count plus weight and batch code sizes. The [checked operations](lean/MathProofs/HasseJump/CliqueSignedRead.lean) use row-major prefixes, full selection matrices and binary indices. Indices count distinct optimum required subsets. An extension realizing a subset may contain additional negative bumps. On a family, treewidth is bounded by a function of the palette exactly when the biclique side admits such a bound. In `palette_time` one machine and one degree work for every palette-dependent exclusion threshold.

| Pushed commits | Contents |
|---|---|
| `99bf1c540a`, `a72f6819ff`, `d4ea68fa64`, `f9287a5241` | Shared split, flat layout, local boundary invariant and recovery cost |
| `459776513b`, `5fd191386a`, `cf182669bb`, `cc262b98ad` | Signed replay, attachment, component search cost and cut interfaces |
| `0b19ee62b0`, `25d3bf2b14`, `cd9401cb3c`, `2cce36a6ba` | Flat reduction, upper width bound, joint theorem and component power test |
| `1267a7e58d`, `4370e4c347`, `724999cf7c`, `be0ab5b07b` | Flat replay, signed validation, substitution criterion, full table cost and width replay |
| `657372a859`, `9c60b661c3`, `2b734cbade`, `eb9af95147` | FPT output criterion, lower width bound, signed inverses and proof revisions |
| `b8e4baf42c`, `15bb7e6e0d`, `71f9c19792`, `f3ac2ce874` | Signed batch costs, same-degree guarantee, audits and reusable packet output |
| `bc729a17db`, `ed4258915d`, `86d5192ba7` | Extended signed controls, TeX, proof map and replay notes |
| `ca0b761374`, `2906096f93` | Palette-dependent exclusion criterion, common degree and paper corollary |
| `6798e35a1c` | Bakkie handoff and initial controls |

### Tranche 72 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render ran on xanthe. The Lean, replay, TeX and proof map sources are at `2906096f93f9b7139412f5699ba5dee6559e2c57`. The last completed library audit covers tranche 21. The [repairs following the failed `verify-20261227a` run](#tranche-57) still await a fresh build.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 240 with 189 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 552 explicit axiom queries, 36 examples, ten execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 201 with 103 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 25 joint proofs | 172 explicit axiom queries, 22 examples, five execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 779 with 727 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 4,376 explicit axiom queries, 271 examples, 79 execution blocks and the sweep |

**Source checks.** The import walk reached 837 distinct Lean files including all three roots and the pinned companion, with no cycles. All 35 changed Lean files were reachable with balanced delimiters. Outside strings and comments the scan found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom`. Toolchain and manifest matched the companion pin. The full audit pairs `#check` and `#print axioms` for 201 newly public library declarations across 28 new and two existing modules. The focused audit covers the 78 G1 additions including `Slices.parts`. The joint audit covers the 40 G2 additions and the separate joint theorem. G4 supplies the other 83 library additions. These are source counts. No axiom reports have yet been produced for the increment. The TeX had balanced environments and braces, 156 distinct labels and 333 resolved references. The three new sections cite 83 distinct declarations with paired queries.

**Finite controls on xanthe.** All 81 Python replays exited zero under Python 3.14.4 with `python3 -B`, default arguments and assertions enabled. The sequential run passed 80 of 80 in 1,300.1 seconds, including the first version of the biclique replay. The final expanded biclique replay and the district replay passed separately. These checks exercise finite models. They do not establish the Lean claims or the asymptotic bounds.

* The [district replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_district_replay.py) compared 283 width probes with elimination on 140 orders including 116 disconnected ones. It counted 1,699,039 keys including 1,681,836 repeats and checked 1,572 rounds. There were six literal full rounds and 18 literal distinct-key rounds. Among 780 guard tests, 413 met the component condition including 64 beyond the order-size condition. The large threshold tests were arithmetic only.
* The [flat replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_flat_replay.py) checked 341 shapes and 162,723 synthetic replies across 1,449,012 sampled cells. The seven counting batches included 433 occurrences, 49,621 positions, 98,388 subqueries and 429 empty sublists. Six of 15 quotient controls changed under altered answers.
* The [biclique replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_biclique_replay.py) checked 426 decompositions and 7,470 cuts with 408 small orders compared to elimination. The signed checks used test schedules from expressions over 184 orders, 736 templates, 53,967 distinct prefixes and 1,719 index round trips. Across 44 mixed batches they rejected 14,503 of 14,560 matrices and 88 of 202 index requests. The Lean machine chooses its own schedule.

| File | SHA-256 |
|---|---|
| District replay | `49984cda6874f1fc17f1c87b5b4554381eeb040cc7cf77a50d1aab7914d67fd3` |
| Flat replay | `ec59dc01e692a17a200898c75e3cb8def4206937ba046ed1d218ab1b133ac551` |
| Biclique replay | `75ccaf472b620b818b6aafe867597f178449fc4712451dcd5d6632ee7c0f17c9` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 72 | `e30c08143876504d3273ceffe2b37e568fcd514bc13bf0cc842d7e34f563b908` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [build and audit commands](#tranche-64-checks) with Lean 4.35.0, `-M49152` throughout, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the joint order below. Retain the [earlier checks](#tranche-71-checks). Keep separate build, audit and kernel logs. Run the audits with `--trust=0 -DwarningAsError=true`, repeat the prohibited-marker scan and inspect every explicit axiom report and imported-declaration sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once from fresh objects at the pushed head. Keep one build per worktree. Compare the diagnostics from `verify-20261227a` with the fresh log. Record any focused result separately from the full build.
2. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Inspect `DistrictWidthAudit` for 1, 20 and 81 keys on zero, one and two isolates at cutoff zero and for the transition from 26 to 27 at the power threshold. Check the left child's component change, local index bounds, adaptive fallback and full-list depth argument.
3. Use the [joint setup](#tranche-55-checks) with PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`, fresh joint scratch and current #196 objects first. Compile the 25 joint proofs and the audit in this order, then run `leanchecker --fresh -v JumpStarAudit`. Inspect `FlatListAudit` including empty rows and missing and surplus answers. Check `restore_time`, both charges in `recover`, `substitute_iff` and the solver hypothesis of `sharp_flat`.

   ```text
   JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
   JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
   JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
   JumpStarTruthTable JumpStarTranscript JumpStarShared JumpStarCounting
   JumpStarEncode JumpStarPosition JumpStarMail JumpStarTape JumpStarFlat
   JumpStarFormula JumpStarResidues JumpStarResidueCost JumpStarAudit
   ```

4. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Recheck both focused sections and inspect `BicliqueBatchAudit` for empty-order counts, invalid matrices and zero-padded indices. Review the root copies in `attach`, the sibling exclusion in `step`, the depth direction in `companions`, `member_iff`, `output_spec`, the uniform degree in `palette_time` and the independent written-size charge in `deliver_time`.
5. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper). Check `sec:district-width`, `thm:district-writer`, `sec:count-flat`, `cor:count-flat`, `sec:biclique-batch`, `lem:biclique-side`, `cor:biclique-palette` and all other changes since tranche 42. Update PDF, page count, digests and verification status after inspecting the results.

## Tranche 73

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched `research/hasse-jump-treewidth`, reset the designated worktree to `6d0e9da1c11117aed49499c848fd0522c1c70f22` and confirmed clean status before editing. Pushed checkpoints to the existing draft PR #196. See the [proof map](lean/docs/hasse-jump.md#tranche-73-drafts), [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-73-draft) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-73-replays).

| Gap | Status | Result and remaining work |
|---|---|---|
| G1 | Partial | The draft charges exact search in the maximum local vertex cover number. The automatic $2^{O(w\log(w+2))}\operatorname{poly}(n)$ bound for a single minimum-width tape on all inputs remains open. |
| G2 | Open for joint verification | Machine calls now compose without an intermediate written-size condition. The position target admits bounded representatives. A complete execution still assumes an FPT final decider. |
| G3 | Closed earlier | Counting implication at Hasse treewidth, unchanged. |
| G4 | Partial | Discovery is FPT in distinct undirected Hasse neighbourhoods and signed queries are FPT in nonnegative endpoints in the draft. General palette-only bounds for both and efficient generation of the earlier sparse and signed formats remain open. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set, unchanged. |

**G1.** For cutoff $L\ge w$ omit a vertex from the alphabet when every pair of neighbours, allowing repetition, has more than $L$ common neighbours. [Simultaneous leaf moves](lean/MathProofs/HasseJump/BagPairsForest.lean) preserve feasibility. The [two words](lean/MathProofs/HasseJump/BagPairsKeys.lean) use retained names in one original component and one extra global name. If $q$ is the largest minimum vertex cover size over the components and $b_L$ is the largest retained population, [the bounds](lean/MathProofs/HasseJump/BagPairsCover.lean) are $w\le q\le b_L\le q+Lq^2$. The [exact machine](lean/MathProofs/HasseJump/BagPairsTime.lean) returns the joint report with an optimal extension and a minimum-width tape of $2n+1$ records within $C((q+2)^{73(w+1)}(n+1))^E$. Neither a cover nor $q$ is an input. [Guarded search](lean/MathProofs/HasseJump/BagPairsRange.lean) at degree $d+1$ preserves the component fallback and covers $w\le K$ or $q\le(w+6)^d$ in the automatic time bound. On the tree machine, [writing the full final list](lean/MathProofs/HasseJump/BagPairsWriter.lean) within a polynomial in $(w+2)^{w+1}+n$ is equivalent to such a bound on $(q+1)^{w+1}$. The analogous FPT criterion allows an arbitrary width factor. Necessity charges every repeated row.

**G2.** [CallTable](lean/MathProofs/HasseJump/CountingCalls.lean) charges generation, occurrences, target parameters and sizes, and decoding plus its written output independently of the reply list. For $m$ calls replaced by a total of $L$ occurrences, the [list of lengths](lean/MathProofs/HasseJump/CountingShape.lean) costs $L+2m+1$. [Substitution](lean/MathProofs/HasseJump/CountingCompose.lean) preserves this interface. On the tree machine, [depth propagation](lean/MathProofs/HasseJump/CountingDepth.lean) gives a full written charge when the final code size is polynomial in depth. The [singleton example](lean/MathProofs/HasseJump/CountingLeafCost.lean) separates a prescribed machine list from its unary charge $2^n+3$ even for a solvable target. [Clipping](lean/MathProofs/HasseJump/CountingClip.lean) replaces the position $j$ at order size $N$ by $\min(j,N^2+1)$ at no change of answer. [Normalization](lean/MathProofs/HasseJump/CountingNormalize.lean) preserves occurrences, order and the parameter and recovers a fully charged list in every model. [JumpStarCalls](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCalls.lean) applies these results to the pinned joint reduction.

**G4, expressions.** Strict predecessor and successor sets define $r$ [profiles](lean/MathProofs/HasseJump/ExpressionQuotientClasses.lean). They coincide with directed cover neighbourhood pairs. For $D$ distinct open undirected neighbourhoods, [one bit](lean/MathProofs/HasseJump/ExpressionNeighborhoods.lean) gives $D\le r\le2D$. [Restriction and expansion](lean/MathProofs/HasseJump/ExpressionProfileSearch.lean) preserve both least palettes and give a shortest-length increment of exactly $2(n-r)$ at every feasible palette. The [machine](lean/MathProofs/HasseJump/ExpressionProfileCost.lean) includes constructing the quotient and writing the expanded named tape. Time plus written size is polynomial in $(k+1)^r2^{k^2}+n$. [Queries](lean/MathProofs/HasseJump/ExpressionProfileQueries.lean) use all original vertices, with the request size added to this argument. [Palette dependence](lean/MathProofs/HasseJump/ExpressionProfileFPT.lean) follows on families with $(k+1)^r\le g(k)(n+1)^a$.

**G4, signed weights.** For $a$ endpoints of nonnegative covers, including signed zero, keep the endpoints and [one inactive witness](lean/MathProofs/HasseJump/SignedKernelNames.lean) per ordered pair where available. Give new covers weight $-1$. The [label extension](lean/MathProofs/HasseJump/SignedSpacing.lean) puts inactive vertices in strict gaps. [Restriction](lean/MathProofs/HasseJump/SignedCompression.lean) preserves the optimum and gives a bijection on winning required subsets. The [packet](lean/MathProofs/HasseJump/SignedActivePacket.lean) uses the $m^2$ retained coordinates for prefixes and index order, where $m\le\min(n,a+a^2)$. Ranks check full original matrices. Valid indices return a full matrix and a [realizing extension](lean/MathProofs/HasseJump/SignedActiveIndex.lean) that may have other negative bumps. For $A=a+a^2$ and $B$ equal to $n$ plus the code sizes of the weights and the batch, [delivery](lean/MathProofs/HasseJump/SignedActiveFPT.lean) takes time plus written size at most $C(((A+2)^{73(A+1)}+1)(B+1))^e$. The packet is included. One polynomial degree suffices on families with $a\le h(k)$ for the least undirected palette $k$.

| Pushed checkpoints | Changes |
|---|---|
| `c735f55515`, `af38956541`, `7d170fd33f`, `da2028167b` | Machine calls, recovery from lengths, common neighbours and substitution |
| `2c779edc19`, `03fd07e9f0`, `98fb6c162c`, `30e5ffd688` | Profiles, depth bounds, quotient generation and restriction |
| `803bf4e983`, `8897466c1e`, `cd1204c998`, `c29c102716` | Leaf moves, minimality of classes, unary separation and shortest tapes |
| `dbaa15259c`, `cb47928726`, `b2f0eebfe5`, `0eda5584cb` | Joint composition, search cost, call replay and expanded queries |
| `6f512935bd`, `06ab50c54b`, `5e6330488c`, `7c402c4dda` | Cover growth, neighbourhood bound, exact joint cost and profile replay |
| `5dcefb0d37`, `b886f30e7c`, `9883db4dd1`, `cb1482d735` | Pair replay, clipped positions, joint normalization and signed gaps |
| `a72ab5356f`, `da8f8af4ba`, `b609156aa0`, `4cc7711b5b` | Active endpoints, table writer, transfer and reduced weights |
| `20ce4b5305`, `4addec07b4`, `8164eafdbf`, `e70d67ba43` | Reduction cost, signed bijection, prefix transport and signed replay |
| `5eb747e545`, `ca28049921`, `2a8643a970`, `1ee75d06fd` | Matrix and list recovery, width proof adjustments, size bound and packet delivery |
| `59588fce5d`, `ada7831cf0`, `66329d86f0`, `9a50981123`, `eafddee97d` | Library imports, audit queries, proof adjustments, TeX and documentation |

### Tranche 73 checks

**UNVERIFIED.** No Lean invocation, build, installation or PDF render on xanthe. The proof, audit, TeX and replay sources are at `eafddee97da9cb3cc5ff6c6382b7b1aebcddd9cf`. The last completed library audit covers tranche 21. The [repairs following the failed `verify-20261227a` run](#tranche-57) still await a fresh build.

| Audit root | Project imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 256 with 205 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 657 explicit axiom queries, 40 examples, 11 execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 212 with 113 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 26 joint proofs | 225 explicit axiom queries, 26 examples, six execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 833 with 781 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 4,747 explicit axiom queries, 285 examples, 83 execution blocks and the sweep |

**Source checks.** The import walk found 892 distinct Lean files including the roots and pinned companion, no cycles and all 61 changed Lean files reachable. Delimiters balanced. The scan outside comments and strings found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom`. The toolchain and manifest matched the companion pin. New paired `#check` and `#print axioms` entries in the full audit match 371 newly public library declarations across 54 new modules and two new exports from existing modules. These include 105 for G1, 50 for G2, 92 for expression discovery and 124 for signed queries. The focused audit adds all 105 G1 pairs. The joint audit adds the 50 G2 pairs and three joint theorems. These are source counts only. No new axiom reports have been obtained. The TeX has balanced braces and environments, 170 distinct labels and 354 resolved references. The four additions reference 151 distinct Lean names with matching query pairs, apart from three namespace names.

**Finite checks on xanthe.** Seven of 85 replay scripts exited zero with `python3 -B` under Python 3.14.4 with default arguments and assertions enabled. This includes all four new scripts and the [district](research/reports/2026-11-29-hasse-jump-treewidth/jump_district_replay.py), [flat](research/reports/2026-11-29-hasse-jump-treewidth/jump_flat_replay.py) and [biclique](research/reports/2026-11-29-hasse-jump-treewidth/jump_biclique_replay.py) controls from tranche 72. The [previous 81-script result](#tranche-72-checks) belongs to that earlier tranche. Finite checks do not establish the Lean or asymptotic claims.

| New replay | Coverage |
|---|---|
| [Pairs](research/reports/2026-11-29-hasse-jump-treewidth/jump_pairs_replay.py) | 409 orders, 43,849 forests, 9,678 new leaves, 103 probes, 54 banks with 930,834 key occurrences, 499 rounds and 2,664 power tests. Larger rectangles use arithmetic only. |
| [Calls](research/reports/2026-11-29-hasse-jump-treewidth/jump_calls_replay.py) | 408 lifted orders, 40,180 positions, two synthetic substitutions, 61,979 empty rows, 564,485 sampled cells and 1,224 clipped indices. The singleton tests avoid expanding large leaves. |
| [Profiles](research/reports/2026-11-29-hasse-jump-treewidth/jump_profiles_replay.py) | 5,232 naturally numbered orders through six vertices. Both modes on all 243 labelled orders through four vertices. On 54 larger compressed instances through 103 vertices the independent shortest check runs on the quotient. |
| [Signed endpoints](research/reports/2026-11-29-hasse-jump-treewidth/jump_active_sign_replay.py) | 116,939 instances, 773,690 legal selections, 370,502 winners, 165,243 distinct prefixes, 8,570 round trips and 7,036 invalid indices. Includes omitted-witness controls and chains of 257 vertices. |

| File | SHA-256 |
|---|---|
| Pair replay | `551b7443d09ba768d8b6ce3407d84af0f3796ac4e7c95cc8c9ab23d60ba335d6` |
| Call replay | `866ee371b552e89253d42d93c289cd130b5977c2a21c18c113a957d9bbf2c45f` |
| Profile replay | `7b511aeccb6c50cca42652cb76966ea7059e72530f3003f9e69279d423dbc2d7` |
| Signed endpoint replay | `a86914c6e6cd364fa15bd47cc36d74cc8cef068ae3d990bb7fcc0e9f7b398fbd` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 73 | `1083564dd8bebe1fdad9e850f24c3a26a2698dbabf4dc4879dc099954924f590` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [build and audit commands](#tranche-64-checks) with Lean 4.35.0, `-M49152` throughout, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the updated joint order below. Retain the [earlier checks](#tranche-72-checks). Keep separate build, audit and kernel logs. Run the audits with `--trust=0 -DwarningAsError=true`, repeat the prohibited-marker scan and inspect all explicit axiom reports and imported-declaration sweeps. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once from fresh objects at the pushed head. Keep one build per worktree. Compare the diagnostics from `verify-20261227a` with the fresh log. Record any focused result separately from the full build.
2. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Inspect `PairCoverAudit` for 4, 64 and 324 keys on zero, one and two isolates at cutoff zero. Check the diagonal pair test, simultaneous move, earlier boundary invariant, fallback and lower bound with repetitions.
3. Use the [joint setup](#tranche-55-checks) with PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`, fresh joint scratch and current #196 objects first. Compile the 26 proofs and the audit in this order, then run `leanchecker --fresh -v JumpStarAudit`. Check `CallTableAudit`, including depth one and size 1,048,579 for the singleton at 20. Review decoding on arbitrary replies, final depth conversion, index clipping and the decider hypothesis in `sharp_calls`.

   ```text
   JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
   JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
   JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
   JumpStarTruthTable JumpStarTranscript JumpStarShared JumpStarCounting
   JumpStarEncode JumpStarPosition JumpStarMail JumpStarTape JumpStarFlat
   JumpStarCalls JumpStarFormula JumpStarResidues JumpStarResidueCost JumpStarAudit
   ```

4. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Recheck both focused sections. In `ProfileSearchAudit` check the empty order and the expansion of three identical profiles. Inspect `trim`, `clone_spec`, `discover_time` and `palette_power`. In `ActiveSignedAudit` check the all-negative chain, signed zero, empty retained square, padded indices and nonconsecutive addresses. Review `spacing`, `ascend`, `transfer_bij`, `round_trip` and the separate size charge in `deliver_cost`.
5. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper). Check `sec:pairs-width`, `sec:count-calls`, `sec:profile-search`, `sec:active-signed` and all other changes since tranche 42. Update PDF, page count, digests and verification status after inspecting the results.

## Tranche 74

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched `research/hasse-jump-treewidth`, reset the assigned worktree to `691c178c59e5a1314ceb8b323ec8f986620499fe` and confirmed clean status before editing. Pushed to the existing draft PR #196. See the [proof map](lean/docs/hasse-jump.md#tranche-74-drafts), [paper notes](preprints/hasse-jump-treewidth/README.md#tranche-74-draft) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-74-replays).

| Gap | Status | Result and remaining work |
|---|---|---|
| G1 | Partial | The exact machine is charged at the largest inseparable retained set at true width. The automatic $2^{O(w\log(w+2))}\operatorname{poly}(n)$ time bound for a single exact-width witness on all orders remains open. |
| G2 | Open for joint verification | The draft gives a fully charged list with one question per relevant numbered order digit and an equivalent restricted target. Running the reduction through to the exact source answer still assumes an FPT target decider. |
| G3 | Closed earlier | The counting implication at Hasse treewidth is unchanged. |
| G4 | Partial | Component discovery and signed batches have broader parameter bounds. General palette-only discovery and signed costs remain open, as does efficient generation of the earlier sparse and signed formats. |
| G5 | Closed earlier | The height-two counting result with known optimum and forced private bump set is unchanged. |

**G1.** Use the pair omission rule at cutoff $L$. Among retained sets take the largest size $a_L$ whose survivors stay together after every clique deletion. [At most three names](lean/MathProofs/HasseJump/BagAtomRows.lean) suffice to find this maximum, including the empty case. The [contact argument](lean/MathProofs/HasseJump/BagAtomContact.lean) preserves inseparability when a boundary grows into a component. The [forest argument](lean/MathProofs/HasseJump/BagAtomBridge.lean) chooses a vertex there that also fits one bag. [Two independent alphabets](lean/MathProofs/HasseJump/BagAtomKeys.lean) allow the two boundaries to straddle a cut. The [increasing scan](lean/MathProofs/HasseJump/BagAtomScan.lean) stops at true width $w$. Write $a=a_w$ and $D=(a+2)^{w+1}$. Then $w\le a\le q+wq^2$ for $q$ the maximum local vertex cover number. The [joint machine](lean/MathProofs/HasseJump/BagAtomTime.lean) uses time polynomial in $D+n$ for an optimal list, separator guess and minimum-width tape of $2n+1$ records. [Guarded search](lean/MathProofs/HasseJump/BagAtomRange.lean) retains the earlier automatic bound and at degree $d+1$ covers $w\le K$, $q\le(w+6)^d$ or $a+2\le(w+6)^{d+1}$. The [tree machine criterion](lean/MathProofs/HasseJump/BagAtomWriter.lean) equates a uniform test degree at $w$ with writing all final cells within a polynomial in $(w+2)^{w+1}+n$. For arbitrary FPT dependence, the condition is $D\le f(w)(n+1)^e$. Necessity counts every repetition in that particular list.

**G2.** The private-pair promise makes the vertex count $2m$ and gives an injection into permutations of the $m$ blocks. Independent pairs realize $m!$ optima at parameter zero. The [sharp common bit width](lean/MathProofs/HasseJump/CountingPairSharp.lean) is therefore $s(m)=\ell(m!)$, including $s(0)=1$. [Clip first](lean/MathProofs/HasseJump/CountingPairCost.lean), discard higher positions, and take the last original occurrence per numbered matrix and digit, regardless of certificates. For $p$ calls and $r$ retained questions the [address list](lean/MathProofs/HasseJump/CountingPairPlan.lean) costs at most $p(r+2)+1$. The time for restoring the original shape is polynomial in its size even on arbitrary replies. This yields a [fully charged table](lean/MathProofs/HasseJump/CountingPairTable.lean) and a [restricted target](lean/MathProofs/HasseJump/CountingPairRestricted.lean) of size $N$ alone. [JumpStarDistinct](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarDistinct.lean) asks exactly $\sum_D s(N_D/2)$ questions for distinct numbered orders $D$. The list costs at most $1+\sum_D16(N_D+1)^2s(N_D/2)$. The reduction needs no decision solver. The conditional execution and the composition returning to positions are separate statements.

**G4, expressions.** For Hasse component $i$ let $r_i,k_i,D_i$ denote its profile count, least palette and distinct open neighbourhood count in the undirected graph, with $r_i$ counting directed order profiles in both modes. The [assembled tape](lean/MathProofs/HasseJump/ExpressionAssembly.lean) uses the maximum local palette with default one. Its [length](lean/MathProofs/HasseJump/ExpressionAssemblySize.lean) is at most $(\min(n,2\max_iD_i)+5)n+1$. Global shortest length is outside this claim. [Time plus written size](lean/MathProofs/HasseJump/ExpressionAssemblyTime.lean) is polynomial in $n+\max(\{2\}\cup\{(k_i+1)^{r_i}2^{k_i^2}\})$. The [undirected queries](lean/MathProofs/HasseJump/ExpressionAssemblyQueries.lean) add the request size and keep the same indexed extension. [Full local key lists](lean/MathProofs/HasseJump/ExpressionAssemblyWriter.lean) are FPT to write on the tree machine in global palette $k$ exactly when $\max_i(k_i+1)^{r_i}\le g(k)(n+1)^e$. [Chains](lean/MathProofs/HasseJump/ExpressionChainWriter.lean) require exponential length for these lists even though a three-colour witness exists.

**G4, signed weights.** Keep every name. [Retain a comparison](lean/MathProofs/HasseJump/SignedIntervalOrder.lean) when there are active lower, upper and closed-interval witnesses. Active vertices are endpoints of nonnegative covers, including signed zero. Give newly exposed covers weight $-1$. The [winning matrices](lean/MathProofs/HasseJump/SignedIntervalWinners.lean) agree coordinate by coordinate. The [decoder](lean/MathProofs/HasseJump/SignedIntervalPacket.lean) always uses the original order. [Test both orders](lean/MathProofs/HasseJump/SignedIntervalProbe.lean) at each guess until the first success, preferring the original on ties. For $u$ the smaller width and $D$ the vertex count plus code sizes of weights and batch, [time plus packet and reply size](lean/MathProofs/HasseJump/SignedIntervalFPT.lean) is at most $C(((u+2)^{73(u+1)}+1)(D+1))^e$. The [largest active comparability component](lean/MathProofs/HasseJump/SignedIntervalWidth.lean) bounds $u$. Alternatively let $b$ be the smaller balanced biclique side and $k$ the original least undirected palette. With $J(j)=j4^j$, [two cut refinements](lean/MathProofs/HasseJump/SignedIntervalCuts.lean) give [the bounds](lean/MathProofs/HasseJump/SignedIntervalSide.lean) $b\le u\le3\max(k,J(8J(4k)))\max(1,b)$. Thus the machine is FPT in $k+b$. Bounding $u$ by $k$ alone on a family is equivalent to bounding $b$ by a function of $k$. This equivalence is specific to the width argument.

| Pushed checkpoints | Changes |
|---|---|
| `19c41513d8`, `d4da186e74`, `b15820b564`, `1c9206d2a6` | Pair bound, clique cuts, component restrictions, connected contacts, assembly and addresses |
| `be4f301d7f`, `74f0e93834`, `7a20af1d5b`, `b73fdc5bbb` | Local alphabet scan, exact tables, joint counting list, expression and signed search costs |
| `2f91e82727`, `81ad0e5de0`, `a61e683d0a`, `f2ea77695b` | First feasible width, guarded costs, signed packet bound and explicit list criteria |
| `de89513652`, `dbe442bd52`, `82c47631da`, `f3632d56c0` | Restricted target, witness size, two cut refinements, smaller side, replays and imports |
| `e9b7b9fa02`, `83ffbc1f1a`, `1ad1f7c047` | Audit queries, TeX, replay notes and proof map |

### Tranche 74 checks

**UNVERIFIED.** The proof, audit, replay and paper sources are at `1ad1f7c04767b276c5300ef1da17c0d0fd79a4f8`. No Lean invocation, build, installation or PDF render on xanthe. The last completed library audit covers tranche 21. The [repairs after `verify-20261227a`](#tranche-57) still need a fresh build. The counts below are from source. No new kernel or axiom reports are available.

| Audit root | Imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 277 with 226 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 784 explicit axiom queries, 43 examples, 12 execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 238 with 138 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 27 joint proofs | 294 explicit axiom queries, 28 examples, seven execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 890 with 838 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 5,173 explicit axiom queries, 295 examples, 87 execution blocks and the sweep |

**Source checks.** Acyclic import walk across the three roots and pinned companion, 950 distinct Lean files including roots, all 62 changed Lean files reachable. No `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` outside comments and strings. Delimiters balanced in the changes. Toolchain and manifest match the companion pin. New `#check` and `#print axioms` pairs in the full audit match 426 named public declarations across 57 new library modules. There are 127 for G1, 66 for G2, 115 for expressions and 118 for signed batches. The focused audit adds the 127 G1 pairs. The joint audit adds the 66 G2 pairs and three joint theorems. Generated declarations and the unnamed instance are covered by the pending sweeps. The TeX source has balanced braces and environments, 185 distinct labels and 385 resolved references. The four new sections cite 161 distinct Lean names matched to queries and four namespaces.

**Finite checks.** Eight of 89 Python replays passed on xanthe under Python 3.14.4 with `python3 -B`, default arguments and assertions enabled. These comprise all four additions and the [four tranche 73 controls](#tranche-73-checks). See the [commands and scope](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-74-replays). Finite checks give no Lean or asymptotic verification.

| New replay | Coverage |
|---|---|
| [Clique cuts](research/reports/2026-11-29-hasse-jump-treewidth/jump_atoms_replay.py) | 4,525 orders, 110,275 boundaries, 139,128 minimum connectors, 12,302 crossings, 427,007 states and 34,827 guards. Includes all 4,096 subgraphs of a three-by-four rectangle. Literal table rounds through one vertex and explicit word lists through two. Larger tests use recursive witnesses and arithmetic counts. |
| [Distinct questions](research/reports/2026-11-29-hasse-jump-treewidth/jump_distinct_replay.py) | 70 matrices with 30 promised, 408 lifts, 513 widths and 4,230 restricted tests. Of 126,536 questions, 113,240 were above the interval and 5,208 repeated a key, leaving 8,088. Tested 40 reply lists and restored 632,680 positions. |
| [Assembly](research/reports/2026-11-29-hasse-jump-treewidth/jump_assembly_replay.py) | 486 comparisons with whole-order discovery on all 243 labelled orders through four vertices in both modes. Another 90 tapes on 45 larger disjoint orders through 256 vertices. Six cached dimension pairs for key counts. Twenty chain lengths through 128 with explicit witnesses in both modes. |
| [Signed intervals](research/reports/2026-11-29-hasse-jump-treewidth/jump_interval_replay.py) | 116,935 signed instances on 408 orders, 773,679 legal selections, 370,494 winners, 604 templates, 79,122 prefix queries, 743 round trips, 904 invalid matrices and 604 invalid indices. The two profile passes cover 3,911 cases, 121,207 cuts and 301,169 inclusions. Includes a tie and one first success in each direction. |

| File | SHA-256 |
|---|---|
| Clique cuts | `2c2e00dc623115c7d79a9e641c49a7b897458f610dc939e3cdc905a12119644c` |
| Distinct questions | `0619841606b7243ca3d831e258e521576cf8f33499d9237f2647e3b65d974742` |
| Assembly | `445e4ef19d36da1c93e01ed4001f9816937fffe3aa327e7eb0a5c698dc3ee9af` |
| Signed intervals | `fe0aaf6c07ec0d07a62bb73c14edec9e7ecdbb51de08d9f54162afa24a82bd82` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 74 | `c810470edc0a7e17031afcf9d805b12039476dae682a4a13250512ab962ea210` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [build and audit commands](#tranche-64-checks) with Lean 4.35.0, `-M49152` throughout, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the updated joint order below. Retain the [tranche 73 checks](#tranche-73-checks). Keep separate build, audit and kernel logs. Run audits with `--trust=0 -DwarningAsError=true`. Repeat the marker scan and inspect every explicit axiom report and imported-declaration sweep. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

1. Build `MathProofs.HasseJump` once from fresh objects at the pushed head. Keep one build per worktree. Check the earlier `verify-20261227a` diagnostics against the fresh log. Record focused results separately from the full build.
2. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. In `AtomAudit` expect 4 and 1,024 keys at cutoff zero for zero and one isolates and 90 words for two isolates. Review `bridge`, `present`, `width_population`, `scan_time`, the default cutoff and the full list lower bound.
3. Use the [joint setup](#tranche-55-checks) with PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`, fresh joint scratch and current #196 objects first. Compile the 27 proofs and audit in this order, then run `leanchecker --fresh -v JumpStarAudit`. Check `DistinctPositionAudit` for factorial widths 1, 1, 2, 3, 5, 7 and sentinel, repeated and missing replies. Review the zero-parameter witness, the full written charge after clipping and the decision hypotheses.

   ```text
   JumpStarOracle JumpStarClique JumpStarBatch JumpStarRecovery
   JumpStarGraph JumpStarLists JumpStarNames JumpStarEmit JumpStarCost
   JumpStarReduction JumpStarDecision JumpStarDivisor JumpStarTests
   JumpStarTruthTable JumpStarTranscript JumpStarShared JumpStarCounting
   JumpStarEncode JumpStarPosition JumpStarMail JumpStarTape JumpStarFlat
   JumpStarCalls JumpStarDistinct JumpStarFormula JumpStarResidues
   JumpStarResidueCost JumpStarAudit
   ```

4. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Recheck both focused sections. Review `AssemblyAudit` for the empty tape, renaming only leaf names and the chain obstruction. Inspect `assemble_time`, `witness_length` and `writer_iff`. In `IntervalAudit` inspect signed zero, `winners_eq`, `reply_same`, `stop_eq`, `cut_grow`, `width_thin` and `side_fpt`.
5. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), especially `sec:atom-width`, `sec:count-distinct`, `sec:assembly-search` and `sec:interval-signed` along with earlier changes since tranche 42. The 56-page PDF remains the coordinator render from `498db6e48144`. Refresh it, page count, digests and verification state only after inspection.

## Tranche 75

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched the branch and PR #196, reset the assigned worktree on nibbles to `3342206048aa69d8c77733eab38d491124223d7f` and confirmed clean status before writing. Checkpoints went to `research/hasse-jump-treewidth` on the existing draft. See the [proof map](lean/docs/hasse-jump.md#tranche-75-drafts), [paper](preprints/hasse-jump-treewidth/README.md#tranche-75-draft) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-75-replays).

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial, unchanged | The automatic $2^{O(w\log(w+2))}\operatorname{poly}(n)$ time bound for a single exact-width witness on every order remains open. The focused solution and its costs still await verification. |
| G2 | Open for joint verification | Keep the distinct-question reduction and the pinned #194 dependency. Executing the reduction through to a source answer still assumes an FPT target decider. |
| G3 | Closed earlier | The counting implication at Hasse treewidth is unchanged. |
| G4 | Partial | The signed parameter bounds and expression constructions below are written. General FPT costs in the least palette alone for signed queries and minimum-palette discovery remain open, as does efficient generation of the earlier sparse and signed formats. |
| G5 | Closed earlier | Height-two counting with known optimum and forced private bump set is unchanged. |

**G4, signed bounds.** A [monotone labelling](lean/MathProofs/HasseJump/SignedStrata.lean) may separate comparisons across levels provided every nonnegative cover stays inside its level. The order, every vertex name and the original weights determine the construction. Add loops, forward comparisons and reverse nonnegative covers. [Mutual reachability](lean/MathProofs/HasseJump/SignedSccMinimal.lean) is exactly equality forced by all such labellings. [Cutting to strong components](lean/MathProofs/HasseJump/SignedSccOrder.lean) preserves the legal selections, optimum and every winning matrix. [Using the original decoder](lean/MathProofs/HasseJump/SignedSccPacket.lean) preserves the full batch, including invalid inputs and the indexed representative extension.

Let $Q$ denote the cut and $Q'$ its interval thinning. Use $u_*$ and $b_*$ for the smaller Hasse width and smaller balanced biclique side of these orders. [Both probes](lean/MathProofs/HasseJump/SignedSccWidth.lean) lose no ground against the previous bounds. For the thinned order the [intermediate-vertex argument](lean/MathProofs/HasseJump/SignedSccThin.lean) is needed to prove Hasse edge inclusion. [Any preliminary admissible cut](lean/MathProofs/HasseJump/SignedSccOptimal.lean) gives the same final partition, so the computed cut simultaneously minimizes $u_*$ and $b_*$ within this class. This gives no optimality claim for running time. The largest active population in a strong component also bounds $u_*$. With $D$ the vertex count plus the code sizes of the weights and batch, [time plus written size](lean/MathProofs/HasseJump/SignedSccTime.lean) is bounded by $C(((u_*+2)^{73(u_*+1)}+1)(D+1))^e$. For original least undirected palette $k$ and $J(j)=j4^j$, [the side estimate](lean/MathProofs/HasseJump/SignedSccSide.lean) gives $b_*\le u_*\le 3\max(k,J(8J(4k)))\max(1,b_*)$ and FPT cost in $k+b_*$.

**G4, expression discovery.** Keep the first representative of each directed order profile. On the $r$ remaining names take the maximum cover distance $B$ after consecutive renumbering. The [sweep](lean/MathProofs/HasseJump/ExpressionBandTape.lean) generates one expression for both readings in polynomial time, with $B+2$ colours and [at most](lean/MathProofs/HasseJump/ExpressionBandSize.lean) $2n+(B+1)r+1$ instructions. The [unweighted queries](lean/MathProofs/HasseJump/ExpressionBandTime.lean) are FPT in $B$ and preserve the indexed representatives. [Numbering matters](lean/MathProofs/HasseJump/ExpressionBandRange.lean) even on chains. Consecutive ordered layers give $B\le1$.

Two colours imply [at most four profiles per component](lean/MathProofs/HasseJump/ExpressionTwoComponents.lean). Write $R$ for the largest such count and $H(r)=(r+2)^r2^{(r+1)^2}$. Fix $L\ge4,e\ge0$. [Repeated division](lean/MathProofs/HasseJump/ExpressionTwoGuard.lean) tests $H(R)\le H(L)(n+1)^e$. Use exact assembly if the test succeeds and the sweep otherwise. In either mode the [palette guarantee](lean/MathProofs/HasseJump/ExpressionTwoExact.lean) is $\min(3,k')=\min(3,k)$ for the returned and least palettes respectively. This [polynomial procedure](lean/MathProofs/HasseJump/ExpressionTwoCost.lean) decides all thresholds through two and gives a minimum palette on success or when $B\le1$. The fallback can use excess colours.

| Pushed checkpoints | Contents |
|---|---|
| `715c310dcd`, `6e8df15c36`, `1cde414ac3` | Legal selections by layer, finest partition, coded cut and shared tape |
| `7ff499794c`, `3be1893052` | Signed decoder, packet costs, both subgraph bounds, original palette, active population and two replays |
| `6b51993ed8`, `eb3e7dff06`, `c261d8f7a4` | Four-profile bound, tape length, directed queries and guarded search |
| `6c1af8801f`, `16a2936fbc` | Third replay, simultaneous minima, imports and full audit |
| `0697bd2e25`, `197abe4c93` | TeX, proof map, replay notes and citation |

### Tranche 75 checks

**UNVERIFIED.** The proof, audit, replay, paper and map sources are at `197abe4c936341e5d0a90b17eb2478c7fdd4bce6`. No installation, Lean invocation, build or PDF render on nibbles. This host reported 32,386,536 KiB physical RAM and 13,767,452 KiB available at a preflight check. The assigned `-M24576` exceeds the local half-RAM limit and the required 4 GiB reserve was unavailable. The cap was not lowered. The last completed library audit covers tranche 21. The [repairs after `verify-20261227a`](#tranche-57) still need a fresh build. There is no new kernel or axiom log.

| Audit root | Imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 277 with 226 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 784 explicit axiom queries, 43 examples, 12 execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 238 with 138 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 27 joint proofs | 294 explicit axiom queries, 28 examples, seven execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 915 with 863 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 5,350 explicit axiom queries, 302 examples, 89 execution blocks and the sweep |

**Source checks.** The three import walks, using #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` for HasseStarForest, reached 975 distinct files including the roots, with no cycles. The toolchain and manifest match the pin. All 28 changed Lean files are reachable and have balanced delimiters. No `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` was found outside comments and strings in the walked sources. The umbrella imports all 25 additions. The new `#check` and `#print axioms` pairs match 55 Band, 33 Two, three Strata and 84 Scc exports and the two newly public Interval cursor lemmas. The full audit adds seven examples and two execution blocks. These are source counts. The TeX has balanced braces and environments, 193 distinct labels and 402 resolved references. The three additions cite 79 distinct audited names and four namespaces.

**Finite checks.** Seven of 92 Python replays ran and passed under Python 3.12.3 on nibbles, with default arguments and assertions enabled. See the [commands and limits](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-75-replays). The four [tranche 74 scripts](#tranche-74-checks) for clique cuts, distinct questions, assembly and signed intervals passed again with unchanged file digests. These checks provide finite evidence only.

| New replay | Observations |
|---|---|
| [Signed strong components](research/reports/2026-11-29-hasse-jump-treewidth/jump_scc_replay.py) | 116,934 assignments on 408 naturally numbered orders through five vertices, 773,676 legal selections and 370,492 winners. The smaller width fell 3,771 times and the smaller side 2,934 times. Checked 8,192 admissible level maps through four vertices. Selected cases gave 602 program comparisons, 158,042 prefix queries and 1,482 round trips. Two additional counterexample controls and seven shuffled half graphs. |
| [Representative sweep](research/reports/2026-11-29-hasse-jump-treewidth/jump_band_replay.py) | 8,948 readings on all 4,474 labelled orders through five vertices. Profiles collapsed in 1,746 orders. Of 486 minimum comparisons through four vertices, 452 used extra colours. Another 57 cases through 128 vertices. |
| [Palette cutoff](research/reports/2026-11-29-hasse-jump-treewidth/jump_two_replay.py) | On the same orders $L=4,e=0$ gave 2,554 assemblies and 1,920 fallbacks. Compared 486 full minima and 8,462 minima truncated at three. The 38 additional controls through 64 vertices included 48 readings with excess colours and two above-cutoff acceptances at positive degrees. |

| File | SHA-256 |
|---|---|
| Signed strong components | `3ddab22823b7a0763a8605843fb0373fb62548f3a25f84dabc67d0cfa3745f7a` |
| Representative sweep | `8eb1dd1d8e476796110993122f07414d92b3ee02118a3b505c48f32a768c20ec` |
| Palette cutoff | `3729b4c57188b01084c8839b5f532888977b35597ae19b5559ca954ff81c3505` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 75 | `c79bdbb40bd07f9691bc615ca5b4c95514e0acc094b44967660a2eca67d8b693` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [command forms](#tranche-64-checks), [joint setup](#tranche-55-checks) and [tranche 74 order and checks](#tranche-74-checks). Use Lean 4.35.0, `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Preserve separate fresh build, audit and kernel logs. Audit with `--trust=0 -DwarningAsError=true`, repeat the marker scan and inspect every explicit and swept axiom report. Allow only `propext`, `Classical.choice` and `Quot.sound`.

1. Build `MathProofs.HasseJump` once from fresh objects at the pushed head. Keep one build per worktree. Check the earlier diagnostics. Record the focused outcome separately.
2. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Keep the preceding `AtomAudit` and solver checks.
3. With fresh joint scratch and current #196 objects first, compile the 27 joint proofs in [the preceding order](#tranche-74-checks) against the #194 pin above. Run `JumpStarAudit` and `leanchecker --fresh -v JumpStarAudit`. Retain `DistinctPositionAudit`.
4. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. In `SweepAudit` expect band one and 16 instructions on the four-chain. For the five-chain at $L=4$ expect rejection at $e=0$, acceptance at $e=6$ and fallback palette three. Review `discover_linear`, `same_walk`, `local_profiles`, `truncated` and `pts_exact_branch`. In `StrongComponentAudit` expect blocks `[0,1]` and `[2,3]` for the signed four-chain with padded zero and missing magnitude. Review `forced_iff`, `reply_same`, `thin_cover`, `absorbs`, `minimizes` and `side_fpt`.
5. [Render twice and inspect the PDF](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:scc-signed`, `sec:band-search` and `sec:two-search` and all pending changes since tranche 42. The tracked PDF remains the coordinator’s 56-page render from `498db6e48144`. Refresh the PDF, page count, digests and status after inspection.

## Tranche 76

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched the branch and PR #196 on nibbles. Both pointed at `886ab82b82ace5cc3f252afbedf17580561b47ff`. Reset the assigned worktree to that revision and confirmed clean status before writing. Checkpoints went to `research/hasse-jump-treewidth` on the existing draft. See the [proof map](lean/docs/hasse-jump.md#tranche-76-drafts), [paper](preprints/hasse-jump-treewidth/README.md#tranche-76-draft) and [replay notes](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-76-replays).

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial, unchanged | An automatic $2^{O(w\log(w+2))}\operatorname{poly}(n)$ time bound for one exact-width witness on every order remains open. The focused solution and its costs await verification. |
| G2 | Open for joint verification | The distinct-question reduction still depends on pinned #194. The source decision algorithm assumes an FPT target decider. |
| G3 | Closed earlier | The counting implication at Hasse treewidth is unchanged. |
| G4 | Partial | With independently supplied weights, FPT in either least palette for the optimum or signed batches would put W[1] in FPT. The draft also treats counts. General minimum-palette discovery and polynomial generation of the earlier sparse and signed packets for each fixed palette remain open. |
| G5 | Closed earlier | The height-two count with known optimum and forced private bump set is unchanged. |

**G4, independently supplied weights.** For $q$-Clique on $n$ vertices set $m=q^2+2q$. The [order](lean/MathProofs/HasseJump/GridOrder.lean) depends only on $q,n$. It has $2m(n+1)$ vertices and height at most two. Its [palette bound](lean/MathProofs/HasseJump/GridPalette.lean) is $4m+1$ for both readings. The reduction [charges the construction](lean/MathProofs/HasseJump/GridCost.lean) of the order, signs and magnitudes from the source graph code. The target receives no expression. The bound concerns its structural parameter.

* **Optimization.** The [first matrix](lean/MathProofs/HasseJump/GridCorrect.lean) reaches $m$ exactly when a clique exists. This holds for actual weighted bumps with zero-one weights. [Comparing the returned value](lean/MathProofs/HasseJump/GridValue.lean) has parameter-bounded cost even on a negative instance.
* **Counting.** The second matrix also rewards a common sentinel, making $m$ a known optimum. [Saturation](lean/MathProofs/HasseJump/GridSaturation.lean) rules out any additional pair at full score, even at price zero. Every [winning selection](lean/MathProofs/HasseJump/GridScoreCount.lean) corresponds to an increasing clique word or the sentinel word. The latter adds one only for $q>0$. For $q=0$ there is one empty word. These are counts of sets, with each set counted once regardless of its realizing extensions. The [suffix count](lean/MathProofs/HasseJump/GridReduction.lean) is parsimoniously hard for the library’s bounded clause width counting class. The [natural or binary count](lean/MathProofs/HasseJump/GridCounter.lean) uses one call and the explicit subtraction.
* **Batch.** A [single validity flag](lean/MathProofs/HasseJump/GridFlag.lean) asks whether zero-based index one exists if $q>0$, or index zero otherwise. This decides Clique. The [cost transfer](lean/MathProofs/HasseJump/GridConsequence.lean) uses the first entry of the list of index replies. The grid does not give an unconditional separation or a hardness result for unweighted cardinality queries.

| Pushed checkpoints | Contents |
|---|---|
| `95ec286163`, `757f49e6d5`, `26ee2118d0` | Block numbering, palette, score characterization, replay, sorted cliques and padding |
| `d8ed9c0c88`, `231330c784`, `cbc4078665` | Matrix construction, saturation, threshold and counting reductions, binary answers and batch flags |
| `bdefda4061`, `9c4bd7a224`, `cc77b0386f` | Umbrella and audit, paper and extended replay, comparison from the optimum and exact realized bump sets |
| `0adeea9784` | Proof map, preprint README and research notes |

### Tranche 76 checks

**UNVERIFIED.** The proof, audit, replay, paper and map sources are at `0adeea9784c860830606919d0be8dffc1fb87a53`. No installation, Lean invocation, build or PDF render on nibbles. Preflight reported 32,386,536 KiB physical RAM and 14,031,212 KiB available. The assigned `-M24576` exceeds the local half-RAM limit. Available memory also falls short of the required cap plus 4 GiB. The cap was left unchanged. The last completed library audit covers tranche 21. The [repairs after `verify-20261227a`](#tranche-57) still need a fresh build. There is no new kernel or axiom log.

| Audit root | Imports from source | Pending Lean checks |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 277 with 226 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 784 explicit axiom queries, 43 examples, 12 execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 238 with 138 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 27 joint proofs | 294 explicit axiom queries, 28 examples, seven execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 935 with 883 HasseJump including the umbrella, 43 HasseTreedepth and nine URMTreewidth | 5,508 explicit axiom queries, 309 examples, 90 execution blocks and the sweep |

**Source checks.** The three import walks reached 995 distinct project files including their roots, without cycles. HasseStarForest was read at #194 commit `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Toolchain and manifest match the pin. All 22 changed Lean files are reachable. There were no occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` outside comments and strings in these sources. The umbrella imports all 20 grid modules. Delimiters balance in them, the umbrella and the new audit section. All 158 new public declarations have paired `#check` and `#print axioms` commands. The full audit adds seven examples and one execution block. These are source checks only. TeX has balanced braces and environments, 196 unique labels and 410 resolved references. The new subsection cites 51 distinct grid names and the namespace.

**Finite checks.** Eleven of 93 Python replays passed on nibbles under Python 3.12.3 with default inputs and assertions enabled. Reproduce from the [research directory](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-76-replays) in Bash.

```bash
for f in jump_{grid,weighted_ports,weighted_index,required_subsets_signed,band,scc,two,assembly,interval,atoms,distinct}_replay.py
do
  python3 -B -u "$f" || exit 1
done
```

The [grid replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_grid_replay.py) checked 304 exhaustive and 45 seeded cases, 876 source cliques, 876 full unpadded sets and 1,149 full padded sets. It constructed 2,025 extensions and excluded 1,475,364 candidate extra pairs. Tiny orders gave 13,482 matching comparisons across 162 weightings. Both readings of 29 tapes through 384 vertices passed, as did two negative controls. The ten earlier replays are unchanged.

| File | SHA-256 |
|---|---|
| [Grid replay](research/reports/2026-11-29-hasse-jump-treewidth/jump_grid_replay.py) | `4c5c36dbdf169fac7b5784f9b9f53e327d232d82f73c1bad946379bfb72020d2` |
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 76 | `078225eeb168be143da428980299fc44c77739a0e0bef5fdc3d3c3245c74f857` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [command forms](#tranche-64-checks), [joint setup](#tranche-55-checks), [tranche 74 order](#tranche-74-checks) and [preceding checks](#tranche-75-checks). Use Lean 4.35.0 with `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep separate fresh build, audit and kernel logs. Use `--trust=0 -DwarningAsError=true` for each audit. Repeat the marker scan and inspect every explicit and swept axiom report. Allow only `propext`, `Classical.choice` and `Quot.sound`.

1. Build `MathProofs.HasseJump` once from fresh objects at the pushed head. Keep one build per worktree. Review pending diagnostics and record the focused result separately.
2. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`, retaining the solver and `AtomAudit` checks.
3. With fresh joint scratch and current #196 objects first, compile the 27 joint proofs against the #194 pin above. Run `JumpStarAudit` and `leanchecker --fresh -v JumpStarAudit`, retaining `DistinctPositionAudit`.
4. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Retain `SweepAudit` and `StrongComponentAudit`. In `GridAudit`, for $n=q=2$ expect eight blocks and 48 vertices. Check $0\to19$, the absence of $18\to1$ and the presence of $20\to1$. The reversed input pays for $18\to21$ and penalizes $20\to19$ in the signed version. Padding pays for $22\to23$. Expect index words `[]` for $q=0$ and `[true]` for $q=2$. Review `widths`, `weighted_extension`, `actual`, `full_count`, `pts_query`, `hard_count`, `pull_binary`, `collapse_value` and `collapse`.
5. [Render twice and inspect the PDF](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:grid-hardness` and all pending changes since tranche 42. The tracked PDF remains the coordinator’s 56-page render from `498db6e48144`. Refresh the PDF, page count, digests and status after inspection.

## Tranche 77

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** On nibbles the fetched PR #196 head and branch both matched `51eddee374e0e30da89a0dce09d4f2d28d2bfc76`. Reset the assigned worktree to the fetched head and confirmed a clean checkout before writing. Pushed checkpoints to `research/hasse-jump-treewidth` on the existing draft. See the [proof map](lean/docs/hasse-jump.md#tranche-77-drafts), [preprint](preprints/hasse-jump-treewidth/README.md#tranche-77-draft) and [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-77-replays).

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial | Incident covers bound exact width search and extend the sufficient conditions for the guarded report. The automatic solver and its costs await verification. Finding a single exact-width witness in $2^{O(w\log(w+2))}\operatorname{poly}(n)$ time for every order remains open here. |
| G2 | Open for joint verification | No changes to the pinned #194 reduction or its conditional decision premise. The 27 joint proofs, joint audit and kernel replay remain due. |
| G3 | Closed earlier | The counting implication at Hasse treewidth is unchanged. |
| G4 | Partial | The draft characterizes separated palettes and computes a factor-two interval for either ordinary palette. Orientation at height at most two preserves the palette and length. General minimum-palette discovery in FPT time and polynomial generation of the earlier sparse and signed packets for each fixed palette remain open. Tranche 76's conditional obstruction for independent weights still applies. |
| G5 | Closed earlier | The height-two count with known optimum and forced private bump set is unchanged. |

**G1.** Let $h$ be the largest minimum cover size of the edges [incident to an inseparable set](lean/MathProofs/HasseJump/BagAtomLocalCover.lean). The cover can include exterior vertices. A [direct decomposition](lean/MathProofs/HasseJump/BagAtomLocalWidth.lean) gives $w\le h$. At cutoff $L$, $a_L\le h+Lh^2$. If $L\ge\max(2,w)$, [rerouting after a clique deletion](lean/MathProofs/HasseJump/BagAtomLocalReach.lean) yields $h\le\max(2,a_L)$. Comparing $(a_w+2)^{w+1}$ and $(h+2)^{w+1}$ gives [exact joint time](lean/MathProofs/HasseJump/BagAtomLocalCost.lean) $C((h+2)^{219(w+1)}(n+1))^E$. The order is the sole input. The complete-table lower bound concerns writing the entire explicit output.

**G4.** A cut counts different pairs of incoming and outgoing exterior neighbourhoods. Minimize the maximum single count and separately the maximum sibling sum with a floor of one. [Disjoint occupied colours at unions](lean/MathProofs/HasseJump/ExpressionCutExact.lean) are feasible exactly at and above the second bound. The [unrestricted minimum](lean/MathProofs/HasseJump/ExpressionCutBounds.lean) lies between the two bounds. The [list machine](lean/MathProofs/HasseJump/ExpressionCutTime.lean) computes both numbers in time polynomial in $2^n+n$. The [second interval](lean/MathProofs/HasseJump/ExpressionCutLocalTime.lean) costs a polynomial in $2^R+n$ for $R$ the maximum number of order profiles in a component. It uses the unrestricted palette identities for quotients and component unions. Its endpoints are exact through two. [Local.writer_iff](lean/MathProofs/HasseJump/ExpressionCutFamily.lean) characterizes FPT in the ordinary minimum $k$ for writing all $3^R$ masks on the tree machine by $R\le f(k)+e\lfloor\log_2(n+1)\rfloor$. This sufficient condition for charging the interval algorithm need not be necessary for computing just two numbers. The new term construction uses choice and has a length bound. No machine cost for emitting the separated witness is claimed.

At height at most two, [the minimum palettes and feasible lengths agree](lean/MathProofs/HasseJump/FlatPalette.lean), as do [all cut tables](lean/MathProofs/HasseJump/FlatCuts.lean). The [polynomial translation](lean/MathProofs/HasseJump/FlatCost.lean) emits one instruction per input instruction, reversing link operands where needed. The [supplied-tape costs](lean/MathProofs/HasseJump/FlatQueryTime.lean) use the directed allowance at $k$ for the report and $k+2$ for conditioning and indexing. The correctness results require a presentation of the height-bounded order. The time bounds allow malformed tapes.

| Pushed checkpoints | Scope |
|---|---|
| `11b7bfc7bb`, `0cfd0df2bc`, `7f5c41b0c9` | Incident covers, rerouting and boundary extension. Cut lower bound, colour assignment, separated unions and tape replay. |
| `ebb85e10d4`, `b7456bbccf` | Exact joint computation, incident replay, subset recurrence and two minima. |
| `ec07c34a1b`, `4083c8dbf3`, `3895aed585`, `30adbc996f` | Height-two conversion and replay, equality of cut tables, numerical implementation, costs and query equivalence. |
| `592b066429`, `b111392d0c` | Umbrella and audits, list replay, component quotients, family criterion and local replay. |
| `a33337d38a`, `8fe58b279b` | TeX, preprint README, proof map and research notes. |

### Tranche 77 checks

**UNVERIFIED.** Proofs, audits, replays, paper and proof map are at `8fe58b279b43696ca9cf5db25de09f2744ad9d46`. No installation, Lean invocation or PDF render on nibbles. At preflight the machine reported 32,386,536 KiB physical RAM and 16,075,976 KiB available. The required `-M24576` exceeds half the physical RAM. Available memory also fell short of the cap plus 4 GiB. The cap was left unchanged. The [source repairs after `verify-20261227a`](#tranche-57) still need a fresh build. The last completed library audit covers tranche 21.

| Audit source | Project imports by static walk | Commands in the source |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 283 including 232 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 829 axiom queries, 47 examples, 12 execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 238 including 138 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 27 joint proofs | 294 axiom queries, 28 examples, seven execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 965 including 913 HasseJump with the umbrella, 43 HasseTreedepth and nine URMTreewidth | 5,731 axiom queries, 321 examples, 92 execution blocks and the sweep |

**Static checks.** The import walks reached 1,025 distinct sources including the three audit roots, without cycles. The HasseStarForest sources came from #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Toolchain and manifest match that pin. All 33 changed Lean files are reachable. The scans found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` outside comments and strings. The umbrella imports all 30 new modules. Their delimiters, the umbrella and the added audit sections balance. The full audit pairs `#check` and `#print axioms` for all 223 new public declarations. The focused audit includes the 45 incident-cover pairs. These commands have not run. TeX has balanced braces and environments, 204 unique labels and 425 resolved references. The new subsections' Lean references match the source names.

**Finite checks.** All 98 Python replays passed on nibbles with Python 3.12.3, default inputs and assertions enabled. This includes [five new files](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-77-replays). The [separator program](research/reports/2026-11-29-hasse-jump-treewidth/jump_separator_program_replay.py) checked 48,440 queries across 408 orders. The initial local-interval cases all had coincident endpoints, so a coverage assertion requiring an open interval failed. Adding the undirected pentagon supplied that case and the rerun passed. The assertion is retained. Reproduce the full set in the research directory.

```bash
for f in *.py
do
  python3 -B -u "$f" || exit 1
done
```

| New replay | Evidence | SHA-256 |
|---|---|---|
| [Incident covers](research/reports/2026-11-29-hasse-jump-treewidth/jump_atom_local_replay.py) | 4,548 orders, 110,898 inseparable sets, 35,522 cutoffs and 66,496 tape records | `1f2c9c688e5d7cc17b75e47a9fa108afb263be3e6984fbd78c3c8c76a9e07481` |
| [Cut palettes](research/reports/2026-11-29-hasse-jump-treewidth/jump_cut_palette_replay.py) | 1,065,476 trees, 28,520 tapes and 635 exact minimum comparisons | `90b5fbe4d68bbab2213b4333473ff989fd6a885b3b8f085a91329ce60e77c056` |
| [List machine](research/reports/2026-11-29-hasse-jump-treewidth/jump_cut_table_replay.py) | 11,628 trials, 57,386 rounds and 896,330 support comparisons | `384b3c54938991f4ce3f45c97ea805a4bdc8e8fe75e913bbaa3d189646866b0e` |
| [Local quotients](research/reports/2026-11-29-hasse-jump-treewidth/jump_cut_local_replay.py) | 565 intervals, including $[3,4]$ on the undirected pentagon with minimum three | `1fc781ef3552a9cef922e06aa1632a786b85a3576b904eb7e68e160bf2a99b5d` |
| [Flat orientation](research/reports/2026-11-29-hasse-jump-treewidth/jump_flat_orientation_replay.py) | 13,338 tapes, 946 height-bounded orders, 28,423 cuts and 191 shortest lengths. The three-chain fails at height three. | `5b0bfee92bf8d0dab6901020d97c6401b17427847525164c3385960e307891b1` |

| Paper source | SHA-256 |
|---|---|
| [TeX](preprints/hasse-jump-treewidth/paper.tex), tranche 77 | `4563256f58a2e91ea4e2b1823d7e72184b87df9fda2af1886924a0ec4abe5891` |
| [PDF](preprints/hasse-jump-treewidth/paper.pdf), coordinator tranche 42 | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [command forms](#tranche-64-checks), [joint setup](#tranche-55-checks), [tranche 74 order](#tranche-74-checks) and [preceding checks](#tranche-76-checks). Use Lean 4.35.0 with `-M49152` throughout and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep separate fresh build, audit and kernel logs for the pushed head. For each audit use `--trust=0 -DwarningAsError=true`. Repeat the marker scan and inspect every explicit and swept axiom report, permitting only `propext`, `Classical.choice` and `Quot.sound`.

1. Build `MathProofs.HasseJump` with fresh objects, one build per worktree. Check the previous diagnostics against this log.
2. Run `HasseJumpSolutionAudit` and `leanchecker --fresh -v HasseJumpSolutionAudit`. Record the focused result separately. Check `IncidentAudit` including `width_le_number`, `le_population`, `exact_range`, `writer_iff` and `cover_time`.
3. In fresh joint scratch put current #196 objects first and use the #194 pin above. Compile all 27 joint proofs before `JumpStarAudit`. Retain `DistinctPositionAudit` and run `leanchecker --fresh -v JumpStarAudit`.
4. Run `HasseJumpAudit` and `leanchecker --fresh -v HasseJumpAudit`. Retain `GridAudit` and earlier checks. In `CutPaletteAudit` expect $(1,1)$ on the empty order and $(2,3)$ directed versus $(1,2)$ undirected on the three-chain. The directed trial fails at $(2,2)$ and passes at $(2,3)$. The largest quotient has 27 masks. On two vertices a reversed link followed by a redundant forward link gives two forward links. Review `exact_iff`, `Numeric.run_iff`, `Numeric.time`, `Local.spec`, `Local.writer_iff`, `Flat.shortest`, `Flat.translated` and `Flat.same_walk`.
5. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) including `sec:incident-width`, `sec:cut-palette`, `sec:flat-links` and pending changes since tranche 42. The tracked PDF remains the 56-page render at `498db6e48144`. Refresh the PDF, page count, hashes and status after inspection.

## Tranche 78

**28 December 2026 UTC · PARTIAL and UNVERIFIED.** On nibbles the fetched PR #196 head and branch both matched `c747948ec06d41e9419fa14157e1fb625b1ecbdd`. Reset the assigned worktree to this commit before writing and confirmed clean status. Pushed to the existing draft branch `research/hasse-jump-treewidth`. See the [proof map](lean/docs/hasse-jump.md#tranche-78-drafts), [preprint](preprints/hasse-jump-treewidth/README.md#tranche-78-draft) and [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-78-replays).

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial | No new solver claim. The automatic bound awaits verification. Finding a single exact-width witness within $2^{O(w\log(w+2))}\operatorname{poly}(n)$ on every order remains open here. |
| G2 | Joint verification pending | The new [helper](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) fixes package routing for the verification plan. The pinned reduction, conditional implications and 27 joint proofs are unchanged. The fresh joint run and kernel replay remain due. |
| G3 | Closed earlier | The counting implication at Hasse treewidth is unchanged. |
| G4 | Partial | New exact discovery bound, polynomial discovery on forest quotients, unweighted query costs and explicit output obstruction at palette three. Fixed-parameter discovery in the unrestricted minimum palette remains open, as does polynomial generation of the earlier sparse and signed packets at each fixed palette. Tranche 76's conditional weighted obstruction still applies. |
| G5 | Closed earlier | The height-two count with known optimum and forced private bump set is unchanged. |

**Discovery.** A [safe colour rectangle](lean/MathProofs/HasseJump/ExpressionSaturate.lean) must lie wholly in the target. Append all safe links of distinct colours before checking each candidate. The [completeness induction](lean/MathProofs/HasseJump/ExpressionSaturateExact.lean) uses future matrices only in the proof. The [list machine](lean/MathProofs/HasseJump/ExpressionSaturateTime.lean) finds the least palette $k$ and a named tape from the order in time and written size polynomial in $(k+1)^n+n$. The tape has at most $1+k^2$ times the shortest length at that palette. This removes $2^{k^2}$ from the directory size for this task. The earlier shortest-length guarantee is stronger.

**Certification.** [Peel](lean/MathProofs/HasseJump/ExpressionForestPeelProof.lean) vertices of surviving degree at most one in the undirected cover graph on distinct order profiles. [Reverse insertion](lean/MathProofs/HasseJump/ExpressionForestRebuild.lean) retires each new child before its parent's surrounding operations. [Restoring clones](lean/MathProofs/HasseJump/ExpressionForestProfiles.lean) gives one tape of length at most $5n+1$ on three colours for both readings. [Combining with the cutoff through two](lean/MathProofs/HasseJump/ExpressionForestExact.lean) gives polynomial minimum-palette synthesis on this class.

**Components.** Use zero requested vertices at each certified index and the local profile count otherwise. The certification rule is the same for both readings. For request sizes $s_i$ and local minima $k_i$, the [assembled tape](lean/MathProofs/HasseJump/ExpressionSaturatePeak.lean) costs a polynomial in $W+n$ where $W=\max_i (k_i+1)^{s_i}\le (s+2)^s$ for $s=\max_i s_i$. Empty maxima are zero. The [unweighted queries](lean/MathProofs/HasseJump/ExpressionSaturateQueries.lean) use the undirected bound with request size added for conditioning and indexing. This includes the [slot compiler](lean/MathProofs/HasseJump/ExpressionSaturateAllowance.lean) and preserves the earlier list at each optimal index.

**Limit of the method.** For the [explicit colouring lists](lean/MathProofs/HasseJump/ExpressionSaturateWriter.lean), the tree machine admits a fixed-parameter writer on a family exactly when $W\le g(k)(n+1)^e$ throughout the family. Chains now pass. A [pentagon with a growing tail](lean/MathProofs/HasseJump/ExpressionSaturateObstruction.lean) forces at least $4^N$ rows on $N=t+5$ vertices. The [separate three-colour construction](lean/MathProofs/HasseJump/ExpressionSaturateTail.lean) has $15+5t$ instructions and gives $k_U=k_D=3$. This obstruction concerns a particular output format. The running time required for a single minimum-palette tape is a separate question.

| Pushed checkpoints | Scope |
|---|---|
| `6adb495d77`, `84ffd1da2c`, `2cb646afb5` | Safe links, joint plan, exact palette search and concrete replay |
| `6d25b8cb01`, `28d5532097` | Numerical implementation, search and cost |
| `bb96695166`, `6eafed8a6a`, `0c36d6ab29`, `4d6b690517` | Leaf substitution, elimination, reconstruction, replay and forest quotient certification |
| `7b573e631d`, `8c90e849e6`, `2d12711b21`, `732427e550` | Local assembly, inheritance, mixed tests and directory criterion |
| `b8338c0c6d`, `5d5cfde67f`, `ff0d5839ba`, `3d56752911` | Unweighted queries, guard comparison, pentagon obstruction, umbrella, audit and replay |
| `79948d0e58`, `d86d87f55d`, `985fb80a6f` | TeX, joint log checks, proof map and READMEs |
| `e44f8e7f3b`, `559f8c897a` | Sharp palette bound, expanded audit and updated paper |
| `2e2dfe9cd1` | Preflight all 43 shared modules and the Lake configuration |

### Tranche 78 checks

**UNVERIFIED.** The code, paper and proof map are at `2e2dfe9cd18d865ba6d77aa18263ef9c39e141f5`. No installation, Lean or Lake invocation, or PDF rendering on nibbles. Preflight showed 32,386,536 KiB of physical RAM and 16,440,216 KiB available. The required `-M24576` exceeds the local half-RAM limit. Available memory also fell short of the cap plus 4 GiB. No lower cap was used. The last completed library audit covers tranche 21. Check the [old diagnostics and repairs](#tranche-57) in the fresh build.

| Audit source | Project imports by static walk | Commands in the source |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 283 including 232 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 829 axiom queries, 47 examples, 12 execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 238 including 138 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 27 joint proofs | 294 axiom queries, 28 examples, seven execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 998 including 946 HasseJump with the umbrella, 43 HasseTreedepth and nine URMTreewidth | 5,973 axiom queries, 328 examples, 94 execution blocks and the sweep |

**Static evidence.** The committed source walk reached 1,058 distinct sources including the three audit roots without cycles. It found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` outside comments and strings. All 37 changed Lean files were reachable with balanced delimiters. The umbrella directly imports all 33 new modules. All 242 new named public declarations have fully qualified `#check` and `#print axioms` pairs in the full audit. These commands have not run. The documentation check resolved all 102 added links, checked the seven hashes below and covered all 35 changed library source paths. TeX had balanced braces and environments, 211 unique labels, 440 resolved references and 65 new Lean name occurrences matching the source.

**Finite evidence.** All 102 mathematical replays passed on nibbles with Python 3.12.3, default inputs and assertions enabled. The earlier run exited zero, with exactly one start and pass for each of the 98 scripts tracked at `c747948ec06d` and no changed predecessor scripts. The separator program compared 48,440 queries over 408 orders. The solution replay checked 1,048,044 list trials. The [four new mathematical replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-78-replays) passed separately. The new checks include 486 exact minimum comparisons through four vertices, 109,048 partial-colouring keys, 7,988 restored readings of eligible orders through five vertices, six mixed component cases, 17 pentagon tails through 128 vertices and 384 compiler bounds. These checks test mathematical predictions and algorithm implementations in Python.

To reproduce all 102 replays and the separate static preflight from the research directory, make the pinned #194 commit available to Git and run the following loop. The joint helper defaults to source inspection.

```bash
for f in *.py
do
  python3 -B -u "$f" || exit 1
done
```

| Source | SHA-256 |
|---|---|
| [Partial colourings](research/reports/2026-11-29-hasse-jump-treewidth/jump_saturate_palette_replay.py) | `048e29285b845bb7c3f49c668f0b74f692b2e0b5398767e2d1b265373edb2e85` |
| [Forest certificates](research/reports/2026-11-29-hasse-jump-treewidth/jump_forest_palette_replay.py) | `47b406aeaeda0a7c88d8311957c824d417da6510914eabc9130e3a7d172c1717` |
| [Component assembly](research/reports/2026-11-29-hasse-jump-treewidth/jump_saturate_assembly_replay.py) | `cd8831d5cdf70b598ca191ca48bcfc99f2d6d651fd3888155977229da9782e62` |
| [Pentagon obstruction](research/reports/2026-11-29-hasse-jump-treewidth/jump_saturate_obstruction_replay.py) | `d4c9b7a8e7ef0dbacae691131ec7b0259133524c63a1a4d46c133495553d864b` |
| [Joint helper](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) | `5da3e38e4f5041937597ae670c94f256a36998c09ed001709c44665927f02d21` |
| [TeX, tranche 78](preprints/hasse-jump-treewidth/paper.tex) | `f2ed0b227a1cf12478c0a25e1187e81eb41cceed33a3f624a9a656ec773bb2a4` |
| [PDF, coordinator tranche 42](preprints/hasse-jump-treewidth/paper.pdf) | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Joint preflight.** The dependency plan matches [the tranche 74 order](#tranche-74-checks) and uses #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The toolchain, Lake configuration, manifest and all 43 shared HasseTreedepth sources match. Both HasseTreedepth source trees have Git tree ID `2a255ff3410e1ddc87ebf5864f83258f148b4768`. Lean 4.35.0's `SearchPath.findWithExt` in `Lean/Util/Path.lean` selects the first root containing the package directory before testing for the requested submodule. Simply placing #196 before #194 on `LEAN_PATH` can therefore hide HasseStarForest.

The new helper puts the three project families under one fresh scratch package root. It routes HasseJump and HasseTreedepth to #196 and HasseStarForest to #194. A path-only fixture routed 211 inputs including 43 deliberately ambiguous shared paths and rejected a missing object and wrong pin. Synthetic log tests accepted a complete 238-module inventory with 294 dummy reports and rejected six defective variants, including an extra axiom and missing or duplicated results. These fixtures used no Lean objects or real axiom reports. The default helper mode only reads the sources. The coordinator run is outstanding.

**Coordinator handoff on bakkie.** Use Lean 4.35.0 with `-M49152` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use one build per worktree. Keep fresh build, audit and kernel logs for the exact head. Repeat the marker scan and inspect every explicit report and every imported-declaration sweep. Allow only `propext`, `Classical.choice` and `Quot.sound`. Use the [local command forms](#tranche-64-checks) and retain the [preceding checks](#tranche-77-checks).

1. Build `MathProofs.HasseJump` from fresh objects. Check the earlier failed-build diagnostics against this log. Record any focused result separately.
2. Compile `HasseJumpSolutionAudit` under `--trust=0 -DwarningAsError=true` and run `leanchecker --fresh -v HasseJumpSolutionAudit`. Retain `IncidentAudit` and the preceding solver checks.
3. Prepare fresh inputs for #196 and the pinned #194 in their respective `lean/.lake/build/lib/lean` directories. Keep their logs. The [joint helper](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) checks object presence only. From #196's `lean/`, with `root194` the absolute path to the pinned worktree and `scratch_parent` an existing private scratch directory, use the command below. It builds the 27 modules in order and `JumpStarAudit` with the same trust and warning settings, checks the sweep and axiom inventory, then runs `leanchecker --fresh -v JumpStarAudit`. Preserve the printed scratch directory and inspect `DistinctPositionAudit` and earlier checks.
4. Compile `HasseJumpAudit` with the same settings and run `leanchecker --fresh -v HasseJumpAudit`. In `SaturationAudit` expect 27 keys for three names and two colours. On the three-chain the two endpoints sharing one colour allow no directed rectangle and two symmetric links. On the empty two-colour trial expect an empty instruction followed by two links. Check 13 instructions on the three-chain, the 15-instruction pentagon base, the deletion prefix `[6,5]` on the two-vertex tail, seven profiles and spread three. Inspect `Saturated.spec`, `Saturated.time`, `Woods.minimum`, `Local.time`, `Local.writer_iff`, `Local.indexing_time`, `Pentagon.obstruction` and `Pentagon.three`.
5. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:saturate`, `sec:palette-forest`, `sec:palette-local` and pending changes since tranche 42. The tracked PDF remains the 56-page coordinator render at `498db6e48144`. Refresh the PDF, hashes, page count and status together after inspection.

```bash
lake env python3 -B ../research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py \
  --run "$root194" "$scratch_parent"
```

## Tranche 79

**29 December 2026 UTC · PARTIAL and UNVERIFIED.** On nibbles the fetched branch and PR #196 head matched `c814234558b3698c36bb202b44b8c1cea0a0ff1c`. Reset the assigned worktree to the fetched head and confirmed it was clean before writing. Checkpoints went to the existing draft branch `research/hasse-jump-treewidth`. See the [proof map](lean/docs/hasse-jump.md#tranche-79-drafts), [paper summary](preprints/hasse-jump-treewidth/README.md#tranche-79-draft) and [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-79-replays).

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial | The automatic bound awaits verification. Finding a single exact-width witness within $2^{O(w\log(w+2))}\operatorname{poly}(n)$ on every order remains open here. |
| G2 | Joint verification pending | The pinned #194 preflight passed again. Fresh builds, the joint audit and kernel replay remain due. No change to the joint reduction or implications. |
| G3 | Closed earlier | The counting implication at Hasse treewidth is unchanged. |
| G4 | Partial | Written results on shortest synthesis, guided discovery, a polynomial test, the permutation reduction and unweighted queries. General fixed-parameter generation of a suitable order or guide remains open. So does polynomial generation of sparse and signed packets at fixed palette. The tranche 76 conditional weighted obstruction still applies. |
| G5 | Closed earlier | The height-two count with known optimum and forced private bump set is unchanged. |

**Substitution.** On a support $S$ use each vertex's outgoing and incoming target neighbourhoods outside $S$. A [replacement](lean/MathProofs/HasseJump/ExpressionExteriorTrack.lean) must give each new vertex a witness of the same colour and exterior row in the old term. It must satisfy the same future test. [At a fork](lean/MathProofs/HasseJump/ExpressionExteriorFork.lean) replace one endpoint at a time, then restrict the paired rows to the smaller exterior of the parent. This allows shared colours at a fork, multiple witnesses using one old vertex and changes in the partition. [Pruning](lean/MathProofs/HasseJump/ExpressionExteriorLength.lean) stays inside the allowed supports.

**Exact search.** With a list $D$ of allowed supports and $V(a)=(a+1)^a2^{a^2}$, a [trial](lean/MathProofs/HasseJump/ExpressionExteriorTrial.lean) uses at most $|D|V(a)$ table entries. The [guided solver](lean/MathProofs/HasseJump/ExpressionExteriorMinimum.lean) finds a shortest named tape at the least feasible palette. The [screened cost](lean/MathProofs/HasseJump/ExpressionExteriorGuard.lean) is polynomial in the joint input size plus $V(b)$ with $b$ the guided minimum on success and zero on failure. The record on failure is $(n+1,n,[\,])$. A presentation of an empty order uses an instruction. [All supports](lean/MathProofs/HasseJump/ExpressionExteriorAll.lean) give time and written size polynomial in $2^n+V(k)+n$ for the shortest tape at the unrestricted minimum $k$. This is single exponential for $k^2=O(n)$. The separate tranche 78 palette bound may be smaller for large $k$.

**Numerical criterion.** A listed binary partition pays the sum of the two exterior row counts at each split. The [polynomial estimate](lean/MathProofs/HasseJump/ExpressionExteriorEstimate.lean) minimizes the largest charge with a floor of one and returns zero if no partition exists. On success $b\le e\le 2b$. Two incomparable vertices with all supports listed attain the ratio two. [Generating a permutation](lean/MathProofs/HasseJump/ExpressionExteriorEquivalence.lean) whose intervals admit a $g(k)$-colour presentation is equivalent to generating a tape under the same bound, counting both time and output. This includes $g(k)=k$. If $g$ may vary, a [positive estimate bounded in the parameter](lean/MathProofs/HasseJump/ExpressionExteriorScreenTime.lean) on the interval list is equivalent. In the undirected reading this suffices for [unweighted feasible-set counts, jump number and a minimum-jump extension](lean/MathProofs/HasseJump/ExpressionExteriorReports.lean).

**Two families.** The [pentagon-tail family](lean/MathProofs/HasseJump/ExpressionExteriorTails.lean) admits exact discovery with a polynomial guide at palette three despite the earlier list obstruction. On a loopless target with distinct pairs of full rows, [first contact](lean/MathProofs/HasseJump/ExpressionExteriorContact.lean) forces a listed support of size at most the palette containing both ends of an edge. For $m$ disjoint comparisons from $i$ to $m+i$, the [unrestricted optimum](lean/MathProofs/HasseJump/ExpressionExteriorPairs.lean) is two and the [input-interval optimum](lean/MathProofs/HasseJump/ExpressionExteriorSharp.lean) is $m+1$ for every positive $m$. The input numbering alone therefore cannot certify bounded discovery.

| Pushed checkpoints | Scope |
|---|---|
| `facbe0a629`, `1b1181f68b`, `0e220147d0`, `d090221535` | Exterior substitution, row numbering, guided pruning and concrete replay |
| `bf20513d10`, `ccf8ac0c03`, `c193978c7a`, `f3008595c6` | Slots, exact simulation, numerical rounds, layout conversion, trial and scan costs |
| `baedcf15b8`, `7b1a2ce782`, `a4e6b42dd7` | Unrestricted search, interval lists and discovery equivalences |
| `df8c709fd0`, `2afc250580`, `f2389b840d` | Pentagon-tail shortcut, first contact, sharp matching bound and replay |
| `dcef93170f`, `c784a98f7a` | Jump reports, audit wiring and paper |
| `7c7aa9a71f`, `7f23a47971`, `6217ddd6dd`, `10ddd19eaf` | Polynomial screen, guarded cost, layout replay, numerical permutation criterion, TeX, READMEs and proof map |
| `299c0c1e4d` | Explicit inputs and failure branch in cost proofs |

### Tranche 79 checks

**UNVERIFIED.** The code, paper and proof map are at `299c0c1e4d21da64e86cf55b1fc5ac346af4c96f`. Preflight on nibbles showed 32,386,536 KiB physical RAM and 15,953,420 KiB available. The required `-M24576` exceeds half the physical memory. Available memory also fell short of that cap plus 4 GiB. No smaller cap, installation, Lean or Lake invocation or PDF rendering was used. The last completed library audit covers tranche 21. Recheck the [earlier build diagnostics and repairs](#tranche-57) against the fresh log.

| Audit source | Project imports by static walk | Commands in the source |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 283 including 232 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 829 axiom queries, 47 examples, 12 execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 238 including 138 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 27 joint proofs | 294 axiom queries, 28 examples, seven execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 1,030 including 978 HasseJump with the umbrella, 43 HasseTreedepth and nine URMTreewidth | 6,168 axiom queries, 338 examples, 96 execution blocks and the sweep |

**Static evidence.** The import walk found 1,090 distinct sources including the three audit roots, no import cycles and no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` outside comments and strings. All 41 changed Lean sources were reachable with balanced delimiters. The umbrella imports 32 new modules directly. All 195 new or newly public named declarations have fully qualified `#check` and `#print axioms` pairs. None of these Lean commands have run. The proof map links all 40 changed library paths. All 101 added local links resolved and the seven hashes below matched. The TeX has balanced braces and environments, 220 unique labels, 449 resolved references and 73 new Lean name occurrences matching the audit inventory, excluding the namespace.

**Finite evidence.** The four [new mathematical replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-79-replays) passed on nibbles with Python 3.12.3, default inputs and assertions enabled. The occupied-colour search agreed with concrete closure on 13,459 keys and with the earlier inverse search on 102 unrestricted minima and 144 restricted trials. The ordered numerical scan agreed with sparse expansion on 155 rounds. The independent partition oracle compared 2,014 permutations. The guide screen agreed with tree enumeration for 67,956 budgets in 12,960 cases, including 8,310 failures, 4,650 compiled witnesses and 96 tight upper estimates. All 102 predecessor mathematical scripts and the separate joint preflight passed. The combined logs have exactly one start and pass for each of the 103 predecessor scripts. Their sources are unchanged. This gives 106 passing mathematical replays. The separator program covered 408 orders and 41,968 prefixes. The solution replay covered 1,048,044 list trials.

The [joint preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) matched #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` on toolchain, configuration, manifest and all 43 shared sources. The source plan has 181 local imports, 30 companion imports and 27 joint proofs. Reproduce the Python checks from the research directory with the pinned Git commit available locally.

```bash
for f in *.py
do
  python3 -B -u "$f" || exit 1
done
```

| Source | SHA-256 |
|---|---|
| [Exterior search](research/reports/2026-11-29-hasse-jump-treewidth/jump_exterior_search_replay.py) | `ada59ea50a309d2dfbbf113700fd352b75b0dd49540b9ca34123cd94547078c3` |
| [Numerical rounds](research/reports/2026-11-29-hasse-jump-treewidth/jump_exterior_machine_replay.py) | `8778955a97215c6024c4aaecb8c766f8ef97870321f2c07679faadee46e7ee94` |
| [Permutation and span](research/reports/2026-11-29-hasse-jump-treewidth/jump_exterior_span_replay.py) | `2d64b51fd21e744f242989e8600fda63ed397bc5b5a152c09750284c8365b1d4` |
| [Guide screen](research/reports/2026-11-29-hasse-jump-treewidth/jump_exterior_layout_replay.py) | `551c64d7d51d5d7d8c476f8ba0abfcc70520f0523155610ba66b1b8111b3b524` |
| [Joint helper](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) | `5da3e38e4f5041937597ae670c94f256a36998c09ed001709c44665927f02d21` |
| [TeX, tranche 79](preprints/hasse-jump-treewidth/paper.tex) | `4504d770646ef6ed42e334a9d550cac0762405656690bc2ee9a84ef1ee379a50` |
| [PDF, tranche 42](preprints/hasse-jump-treewidth/paper.pdf) | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Follow the [tranche 78 build order and joint overlay instructions](#tranche-78-checks) and [local command forms](#tranche-64-checks) for this exact head. Use Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `-M49152` and one build per worktree. Preserve the fresh library build log and all audit and kernel logs.

1. Build `MathProofs.HasseJump` from fresh objects. Repeat the marker scan. For all three audits use `--trust=0 -DwarningAsError=true`, inspect all explicit axiom reports and declaration sweeps, and run `leanchecker --fresh -v` on each audit. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
2. Check `HasseJumpSolutionAudit`, the pinned `JumpStarAudit` with the helper and fresh companion objects, then `HasseJumpAudit`. Retain the earlier checks. In `ExteriorAudit` expect three-chain row indices 0 and 1 in the directed reading and 0 for both endpoints in the symmetric reading, 16 masks, 1,152 slots, 25 interval entries and pentagon leaves in order. Expect estimates 1, 0 and 2 for the listed empty support, omitted empty support and two-chain respectively. Check the empty instruction versus failure.
3. Inspect `replace_pair`, `simulate`, `spec`, `discover_time`, `Screen.bounds`, `Screen.guarded`, `exact_discovery`, `Screen.order_criterion`, `Layouts.reports`, `separation` and `Matching.sharp`. Record any partial build separately.
4. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) including `sec:exterior`, `sec:exterior-order`, `sec:exterior-span` and pending changes since tranche 42. The tracked PDF remains the 56-page coordinator render at `498db6e48144`. Refresh the PDF, hashes, page count and status together after inspection.

## Tranche 80

**29 December 2026 UTC · PARTIAL and UNVERIFIED.** On nibbles the fetched branch and PR #196 matched `f10df3346ea7fbbcce87cd82e497ae66600119e4`. Reset the assigned worktree to the fetched head and confirmed clean status before writing. Pushed checkpoints to `research/hasse-jump-treewidth` and kept the PR in draft. See the [proof map](lean/docs/hasse-jump.md#tranche-80-drafts), [paper](preprints/hasse-jump-treewidth/README.md#tranche-80-draft) and [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-80-replays).

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial | Verification of the automatic treewidth bound is pending. Finding a single exact-width witness within $2^{O(w\log(w+2))}\operatorname{poly}(n)$ for all orders remains open here. |
| G2 | Joint verification pending | The source plan for pinned #194 passed. The joint build, audit and kernel replay remain due. |
| G3 | Closed earlier | The counting implication at Hasse treewidth is unchanged. |
| G4 | Partial | The written algorithm and Python implementation find a permutation for bounded palettes on all orders. The Lean draft assumes a polynomial Boolean test for the minimum terminal rank budget. Implementing and charging that test, finding the unrestricted minimum palette in fixed-parameter time and generating the earlier sparse and signed packets in polynomial time at each fixed palette remain open. The tranche 76 conditional weighted obstruction is unchanged. |
| G5 | Closed earlier | The height-two count with known optimum and forced private bump set is unchanged. |

**Permutation.** Let $k$ be the least positive undirected palette and $L=2^{3k+1}$. Each [recursive job](lean/MathProofs/HasseJump/ExpressionProbeSplit.lean) carries a region and at most $3k+1$ exterior tests. Balance the tests on a global cut. A hidden presentation ensures that some balanced prescription admits price at most $k$. Refresh the tests and peel immediately when the cut fails to separate the region. There are at most $\max(0,n-1)L$ terminal calls in the recursive walk. [One permutation](lean/MathProofs/HasseJump/ExpressionProbeOrder.lean) supports both readings with budgets $2L$ and $4L$. The [list implementation](lean/MathProofs/HasseJump/ExpressionProbeRun.lean) charges every one of its $2n+1$ transitions for a batch, including leaves and padding. The [cost proof](lean/MathProofs/HasseJump/ExpressionProbeDiscovery.lean) uses the actual states visited. Neither $k$ nor its bounding function is an input.

**Terminal search.** For $W\subseteq T$ seek a side $A$ with $T\cap A=W$ minimizing the binary rank $\rho(A)$ of the rectangular adjacency matrix across the cut. Put $U=V\setminus(T\setminus W)$. Each owner supplies a unit vector and an adjacency row. An independent family in $U$ using at most one tag per owner outside $W$ and numbering at least $\lvert U\rvert+\rho(A)$ [certifies exactly the minima](lean/MathProofs/HasseJump/ExpressionProbeDuality.lean). An existence proof by deletion checks all competing sides. The [augmentation search](lean/MathProofs/HasseJump/ExpressionProbeSearch.lean) instead has $n+1$ rounds of at most $n+1$ layers. A shortest path [preserves independence](lean/MathProofs/HasseJump/ExpressionProbeBack.lean) through the exchanges. Exhaustion produces the [least minimizing side by inclusion](lean/MathProofs/HasseJump/ExpressionProbeLeast.lean), independent of ties. These Lean definitions use mathematical span tests and finite choices. The paper and Python use elimination with representative coordinates.

**Exact remaining machine premise.** In `HasseJump.Clique.Search.Probe.Numeric` the [decision theorem](lean/MathProofs/HasseJump/ExpressionProbeDecision.lean) assumes `Decides d` and `PT M d`. The Boolean answer on an order, canonical terminal lists and a budget $j$ must decide whether any prescribed cut has rank at most $j$. Time is polynomial on arbitrary inputs. The number of failed budgets from zero through $n-1$ gives the scalar optimum, including the empty scan. An [extra exclusion](lean/MathProofs/HasseJump/ExpressionProbeValue.lean) recovers each membership bit. On a [masked order](lean/MathProofs/HasseJump/ExpressionProbeMask.lean) of height at most two, prescribing every vertex returns the rank of a prefix of columns. Keep each strict dimension increase to obtain [both test sets](lean/MathProofs/HasseJump/ExpressionProbeExtract.lean). The [scalar reduction](lean/MathProofs/HasseJump/ExpressionProbeScalar.lean) and the tranche 79 guide solver then give fixed-parameter tapes in either reading and the unweighted feasible-set histogram, jump number and one optimal extension. This histogram counts sets regardless of how many extensions realize each one. The guided palette can exceed the unrestricted minimum.

| Pushed checkpoints | Scope |
|---|---|
| `f17f73a47d`, `78a518b5be`, `e311a604de` | Binary terminal search, exterior tests, balancing, witnesses and offline audit helper |
| `f377646165`, `9100727858`, `1994ba413c` | Terminal batches, recursive partition, permutation, orientation, rank tests and tape replay |
| `c9c570f236`, `e9f3260ce9`, `217531734e` | Lower certificates, iteration cost, stack simulation and independent validation |
| `ee3052303c`, `901b2a30d5`, `9ba8bdecc6`, `a18136632c` | Deletion duality, initial audit integration, thinning replay and paper |
| `dfc87bf638`, `26a86983b8`, `e6f88a5349` | Span restriction, augmentation, exhaustion, bounded search, least side and exclusion queries |
| `1eff85f1e9`, `389988796c`, `0c010d9597` | Height-two masks, scalar reduction, six replays, paper, READMEs and proof map |
| `505575d682`, `19a27ef00b` | Decision equivalence, budget controls, final audit integration and documentation |

### Tranche 80 checks

**UNVERIFIED.** The code, paper and proof map are at `19a27ef00b6aa4f6c08e964192a3aab4f495ded3`. Preflight on nibbles showed 32,386,536 KiB of physical memory and 16,148,904 KiB available. The required `-M24576` exceeds half of physical RAM. Available memory was also below that cap plus 4 GiB. No smaller cap, Lean or Lake invocation, installation or PDF rendering was used. The last completed library audit covers tranche 21. Check the [earlier diagnostics](#tranche-57) against the new build logs.

| Audit | Project imports by static walk | Queued commands |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 283 including 232 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 829 axiom queries, 47 examples, 12 execution blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 238 including 138 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 27 joint proofs | 294 axiom queries, 28 examples, seven execution blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 1,072 including 1,020 HasseJump with the umbrella, 43 HasseTreedepth and nine URMTreewidth | 6,402 axiom queries, 347 examples, 100 execution blocks and the sweep |

**Static evidence.** The [offline walk](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) covered 1,132 distinct sources including the three audit roots. It found balanced delimiters, matching guards, no import cycles and no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` outside comments and strings. Interpolated strings are treated as literals. The umbrella and proof map cover all 42 new library modules. `ProbeAudit` requests 234 paired declaration checks and axiom reports, nine examples and four numerical blocks. None has run. The TeX has balanced braces and environments, 227 unique labels and 461 resolved references. All 66 references to new Lean names in the three subsections match the audit inventory. All 113 added local links resolved and the ten source and artifact hashes below matched.

**Finite evidence.** All [six new mathematical replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-80-replays) passed with Python 3.12.3 and assertions enabled. Exhaustive and seeded comparisons covered 259,630 terminal pairs. A separate validator accepted 260,398 certificates and rejected every shortened witness and every incomplete test family tried. Both readings passed on 4,573 permutations and 9,146 interpreted tapes. The stack matched on 1,196 graphs. The deletion proof was checked on 7,982 terminal assignments. The two exchange implementations agreed on 12,448 cuts. The last replay used 869,363 Boolean budget tests to reconstruct 130,883 scalar values and recovered all 8,494 triples. These tests do not establish the general time bound.

**Regression.** All 106 predecessor mathematical replays and the separate joint preflight passed again. Their sources are unchanged. The log contains one start and one pass per predecessor script. Together with the six new mathematical scripts this gives 112 passing replays. The separator program covered 408 orders and 41,968 prefixes. The solution replay covered 1,048,044 list trials. The [pinned preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) matched #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` on toolchain, configuration, manifest and all 43 shared sources. The plan has 181 local imports, 30 companion imports and 27 joint proofs. Reproduce from the research directory with the pinned commit available locally.

```bash
for f in *.py
do
  python3 -B -u "$f" || exit 1
done
```

| Source | SHA-256 |
|---|---|
| [Terminal cut](research/reports/2026-11-29-hasse-jump-treewidth/jump_terminal_cut_replay.py) | `664a12830f4fdee22957d3560424183c2ffb7acfb13ef1ecc5df7cff6cd83d09` |
| [Permutation and tapes](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_discovery_replay.py) | `38386b87de8f6a354fd92d29d028b837a4cfa8463c913ae4a85ea2d8660b5b3e` |
| [Certificates and stack](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_certificate_replay.py) | `62ec2150f4a28d607ea5661be7052d5f7ffaec464da6e3928600aa492fbd423f` |
| [Deletion argument](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_thinning_replay.py) | `0837be938246f75a745f53e4831cda1b9cf48a9056cf5312c7e053f883cff64e` |
| [Layered search](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_exchange_replay.py) | `caeb6d680ed99be9b58616577c14fb2eace09c576ffb373f447bd3bd2949ef75` |
| [Scalar and threshold queries](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_scalar_replay.py) | `a3eea4dd07cb7988ca042866cf6aadf45e95f847bb6bfea2d689cdd8d0d11a55` |
| [Audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) | `9c6181067da757a30f81af6784321a45188ccac734ebfff030528469fda2167f` |
| [Joint helper](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) | `5da3e38e4f5041937597ae670c94f256a36998c09ed001709c44665927f02d21` |
| [TeX, tranche 80](preprints/hasse-jump-treewidth/paper.tex) | `fb6b0b789f034d95d7c1418cb5a37a41355ba3cf9eb44bfd6a0faa384a75d4a0` |
| [PDF, tranche 42](preprints/hasse-jump-treewidth/paper.pdf) | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

**Coordinator handoff on bakkie.** Use the [tranche 78 build order and joint overlay](#tranche-78-checks) and [local commands](#tranche-64-checks) on this exact PR head. Use Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `-M49152` and one build per worktree. Preserve the fresh build logs, all audit logs and the kernel replays.

1. Build `MathProofs.HasseJump` from fresh objects. Repeat the marker scan. Run `HasseJumpSolutionAudit`, pinned `JumpStarAudit` with the helper and fresh companion objects, and `HasseJumpAudit`. Use `--trust=0 -DwarningAsError=true` and `leanchecker --fresh -v` on each audit. Inspect every axiom report and the declaration sweeps. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
2. Retain prior controls. In `ProbeAudit` check the eight masks in binary order, first tie, ordinary fork, refresh followed by a peel, empty and five-name mock walks, the exclusion result $[2,3]$, the masked four-chain with just $0\to1$ and $2\to1$, and rejection counts $0,2,4,0$. The mock services only exercise list mechanics.
3. Inspect `walk_spec`, `supports`, `certificate_iff`, `back_spec`, `Matching.closed`, `solve_least`, `final_eq`, `fast_order`, `pivots_spec`, `Numeric.scalar` and `Numeric.decision` under the probe namespaces. Keep written complexity, conditional results and successful verification distinct.
4. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), especially `sec:probe`, `sec:probe-rank` and `sec:probe-time`, plus pending changes since tranche 42. The PDF remains the coordinator’s 56-page tranche 42 render at `498db6e48144`. Refresh the PDF, page count, hashes and status together after inspection.

## Tranche 81

**29 December 2026 UTC · PARTIAL and UNVERIFIED.** The fetched PR #196 and branch heads both matched `e7788c512377377d243c7077766d01e72573efe7`. Reset the assigned nibbles worktree to that head and confirmed it was clean before edits. Pushed the checkpoints below to `research/hasse-jump-treewidth`. PR #196 stays in draft. See the [proof map](lean/docs/hasse-jump.md#tranche-81-drafts), [paper](preprints/hasse-jump-treewidth/README.md#tranche-81-draft) and [finite replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-81-replays).

**Build diagnosis first.** The coordinator reported return code 1, 38 errors and zero `sorryAx` for `verify-20261228a` on bakkie at `0606bd543931846785691f147f43d4ee49a6c4f4`. Only this status file changed between that snapshot and the fetched head. The available report gave examples, without the complete diagnostic log. The first two pushes addressed the named errors and related uses before new work began.

| Reported site | Repair to recheck |
|---|---|
| `AnnotationBase:79` | Supply the inequality of disjoint sum constructors directly. Check the empty injection in `AnnotationNames` too. |
| `CliqueClauses:23,31,79` | Destructure a product before reading both bounds. Supply graph vertices to the adjacency rewrite and both problems to the noncomputable membership construction. Recheck `ClauseReduction` and the analogous filter in `AnnotationRewire`. |
| `CountSchedule:81` | Rewrite just the two immediate child expansions. |
| `SlotBinary:116,137` | Charge the final scan separately with the cursor computation abstract. Instantiate its cost and result explicitly. |
| `AnchorQuery:63` | Transport each numerical bound by the corresponding equality of cardinalities. |
| `OrientFrames:18–98` | Open the namespace containing the coded order in the affected files. Check dependent frame lemmas and the related Boolean implication projections. |
| `ThinInput:195` | Split both endpoints explicitly, discharge impossible core cases and cancel the shared offset. |

No new build log is available. The 38 diagnostics cannot be counted as cleared.

| Gap | Status | Remaining work |
|---|---|---|
| G1 | Partial | The automatic width bound awaits verification. The new reduction uses height-two width decisions and polynomial overhead in the written algorithm. A general decision algorithm at the requested time bound, the reduction's machine costs and verification remain open here. |
| G2 | Joint verification pending | The two counting maps and the conditional consequence for uniformly oriented stars are drafts. The pinned #194 joint build, audit and kernel replay remain due. |
| G3 | Closed earlier | The counting implication at Hasse treewidth is unchanged. |
| G4 | Partial | Tranche 80's terminal rank machine premise, unrestricted minimum palette search and earlier packet generation questions remain open. |
| G5 | Closed earlier | The previous height-two hardness result is unchanged. The new projection concerns arbitrary promised inputs, including cross edges that are shortcuts. |

**Exact width.** [Greedy insertion](lean/MathProofs/HasseJump/BagCompletion.lean) forces all co-occurring vertices to be adjacent at the end of a scan. The [tape](lean/MathProofs/HasseJump/BagCompletionTape.lean) chooses components by the original edges and tests contacts in the completed graph. A [height-two query](lean/MathProofs/HasseJump/BagIncidenceCode.lean) has $n+n^2$ elements. The [solver](lean/MathProofs/HasseJump/BagIncidenceReport.lean) uses the local cutoff for widths through one. Otherwise all budgets are from two through the true width $w$. Even rejected queries have actual width at most $w+1$. Agreement on the [observed questions](lean/MathProofs/HasseJump/BagIncidenceTrace.lean) suffices for identical reports. The [length formula](lean/MathProofs/HasseJump/BagIncidenceCalls.lean) is $w-1$ plus the number of initially missing unordered pairs for $w\ge2$. The tape has $2n+1$ records. This leaves open a bound of $2^{O((w+1)\log(w+2))}\operatorname{poly}(n)$ for a single exact witness on all inputs.

**Counting.** The [recognizer](lean/MathProofs/HasseJump/PairProjectionTest.lean) tests even size, private edges and absence of a cycle by strict closure. On accepted inputs of height at most two, this closure counts the optimal lists as ordinary linear extensions on half the vertices. [Contraction](lean/MathProofs/HasseJump/PairProjectionWidth.lean) preserves upper bounds on treewidth and feedback number. After the supplied deletion, a consistently oriented chain of two edges or an alternating three-edge path on the owners would give a [five-edge obstruction](lean/MathProofs/HasseJump/PairProjectionGeometry.lean) in a forest of component diameter at most four. Projecting and deduplicating the list leaves uniformly oriented stars. [Compression and expansion](lean/MathProofs/HasseJump/PairProjectionReduction.lean) give parsimonious maps, with parameter at most the old length in one direction and twice the old length in the other. The joint [conditional consequence](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarCounting.lean) still uses the reduction via #194.

| Pushed checkpoints | Scope |
|---|---|
| `521e5819d4`, `a3e1fb8994` | Reported compilation sites and related proof steps |
| `d2e6cf3c7a`, `e9e36956ba`, `ee642745c4` | Completion, contacts, tape extraction, both verdicts, finite checks and audit wiring |
| `6af99dd3d2`, `f3cf61e545`, `6a4ab01f0c` | Private-pair test, count, star projection, both reductions, joint consequence and replays |
| `fae1d47350`, `c282e3f760` | Connected fibres, width bounds, incidence queries and exact report with the fixed cutoff |
| `2947e5d2ef`, `8e8fa51244` | TeX, both READMEs and proof map |
| `1ea5ccecd7`, `14a8008274` | Transcript agreement, query length, replay and documentation |
| `a2ae076483`, `f2daf3d034` | Verification record and separate transcript checks in the focused and full audits |

### Tranche 81 checks

**UNVERIFIED.** Code, audits and paper through `f2daf3d034df6731f16919a3e0d07c7022027a5f`. Nibbles had 32,386,536 KiB physical memory and 15,101,108 KiB available at preflight. The mandatory `-M24576` exceeds half of physical memory. Available memory also fell short of that cap plus 4 GiB. No lower cap was used. No Lean or Lake invocation, installation or PDF generation was performed. The last completed library audit covers tranche 21.

| Audit | Imports from static traversal | Commands queued for execution |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 299 including 248 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 903 axiom queries, 50 examples, 12 IO blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 249 including 149 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 27 joint proofs | 349 axiom queries, 31 examples, eight IO blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 1,096 including 1,044 HasseJump with the umbrella, 43 HasseTreedepth and nine URMTreewidth | 6,530 axiom queries, 353 examples, 101 IO blocks and the sweep |

**Source evidence.** Both offline preflights passed. The [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) matched PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`, including 43 shared sources and the toolchain and Lake files. The [audit walk](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) counted 1,156 distinct sources with roots, matching guards and balanced delimiters. No import cycles or occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` were found outside comments and strings. This lexical walk treats interpolated strings as literals. All 24 new modules appear in the umbrella and proof map. The full and relevant focused or joint audits queue checks and axiom queries for 127 new named declarations. TeX checks found 232 distinct labels, 469 resolved references and balanced environments and braces. Local links and hashes were checked separately.

**Finite evidence.** All four new scripts passed with Python 3.12.3 and assertions enabled. Width completion checked 124,662 tapes and three negative controls. The incidence test covered 66,067 Boolean relations and 1,100 simple graphs. Replaying the recorded replies reproduced 760 transcripts and tapes including 4,061 external calls. Pair recognition covered 16,685 orders and matched all 1,590 optimal lists on the 573 accepted inputs. The deletion tests accepted 131,439 projections and 115,073 reverse lifts, with controls at diameter five and on a nonforest.

**Regression.** All 112 predecessor mathematical scripts passed again. Compared the log with the fetched Git tree and checked exactly one start and one pass for every script, zero failures and byte-for-byte agreement of all 112 sources. The run exited successfully. The separator program covered 408 orders and 41,968 prefixes. The solution replay checked 1,048,044 list trials and 30,251 width trials. Together with the four new scripts, this gives 116 passing mathematical replays. The two offline preflights are separate. The SHA-256 of the local predecessor regression log is `ac46a7e36fd8feecb36524d657f45ed7dd8b62ed2e27e0aa3f5300200c7f3ce1`.

| Source | SHA-256 |
|---|---|
| [Width completion](research/reports/2026-11-29-hasse-jump-treewidth/jump_width_completion_replay.py) | `b6af472d5de2157cb699bb395ee69f55ad66cf1abcfd79f88e42a11614c90851` |
| [Incidence queries](research/reports/2026-11-29-hasse-jump-treewidth/jump_width_incidence_replay.py) | `c82f3eef85139f8d39683e737fd53dc09365b0a461b0557b57f3d636f94d92f3` |
| [Pair recognition](research/reports/2026-11-29-hasse-jump-treewidth/jump_pair_projection_replay.py) | `45159d928b75be99912cf4b31faadcc30262d87694e2c8b316310bdeb0ed6cd5` |
| [Star projection](research/reports/2026-11-29-hasse-jump-treewidth/jump_pair_stars_replay.py) | `6946cfe125b9964863130cd7e2fb6b9e5e0fa77636b87828dac5455908d5493c` |
| [Audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) | `9c6181067da757a30f81af6784321a45188ccac734ebfff030528469fda2167f` |
| [Joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) | `5da3e38e4f5041937597ae670c94f256a36998c09ed001709c44665927f02d21` |
| [TeX, tranche 81](preprints/hasse-jump-treewidth/paper.tex) | `f14f94fa7c6b7ea65d1b67829f1c31af6a07cccfba003ada9920eaae6ef9a0ea` |
| [PDF, tranche 42](preprints/hasse-jump-treewidth/paper.pdf) | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

To repeat the source preflights and mathematical replays from the [report directory](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-81-replays), use the pinned companion Git object locally.

```bash
for f in *.py
do
  python3 -B -u "$f" || exit 1
done
```

**Coordinator handoff on bakkie.** Follow the [build and overlay procedure](#tranche-78-checks) and [local commands](#tranche-64-checks) on the exact PR head with Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `-M49152` and one build per worktree. Preserve the complete diagnostics and the audit and kernel logs.

1. Build `MathProofs.HasseJump` from fresh objects. Recheck the named failures above and compare the full error list with the previous coordinator log. Repeat the marker scan. Run the focused, pinned joint and full audits with fresh dependencies, `--trust=0 -DwarningAsError=true` and `leanchecker --fresh -v`. Inspect all declarations and axiom reports. The only allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
2. Inspect `trial`, `limited`, `entrance`, `extract`, `contract_width`, `query_iff`, `solve_spec`, `same_report` and `local_spec`. Preserve the width-zero and width-one controls. The written complexity argument requires a separate decision-time guarantee.
3. Inspect `test_iff`, `project`, `no_five`, `project_stars`, `deletion`, `width`, `equivalent` and `JumpStar.Matrix.sharp_of_uniform`. Check the chain, cycle, odd and empty examples and the owner list `[0,1,2]`. The joint plan keeps 27 proof modules with 192 local and 30 companion imports before the audit.
4. [Render twice and inspect the paper](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper), including `sec:width-decisions`, `sec:pair-projection` and all pending changes since tranche 42. The PDF remains the coordinator's 56-page tranche 42 render at `498db6e48144`. Refresh the PDF, page count, hashes and status together after inspection.

## Tranche 82

**29 December 2026 UTC · PARTIAL and UNVERIFIED.** The fetched branch and PR #196 both pointed to `72560e8bef134b171148b965093f85f51e9d48f5`. Reset the assigned nibbles worktree to that commit and confirmed clean status before writing. Pushed to `research/hasse-jump-treewidth`. The PR stays in draft. See the [proof map](lean/docs/hasse-jump.md#tranche-82-drafts), [paper](preprints/hasse-jump-treewidth/README.md#tranche-82-draft) and [replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-82-replays).

**Build diagnosis first.** Bakkie's `verify-20261228a` at `0606bd543931846785691f147f43d4ee49a6c4f4` reported return code 1, 38 errors and zero `sorryAx`. The brief identified seven files. All had changed at the fetched head. Compared those sources with the failed snapshot and rechecked the [tranche 81 repairs](#tranche-81) before new work. The full diagnostic log and a fresh build result were unavailable. None of the 38 errors is certified cleared.

| Reported site on the failed snapshot | Source review at the successor |
|---|---|
| `AnnotationBase:79` | Direct inequality between constructors. Retain the related empty-function and rewiring checks. |
| `CliqueClauses:23,31,79` | Product destructuring, both vertices on the adjacency rewrite, explicit source and target on membership. Tranche 82 also specifies both problems in `ClauseReduction`, `GridReduction`, `PairProjectionReduction` and `JumpStarCounting`, and marks `flipInput` noncomputable. |
| `CountSchedule:81` | Rewrite the immediate child expansions only. |
| `SlotBinary:116,137` | Charge the final scan separately and instantiate the cursor cost and result. |
| `AnchorQuery:63` | Transport the two bounds along their own cardinality equalities. The joint audit now asks for `query_spec` explicitly. |
| `OrientFrames:18–98` | Retain the coded order namespace fix. The additional edit uses `Bool.and_eq_true_iff.mp` to separate the two tests. |
| `ThinInput:195` | Both endpoint cases are explicit. Recheck the impossible core cases and cancellation of the shared offset. |

The first push below contains the follow-up edits to the counting and orientation proofs. A later source review aligned the tag and [signed winner](lean/MathProofs/HasseJump/SignedTransfer.lean) counts with Mathlib's nondependent `Finset.card_nbij` and avoided a tactic keyword in the layer proof.

| Gap | Status | Scope and remaining work |
|---|---|---|
| G1 | Partial | The automatic bound needs verification. Exact width search at the requested running time on arbitrary inputs and the machine analysis of the height-two decision reduction remain open here. |
| G2 | Joint verification pending | The direct nonadaptive reduction sends ordinary star queries and receives untagged binary words. Fresh local and pinned companion builds, the joint audit and kernel replay remain due. |
| G3 | Closed earlier | The Hasse treewidth counting implication is unchanged. |
| G4 | Partial | The list program supplies the terminal rank routine assumed in tranche 80. The stronger synthesis uses a second guide and attains the unrestricted minimum through two colours. Lean verification, unrestricted minimum-palette discovery in FPT time and polynomial generation of the earlier sparse and signed packets for each fixed palette remain open. |
| G5 | Closed earlier | The earlier height-two hardness result is unchanged. |

**G2.** In [JumpStarUniform](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarUniform.lean), `Matrix.sharp_plain` sends at most $b$ ordinary orders with deletion lengths at most $b^2+1$, for a bound $b$ in the source parameter. For weight $k$ and fixed clause width $d$, `Formula.ordinary_parameters` gives exactly $r=k+1+(2k+1)^d$ questions with $r^2+1$ deletions each. Exact halving uses paired anchor deletions. The [reader](lean/MathProofs/HasseJump/PairProjectionPlain.lean) pays for preparing the local pairs again, restoring tags by row index, decoding and writing the result. Its bound covers genuine replies and excludes computing the oracle answers. The counter sees the whole order. The supplied deletion witnesses the residual structure.

**G4.** The [scalar program](lean/MathProofs/HasseJump/ExpressionProbeMachine.lean) uses [binary elimination](lean/MathProofs/HasseJump/ExpressionProbeElimScan.lean) and [one witness per reachable tag](lean/MathProofs/HasseJump/ExpressionProbeTickets.lean). Every round gains a representative or reaches the number of allowed vertices plus the minimum rank. After $n$ rounds subtract $n-|T|+|W|$. The cost proof on arbitrary lists uses the fixed directory and bounds every replacement. The separate quartic estimate in the paper applies to the earlier written algorithm.

One permutation supports at most $2L$ undirected and $4L$ directed colours where $L=2^{3k+1}$ for the undirected minimum $k$. The unweighted report gives feasible-set counts by cardinality, the jump number and one minimizing extension. It does not count all minimizing extensions. On [two separated pairs](lean/MathProofs/HasseJump/ExpressionProbeGap.lean) the computed order requires three colours even though two suffice. The [combined search](lean/MathProofs/HasseJump/ExpressionProbeTwo.lean) adds the leaf intervals of `Two.discover 4 0`. It finds a shortest tape at the least palette on the union. A five-vertex chain in the replay still witnesses a gap to the unrestricted minimum.

| Pushed checkpoints | Scope |
|---|---|
| `bbace46bea` | Follow-up to the reported errors |
| `cf0bb43c0e`, `5686f92108`, `2fec52fdb6`, `c9e3665d5f` | Exchange table, span test, iteration bounds, numerical service and common permutation |
| `e7d02d4f0c`, `9b7964ac1b` | Tagged transcript, compression, audit wiring and comparison with ordinary extension counts |
| `39844ff2b3`, `a0b585a92e` | Bijection and syntax adjustments, discovery through both interpreters |
| `55aba73403` | Untagged questions and binary words, charged reconstruction and joint statement |
| `0af63daf5f`, `9b1f20e9c5` | TeX, READMEs and proof map |
| `43b1278dc0`, `62fb4aeef3` | Forced first tie, combined guide, finite obstructions and paper update |
| `241f22b40d` | Check the declaration totals against the closing joint summary |
| `695810e4b8`, `56e32b9dbb` | Verification record, explicit list parameters and the full five-vertex comparison |
| `b3f2bcd1a4` | Revised source digests and expanded comparison in the verification record |

### Tranche 82 checks

**UNVERIFIED.** The source and paper checkpoint is `56e32b9dbb005c4bf8855992190657cdb4ac1bf7`. At preflight nibbles had 32,386,536 KiB of physical RAM and 15,513,336 KiB available. The mandatory `-M24576` exceeds the half-RAM limit and available memory fell short of that cap plus 4 GiB. No smaller cap, Lean or Lake run, installation or PDF generation was used. The last completed library audit covers tranche 21.

| Audit | Static imports | Queued commands |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 299 including 248 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 903 axiom queries, 50 examples, 12 IO blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 254 including 153 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 28 joint proofs | 386 axiom queries, 34 examples, nine IO blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 1,120 including 1,068 HasseJump with the umbrella, 43 HasseTreedepth and nine URMTreewidth | 6,692 axiom queries, 363 examples, 104 IO blocks and the sweep |

**Static evidence.** Both offline preflights passed. The pinned #194 object `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` matched all 43 shared sources and the toolchain, Lake file and manifest. The import walk found 1,181 distinct sources including the roots, balanced delimiters, matching guards, no cycles and no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom` outside comments and strings. Interpolated strings are treated as literals. The umbrella and proof map cover the 24 new library modules. All 161 new public names have full audit checks and axiom queries. The joint audit includes the four new projection modules and `JumpStarUniform`. The joint log parser now reconciles the closing totals with the source families and the sum of the declaration rows. An in-memory unit test accepted one synthetic fixture and rejected ten mutations. This checks the parser only. No Lean logs were produced. TeX source checks found 239 unique labels and 491 resolved references with balanced braces and environments.

**Finite evidence.** All four new mathematical scripts passed with Python 3.12.3 and assertions enabled.

| Replay | Checked outcomes |
|---|---|
| Span membership and exchange | 5,054 binary tests, 5,422 exhaustive and 320 seeded terminal splits. Four path instances reached depth 13. Another 48 malformed-list cases checked storage. |
| Numerical discovery | All 4,474 labelled orders through five vertices. The 150,220 requests led to 25,888 computed triples after caching. Both tapes interpreted correctly in 8,948 readings, plus 24 readings on larger paths and separated pairs. |
| Combined supports | The combined guide attained the unrestricted minimum in 8,162 of 8,948 readings through five vertices and improved on the primary guide in 1,014. All 1,460 readings at minimum at most two were exact. The 622 directed and 164 undirected misses each cost one extra colour. On the 120 five-vertex chains 176 of 240 readings were exact. The directed chain $0<2<4<3<1$ required four colours on the union versus three unrestricted. |
| Untagged transcript | 375 generated batches, 522 questions, 102 duplicates and 24 empty orders. There were seven additional control calls and 12 formula parameter checks. The formula cases check arithmetic only. |

**Regression.** All 116 mathematical scripts from `72560e8bef13` passed with Python 3.12.3 on nibbles. Each file matched its fetched Git blob. The log matched the complete set of filenames with one start and one pass per script and zero failures. The solution replay included 1,048,044 list trials and 30,251 width trials. The four new replays bring the total to 120. The two source preflights are separate.

The 116-script run lasted from 04:10:49 to 05:27:55 UTC on 29 December 2026 and exited with code 0. The local log has SHA-256 `162806c26b4ca6f48102e7d5c48bbd6ad0352d274186ee759ded48cd14ce7ae5`.

| Source | SHA-256 |
|---|---|
| [Exchange table](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_table_replay.py) | `4194cbbc6424680f4f5a3efe47b4aa105119be647526de1147e9a96a337a8ad4` |
| [Numerical discovery](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_machine_replay.py) | `f146e84ea9e55a8180e0af24e046eee210f5da8edac7d13c65fdbbcc4be06a41` |
| [Combined guides](research/reports/2026-11-29-hasse-jump-treewidth/jump_probe_guides_replay.py) | `5d308baaf76afc6f86f50b3f43aae7d5905f77e7891626dd3ef2b6f7644599a0` |
| [Untagged queries](research/reports/2026-11-29-hasse-jump-treewidth/jump_uniform_mail_replay.py) | `5fc3b5bdf28eda3426028777789770ce4cff0b1945e33bf08e66250b2fb47efc` |
| [Joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) | `2d45f853f8c896b8efc9d7ca51a37096225a0b1ecd6ba1965d42218cb374ee5e` |
| [Audit traversal](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) | `9c6181067da757a30f81af6784321a45188ccac734ebfff030528469fda2167f` |
| [TeX, tranche 82](preprints/hasse-jump-treewidth/paper.tex) | `7d65964f35c650765a2d0405d18e3148212454cf1d9f20a2b0e6a05a43977989` |
| [PDF, tranche 42](preprints/hasse-jump-treewidth/paper.pdf) | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

To reproduce from the [report directory](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-82-replays), keep the pinned companion commit in local Git and enable Python assertions.

```bash
for f in *.py
do
  python3 -B -u "$f" || exit 1
done
```

**Coordinator handoff on bakkie.** Use the [fresh build and overlay procedure](#tranche-78-checks) and [local commands](#tranche-64-checks) on the exact PR head. Use Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `-M49152` and one build per worktree. Keep all logs and complete diagnostics.

1. Build `MathProofs.HasseJump` from fresh objects. Recheck the seven reported files and compare all diagnostics with the failed snapshot. Repeat the marker scan. Run the focused, pinned joint and full audits with fresh objects, `--trust=0 -DwarningAsError=true` and `leanchecker --fresh -v`. Inspect every sweep and axiom report. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
2. For the [joint helper](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) build the pinned #194 inputs separately. Check 196 local, 30 companion and 28 joint modules. Inspect `owner_count`, `jobs_half`, `restore_eq`, `plain_cost`, `Matrix.sharp_plain` and `Formula.ordinary_parameters`. Preserve controls for empty orders, repeated owners and single-copy deletions.
3. Inspect `Elim.contains_iff`, `pts_contains`, `grow_spec`, `stable`, `improve_spec`, `finish_length`, `Table.pts_minimum`, `common` and `discovery`. Check the empty input, ragged rows, two chain ranks and the witness after the exchange on the path $0,2,1,3$. Check `flat_reply`, `pairs_order`, `gap`, `build_time`, `improved_exact` and `repaired` in both readings.
4. [Render twice and inspect](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) on bakkie. Check `sec:probe-machine`, `sec:probe-guides`, `sec:uniform-mail` and all pending changes since tranche 42. The current PDF is the 56-page tranche 42 render at `498db6e48144`. Refresh the PDF, page count, hashes and status together after inspection.

## Tranche 83

**29 December 2026 UTC · PARTIAL and UNVERIFIED.** Fetched the PR and branch, confirmed both at `978dbe13c11a3a9dbfee4256e145316d0c08101b`, reset the assigned nibbles worktree to that commit and checked clean status before editing. Pushed to `research/hasse-jump-treewidth`. [PR #196](https://github.com/derekblair/math-proofs/pull/196) stays in draft. See the [proof map](lean/docs/hasse-jump.md#tranche-83-drafts), [paper](preprints/hasse-jump-treewidth/README.md#tranche-83-draft) and [replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-83-replays).

**Failed build first.** Compared the seven named files at `0606bd543931846785691f147f43d4ee49a6c4f4` with the fetched head. Reviewed the [previous source repairs](#tranche-82) before extending the results. The snapshot report recorded 38 errors, return code 1 and zero `sorryAx`. The complete diagnostic log was unavailable here. No individual error is certified cleared. A fresh compiler run is required.

| Reported area | Follow-up and public endpoints for the full audit |
|---|---|
| `AnnotationBase:79` | Checked the direct constructor inequality in `Verifier.base_join`. |
| `CliqueClauses:23,31,79` | Checked the pair decomposition, adjacency arguments and explicit membership types. Inspect `mem_clauses`, `clauses_iff`, `pts_toFormula` and `cliques_mem`. |
| `CountSchedule:81` | The fork expands only the immediate child tables. Added the missing `#check` alongside the existing `#print axioms` for `Builder.assembleFor_spec`. |
| `SlotBinary:116,137` | Split the service bound from the expression-specific instantiation. `Machine.service_time` uses the short-answer hypothesis, explicit cursor parameters and the separate scan bound. `indexed_time` specializes it. |
| `AnchorQuery:63` | Checked the two cardinality transports through `query_spec`. |
| `OrientFrames:18–98` | Checked the coded order namespace and the Boolean conjunction eliminator. All five `Displays` endpoints now have both commands, including `transform`, `paint` and `faces_eq`. |
| `ThinInput:195` | Checked impossible core pairs and cancellation of the common offset in the private arc test used by `Thin.Grid.arc_iff`. |

The [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) now requires the seven imports and 15 paired commands in the full audit. In memory it rejected 37 simulated omissions, one per module and one per command. This checks source coverage only. Additional inspection qualified `Completion.base` and `Completion.tree` to avoid unrelated declarations in the outer namespace, and corrected the implicit arguments for list length and Boolean conjunction in the stack proof.

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial | A coded machine for the value, completion, tape and simultaneous jump solution now has a conditional cost proof. The height-two decision procedure with the required time on all budgets and the fresh build remain open. |
| G2 | Joint verification pending | The draft removes deletion advice, gives parsimonious maps with minimum deletion parameters and charges a batch of ordinary questions with binary replies. Local and pinned companion builds and joint kernel replay remain due. |
| G3 | Closed earlier | The earlier Hasse treewidth counting implication is unchanged. |
| G4 | Partial | The exact solver separates local subset enumeration from the palette cost. The guarded machine has guaranteed exact cases and explicit failures. Unrestricted FPT minimum-palette discovery and fixed-palette polynomial generation of the earlier sparse and signed packets remain open. |
| G5 | Closed earlier | The earlier height-two hardness result is unchanged. |

**G1.** At width $w\le1$ use the local tape with no external test. Otherwise the coded scans use $n$ budget tests, including repeats at $w$, and one test per initially missing unordered pair. This differs from the shorter stopping transcript in tranche 81. Every question has $n+n^2$ names. The stack visits right before left and prepends records. A complete tape has $2n+1$ records. With a nondecreasing decision allowance $b$ and cost polynomial in $b(j)$ plus the question size at budget $j$, the tape cost is polynomial in $b(w)+n$. The joint report adds $Q(5(w+1)+2)$ inside the polynomial, where $Q(a)=(a+4)^{2a+4}$. Failed decisions must obey the bound too.

**G2.** Use the original covers after deleting vertices. Packing two kinds of obstruction gives a list within four times the least deletion $\delta$ to uniformly oriented stars. The private-pair problem still assumes the numbering promise and height at most two. Its minimum deletion $\kappa$ to a forest of component diameter at most four can discard single copies. Projection never increases the parameter and the canonical cover lift has $\delta(P)\le\kappa(LP)\le 2\delta(P)$. Sharpness and the shortcut family are written examples with finite checks. In the joint proof only the ordinary posets are sent, each with $\delta\le b^2+1$ for a batch bound $b$ in the source parameter. The caller pays for genuine replies in row order. Evaluating the oracle is excluded.

**G4.** Apply the old local certificates and then a three-colour interval trial. On misses search all subsets of the local quotient. Write $s$ for the largest remaining profile count and $k$ for the unrestricted minimum. The exact time and output bound is polynomial in $2^s+(k+1)^k2^{k^2}+n$. The tree-machine criterion for writing the explicit lists is $2^s\le g(k)(n+1)^a$ on the family. It is sufficient for exact discovery. There is no necessity claim for arbitrary synthesis. With the tranche 82 palette $K$, test $2^{\max(0,s-K^2)}\le(n+1)^e$ by division. A strict gap gives $K\ge k+1\ge4$. The guarded algorithm is exact through 16 residual profiles at degree zero and 20 at degree one. The unrestricted general case is still open.

| Pushed checkpoints | Change |
|---|---|
| `79167a255b` | Separate the short-word service and charge the scan |
| `f94eb102e2`, `5bf79b3d13`, `b2be7e61aa` | Numbered decisions, completion and stack extraction through the joint output |
| `014dfbf56c`, `fb4bbade9d` | Star obstruction packing, both minimum parameters and the joint counter transfers |
| `0256218ada`, `3f050c9b95`, `b3bd81c0da`, `8f079be776` | Local support search, cutoff and strict separation of list writers |
| `3529075b5e`, `704aae97cf`, `f46d059757` | Binder, namespace and proof argument corrections |
| `17c2fdf795`, `6da4d75955`, `3de0abdf98` | Paper, proof map, READMEs and coverage of the failed snapshot |
| `8ff9207b8f`, `0f911eb768` | Regression record and direct replay of all 786 earlier five-name losses |

### Tranche 83 checks

**UNVERIFIED.** The Lean and preflight checkpoint is `3de0abdf9833102719f1ab961f7c3365b0292140`. The expanded replay and TeX checkpoint is `0f911eb7682d14a2ffb48c372c10f77ce6151c7e`. At initial preflight nibbles had 32,386,536 KiB physical and 14,669,280 KiB available. The required `-M24576` exceeds the half-RAM ceiling and the available memory also falls short of the cap plus 4 GiB reserve. No Lean, Lake, kernel replay or PDF build ran here. No smaller cap was used. Tranche 21 remains the last completed library audit.

| Audit | Static imports | Queued commands |
|---|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 312 including 261 HasseJump, 43 HasseTreedepth and eight URMTreewidth | 1,008 axiom queries, 53 examples, 14 IO blocks and the sweep |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 276 including 174 HasseJump, 43 HasseTreedepth, 30 HasseStarForest and 29 joint proofs | 439 axiom queries, 36 examples, ten IO blocks and the sweep |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 1,145 including 1,093 HasseJump with the umbrella, 43 HasseTreedepth and nine URMTreewidth | 6,919 axiom queries, 372 examples, 108 IO blocks and the sweep |

**Static evidence.** Both offline preflights passed. The pinned #194 object `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` matched all 43 shared sources, toolchain, Lake file and manifest. The walk found 1,207 distinct sources including the roots with balanced delimiters, no cycles and zero forbidden markers outside masked comments and strings. For each of 226 public names in 25 new library modules and five in the joint proof, checked the import and paired commands in every applicable audit. The TeX check found 248 unique labels and resolved 515 references with balanced environments and delimiters. No command counts here are results of executing Lean.

**Finite checks.** All six new scripts passed with Python 3.12.3 and assertions enabled. The [replay table](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-83-replays) gives the domains and counts. In particular, 26,288,712 incidence cells, 1,136 stack tapes, 139,063 small-order star deletions and 29,854 acyclic cross graphs were checked. The palette replay compared 486 unrestricted minima through four vertices. The expanded replay visited all 4,231 five-name orders. It reproduced the 622 directed and 164 undirected combined-guide losses, checked an optimal tape for each and found 448 forest repairs and 338 quotient repairs. The boundary controls use explicit tapes and lower bounds on a five-name restriction. They return four colours where three suffice at 17 and 21 names for the respective cutoffs.

**Regression.** All 120 mathematical scripts from `978dbe13c11a` passed on nibbles between 06:22:47 and 07:00:32 UTC on 29 December 2026. Three low-priority workers ran the scripts with assertions enabled. Each script matched its fetched blob before and after its run. The log has one start and one pass per original filename, zero failures and SHA-256 `56cdcc94323edd1932032a81bd70c80b6f08d4e1bb2931c1d92033f518101002`. The six new files were exercised separately, giving 126 passing mathematical scripts in all.

| Source | SHA-256 |
|---|---|
| [jump_hidden_pairs_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_hidden_pairs_replay.py) | `2e7098868e742998eafd69d8d79eaf09f0f2b89ff79d8fa5ee45c2072f442eb3` |
| [jump_intrinsic_stars_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_intrinsic_stars_replay.py) | `9bfc174b9bdc3d0b02b4ed36c987ccb3b9db282bdd4b06538368995b7b0cedc0` |
| [jump_local_supports_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_local_supports_replay.py) | `0ea15f38d4f1150c238b86fe1911a5512ba753a1fa76ba26484290b0adfd4d87` |
| [jump_width_fill_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_width_fill_replay.py) | `d02e5ef7a405c7657d1baf31ebb3e672e66372bc5724f45d2f18d9a8bf755360` |
| [jump_width_machine_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_width_machine_replay.py) | `85addb773a2c63a9e3adf3518616ef46d16f42a6c4801cb5da766d11fdd8010c` |
| [jump_width_tape_replay.py](research/reports/2026-11-29-hasse-jump-treewidth/jump_width_tape_replay.py) | `2ad648bf1fe05a46a25701fcbdfd825625086d19f1776a0cc923226b9967fad0` |
| [check_jump_star.py](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) | `2d45f853f8c896b8efc9d7ca51a37096225a0b1ecd6ba1965d42218cb374ee5e` |
| [check_jump_audits.py](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) | `51b40d29bcbbfd2e4bc487ead298fab73e619baa7045785280cd5124ba95645f` |
| [paper.tex](preprints/hasse-jump-treewidth/paper.tex) | `bbb4a2c7e666fe563102ed88a6ecd6688b3de77e383cc3f5c337fe426b618260` |
| [paper.pdf](preprints/hasse-jump-treewidth/paper.pdf) | `0c53e1b4d62f4e9a60b376b0c88811e37ac456e3b05543eec65046bf7371fd40` |

For the finite and offline checks, run from the [report directory](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-83-replays) with the pinned companion object present in local Git and assertions enabled.

```bash
for f in *.py
do
  python3 -B -u "$f" || exit 1
done
```

**Additional boundary check.** At `4ed2c66031` the full numerical probe program independently recovered the same leaf orders and fork maps as the direct cut search on the four larger controls. In total there were 1,322 requests, 1,244 certified triples and 20,918 numerical inputs with a fresh cache at each size. This checks the first guide. The lower bounds and explicit tapes are checked by the tracked local support replay. To repeat the additional comparison in the report directory, run the following with Python assertions enabled.

```python
from collections import Counter
from jump_probe_machine_replay import graph, machine

for n in (16, 17, 20, 21):
    edges = frozenset({(0, 1), (1, 3), (0, 2), (4, 2), (4, 3)} |
                      {(i, i + 1) for i in range(4, n - 1)})
    stats = Counter()
    leaves, forks = machine(stats)(tuple(graph(n, edges)))
    assert leaves == list(range(n)) and len(forks) == n - 1
    print(n, dict(sorted(stats.items())))
```

The four output lines have SHA-256 `8d9eed6092db6b5e289d1bd4a3e2bd61e96b9f54a78c05d19fb24df6320879d9`. The full source and paper checks also resolved all 91 newly added local Markdown links and matched all ten digests in the table.

**Bakkie handoff.** Use the [fresh build and overlay procedure](#tranche-78-checks) and [local commands](#tranche-64-checks) at the exact pushed head with Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `-M49152` and one build per worktree. Save the complete log. Recheck the seven reported modules first and compare diagnostics with the failed snapshot. Run the focused, joint and full audits at `--trust=0 -DwarningAsError=true` and the fresh kernel replay with `leanchecker --fresh -v`. Require no proof placeholders, no project axioms and dependencies only on `propext`, `Classical.choice` and `Quot.sound`.

1. For the focused audit inspect `Coded.value_time`, `result_time`, `Writer.walk`, `recover_spec`, `recover_time`, `joint_spec` and `joint_time`. Check the empty tape case and the asymmetric incidence cell.
2. For the joint audit build #194 separately and follow the pinned overlay. Check `selection_bounds`, `double_bounds`, both counter equivalences, `Matrix.sharp_bare` and `sharp_of_hidden`. Confirm the alternating path and a packing with overlapping rows.
3. For the full audit also check `LocalSupports.time`, `adaptive_spec`, `adaptive_time`, `exact_of_gap`, `exact_twenty`, `writer_iff` and `strict`. Check equality at the cutoff and the failed tests at 17 and 21.
4. [Render twice and inspect](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) on bakkie. Review `sec:width-machine`, `sec:local-supports`, `sec:intrinsic-stars` and pending changes since the 56-page tranche 42 PDF at `498db6e48144`. No PDF regeneration in this tranche.

## Tranche 84

**PARTIAL.** Starting at `a8f1da4a3ae8` on bakkie, this tranche revisits the blocked build, checks the pinned counting development and adds three results. The [proof map](lean/docs/hasse-jump.md#tranche-84) gives the declarations and the [paper](preprints/hasse-jump-treewidth/paper.pdf) explains the reductions. Earlier status paragraphs above and in the READMEs are dated records.

| Gap | Status | Current scope |
|---|---|---|
| G1 | Partial | The automatic minimum-jump list and its time bound are unconditional in the project cost model. The new FPT result for a simultaneous **minimum-width** report assumes FPT decisions on short orders parameterized by the trial budget. Constructing the decision algorithm with the desired dependence remains open. |
| G2 | Joint reduction | A direct nonadaptive batch asks for minimum-jump counts at height at most two with the private-pair numbering. Neither deletion lists nor bounds are transmitted. This gives a hardness reduction in the stated counting model. Efficient counter consequences retain their hypotheses. |
| G3 | Closed earlier | The Hasse-treewidth counting implication is unchanged. |
| G4 | Partial | The cap theorem applies the residual condition only to guide failures. Exact unrestricted FPT minimum-palette discovery and fixed-palette polynomial preparation of the earlier sparse and signed packets remain open. |
| G5 | Closed earlier | The earlier height-two hardness result is unchanged. |

**G1.** [Writer.from_decision](lean/MathProofs/HasseJump/BagIncidenceTapeJoint.lean) uses an ordinary `Param.FPT` hypothesis. For budget $k$, a factor $f(k)$ and degree $a$ on code size $s$ give the polynomial majorant $(\sum_{i=0}^k f(i)+s+1)^{a+1}$. This bound applies on failed calls even when the true width exceeds the budget. The machine need not compute the sum. The output includes both optima and a tape of length $2n+1$.

**G2.** [Matrix.sharp_hidden](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarIntrinsic.lean) takes the ordinary queries of `sharp_bare` to their cover lifts. There are at most $b$ questions with minimum deletion $\kappa\le2(b^2+1)$, where $b$ depends on the source parameter. The entire binary reply list is preserved by `hidden_eq`. Generating and writing the lifted questions, reading genuine words and writing the output are charged. The theorem does not require a fast counter.

**G4.** [LocalSupports.cap](lean/MathProofs/HasseJump/ExpressionLocalAdaptive.lean) fixes a target $j\ge k$ for optimum $k$. When the guide uses $K>j$, the inequality $2^{\max(0,s-(j+1)^2)}\le(n+1)^e$ forces the guard to pass. The remaining cases already meet the cap. For $j=g(k)$ the same machine yields `capped_tapes` and `capped_orders` without testing membership or computing $g$. Take $g(k)=k$ for exactness on the indicated families. Neither the examples nor the bound settles the unrestricted case.

### Tranche 84 checks

**Reconstruction.** The failed bakkie snapshot `0606bd543931` in `~/projects/math/verify-20261228a/196.log` has 37 source error diagnostics across 15 modules and one final build failure line. That explains the earlier figure of 38. The [offline guard](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) now checks 25 pairs of public queries covering all 15 modules. They are AnnotationBase, CliqueClauses, CountSchedule, SlotBinary, AnchorQuery, OrientFrames, ThinInput, PacketDepth, SignedSpacing, GridBlocks, ExpressionEmbed, GridScoreBuild, ExpressionLength, BagCheck and ExpressionCutPlan. All compiled. The fresh run also reached previously blocked imports. Repairs include explicit type and namespace choices, reducing projections before arithmetic, factoring machine compositions and finite equality instances, and separating generic identities from expensive concrete terms.

**Build.** On bakkie on 30 December 2026, Lean 4.35.0 (`eb6cafb7290e`) used Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the existing package cache. The manifest revisions matched. Project artifacts started empty. A locked import scheduler used the pinned binary directly with `lean -M49152 -j2 --trust=0 -o OUTPUT INPUT` per library module. Only changed failures and newly available imports were queued on resumption. The final recursive digest check found 1,145 matching local objects, zero outstanding and zero blocked. The local library has 843 nonfatal warnings in 251 modules, including unused tactics and deprecated names. The companion library has none. The local closure contains 1,093 HasseJump modules including the umbrella, 43 HasseTreedepth and nine URMTreewidth. The 335 changed HasseJump sources include repairs and new statements.

**Joint inputs.** The independently built companion is PR #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. All 43 shared HasseTreedepth sources, the toolchain, Lake file and manifest matched. The [joint helper](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) supplied the import plan, merged search root and log validation. A resumable driver used those functions and dependency hashes to retry failed proofs while retaining successful objects. Only the HasseStarForest family came from the companion. The 29 joint proofs and all three audit roots used `lean -M49152 --trust=0 -DwarningAsError=true -o OUTPUT INPUT`. The independent checker command is `leanchecker --fresh -v MODULE` under the lane's 48 GiB limit.

**Audit repairs.** The first full run reported six instance errors and was interrupted while interpreting the pentagon. The new check proves the same seven-vertex quotient obstruction by specializing `Pentagon.cyclic` in the kernel. The executable checks still test peeling, representative count, order and spread. The store and weighted examples use larger local instance-search bounds and the scoped sparse equality procedure. Both audits of the pair projection check the resulting dimension and access the projected matrix by its numbered coordinates. The joint divisibility reduction example is a noncomputable witness. These changes do not permit extra axioms or disable warning checks.

**Finite checks.** The two [new replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-84-replays) ran with assertions enabled under Python 3.14.10 and `-B`. All 4,474 labelled orders through five owners gave matching words. The seven-owner case attained the factor two. Of 1,079,580 numerical cap trials, 72,715 missed the cap outside the sufficient condition. The preceding 126-script regression is recorded under [tranche 83](#tranche-83-checks).

**Full evaluation.** A second run was interrupted in the component tests after repeated reconstruction of the same order matrices. The test helpers share the component and representative lists between lookups. Eight definitional equalities proved by `rfl` cover the helper functions and the tested outputs. The cut, grid, sweep and probe examples then passed in isolation and in the strict full run. All 108 executable full-audit tests remain in place.

**Results on the Lean sources at `a9ba5fdb2ea760823e2f8ed41d0b034159583eda`.** The library closure was completed at `c39e1c14b` and the pinned joint sources at `246e453d7`. Builds also include edits checked before committing them. The final manifest compared all 1,207 source files byte for byte with Git at the final Lean commit or the pinned companion. For every library and joint proof object it matched the source and ordered dependency digest to its successful trust-zero compilation record. Both offline preflights passed, including the 25 paired queries for the snapshot failures. The static guard reported no forbidden markers, including `sorry`, `admit` and `native_decide`.

| Audit root | Project imports | Declarations scanned | Explicit axiom reports | Examples | IO checks | Strict build | Fresh kernel replay |
|---|---:|---:|---:|---:|---:|---|---|
| [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) | 312 | 11,804 | 1,010 | 53 | 14 | pass | pass |
| [HasseJumpAudit](lean/HasseJumpAudit.lean) | 1,145 | 25,436 | 6,927 | 381 | 108 | pass | pass |
| [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) | 276 | 10,925 | 442 | 36 | 10 | pass | pass |

Each audit also ran one declaration sweep. Counts overlap across roots. The full sweep found 18,072 theorems. The only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. No project axiom was admitted. All three independent `leanchecker --fresh -v` logs contain the requested replay marker and exit code zero. These checks establish the formal statements with their stated hypotheses. They do not certify the written-only time estimates or settle G1 and G4 in full.

**Local evidence.** Private bakkie directory `/home/derekblair/projects/math/scratch/math-formalize84-196.mjxVubPA`. The combined library logs contain the successful per-module commands, digests, diagnostics and exit codes. The individual joint proof logs and digests are under `joint/`. No build products or logs are tracked.

| File | SHA-256 |
|---|---|
| `source-graph.txt` | `aa7866098cbd8959dec072071b918f8b3140214881c32c1f9c31ca7283e43054` |
| `library.log` | `0c61ae1c87682d48699bb6d80b2865c89a9f1b5b8fa4f0926edbb78a3aaa0995` |
| `pin-library.log` | `ced641ee40e0a43ef563bdbba2b411679109204f4617e3553db9e9f4821b8f95` |
| `joint-library.log` | `d332e8da3005b12800f68a005ac3b5df4cc39c6c66488cacc07c935a92a70145` |
| `HasseJumpSolutionAudit.1.log` | `182fbefffb6cbb13cfa76de92ae7688f85b5003b82c36dfc17dfd7215ca2c11e` |
| `HasseJumpAudit.3.log` | `41c40112bd632229003514029a27294ade4c015e1e29baac57f8154cea65cd95` |
| `joint/JumpStarAudit.log` | `d7f6930a16d9bcd3a5526654fab71ab7b21afe522759ad4c8499cfe394bee54a` |
| `HasseJumpSolutionAudit.kernel.log` | `64d25f8be861d3ca32f62e44318693e4e6f04e9358065ac41b30268c099feb5e` |
| `HasseJumpAudit.kernel.log` | `8f199393075038f7dff6c425fe258a0f05486c82467e9c356e7ce7e51818575c` |
| `JumpStarAudit.kernel.log` | `abcc74c4cab58f95c172da046c2dc08cac91ac801743918b420e4a22c2d65c4f` |
| `jump_hidden_mail_replay.py.log` | `0d34e02be78ebc284eccdcbc202428772c48035d83c16df020c57c59b93bb1a8` |
| `jump_palette_cap_replay.py.log` | `e8e8135ce3366805f3880997ab018450c764ade5d1d7953c7bac4678c5f3e7a9` |

**Paper.** The [source](preprints/hasse-jump-treewidth/paper.tex) and [PDF](preprints/hasse-jump-treewidth/paper.pdf) both cover tranche 84. Two independent cached Tectonic 0.17.0 renders with the [documented settings](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) produced byte-identical 165-page files. The TeX logs had no underfull or overfull boxes, missing characters or unresolved references. The host fontconfig parser printed warnings about system configuration files. The PDF uses embedded Latin Modern fonts. The preprint README records both hashes. The title, three new corollaries and closing scope discussion were checked in the PDF.

## Tranche 85

**PARTIAL.** This tranche starts at `4186a4a16c04` on bakkie and concerns G4. See the [proof map](lean/docs/hasse-jump.md#tranche-85), the [paper](preprints/hasse-jump-treewidth/paper.pdf) and the [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-85-replays). Earlier entries describe their own commits.

| Gap | Status | Current scope |
|---|---|---|
| G1 | Partial, unchanged | Automatic minimum-jump optimization is unconditional in the project model. Simultaneous minimum-width recovery still uses a decision hypothesis. |
| G2 | Joint reduction, unchanged | The nonadaptive height-two counting reduction stands. Consequences for efficient counters retain their hypotheses. |
| G3 | Closed earlier | Hasse-treewidth counting implication. |
| G4 | Partial | Exact discovery reduces to approximate positions on the surviving connected quotients. New unconditional exact families and lower bounds apply in both readings. Generating the positions in FPT time for every survivor and preparing the earlier sparse and signed packets in polynomial time at every fixed palette remain open. |
| G5 | Closed earlier | Height-two hardness. |

**Reduction.** [Cores.unrestricted_iff](lean/MathProofs/HasseJump/ExpressionCoreResidual.lean) fixes a reading, a nonnegative exponent and a fast initial reference. Its right side requires a generator on the reduced family alone. These inputs are connected with no decrease in size under the profile quotient, with minimum $k\ge3$ and combined-guide palette $K\ge4$. They fail the earlier guard and the forest test and have no three-colour presentation near the reference. The generator may choose another permutation. Its maximum delay and advance $a,c$ from some optimum leaf list must satisfy $2^{\min(n,a+c)}\le 2^{K^2}(n+1)^e$. [Cores.reduction](lean/MathProofs/HasseJump/ExpressionCoreReduction.lean) applies to any sound fast screen. Discarded solver calls use a fixed dummy, so no general speed bound off the promise is required.

**Unconditional cases.** [Cores.combined_exact](lean/MathProofs/HasseJump/ExpressionCoreCombined.lean) retains every exact case of the previous guarded procedure. It suffices to have a near optimum globally or local answers fitting the global minimum on the remaining quotients. [Cores.mixed_exact](lean/MathProofs/HasseJump/ExpressionCoreTails.lean) uses a computed linear extension. It covers, for example, components passing the quick test interleaved arbitrarily with components whose quotient is any renaming of the pentagon with a chain above it. No renaming, cut into components or target palette is supplied.

**Lower bound.** [Cores.lower](lean/MathProofs/HasseJump/ExpressionCoreDistance.lean) rules out $j$ colours when an induced subgraph on more than $j$ vertices has pairwise undirected row distances greater than $j$. The proof uses two disjoint difference sets at a fork. Minimum degree $a$ and maximum codegree $c$ suffice if $j+2c<2a$. The test needs a matching presentation to imply equality.

### Tranche 85 checks

**Fresh library.** Lean sources at `d4aaca5d714811bb970940e2e4c6cd4488c62cf1` on bakkie. The run started at `4186a4a16c04` with zero cached local modules. After 1,144 dependencies the original import plan reached the updated umbrella before the added objects existed. Recomputing the graph and correcting the new files brought the build to 1,159 successful local library modules, zero failed and zero blocked. This includes 1,107 HasseJump, 43 HasseTreedepth and nine URMTreewidth modules. Every Lean invocation used `-M49152`. The build used Lean 4.35.0, the pinned package revisions and `--trust=0`. The 14 new sources also used `-DwarningAsError=true`. Pre-existing library linter warnings remain.

**Source checks.** Both offline preflights passed. The static guard found no forbidden markers including `sorry`, `admit` or `native_decide` in 1,221 distinct sources including the audit roots and pinned joint development. The manifest matched source bytes to Git at the Lean commit or the pinned #194 commit. For each local library module it checked the source digest with ordered transitive dependencies against the successful compilation record and checked the presence of the resulting object.

**Targeted audit.** A scratch root importing the new tail-family module ran all 126 new explicit axiom queries, two example statements and the executable prefix test extracted from [HasseJumpAudit](lean/HasseJumpAudit.lean). All passed at trust zero with warnings treated as errors. The executable test distinguishes allowances three and four, checks all intervals after an adjacent swap and includes the empty input.

**Full audit.** [HasseJumpAudit](lean/HasseJumpAudit.lean) passed with `--trust=0 -DwarningAsError=true`. The declaration sweep covered 25,614 declarations including 18,200 theorems across 1,159 imported project modules. The new modules contribute 178 declarations including 128 theorems. All 126 public names in these files have paired `#check` and `#print axioms` commands. The root also contains 7,053 explicit axiom reports, 383 examples and 109 IO checks. The report names and count matched the source. Across both the targeted and full checks the only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. The targeted checks are included in the full totals.

**Kernel replay.** `leanchecker -v` replayed each of the 14 new modules and the full audit root from their imports. Each replay completed successfully. This run did not repeat a `--fresh` replay of the entire transitive closure. The focused solution and pinned joint audit roots were unchanged. Their source and ordered dependency digests match [tranche 84](#tranche-84-checks), including every project input. The earlier strict checks and fresh replays for those two roots are carried forward.

**Finite checks.** Both new Python replays passed with assertions enabled. [The results](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-85-replays) cover 5,914 permutations, 5,952 numberings of the upper-chain family, two previous losses, 6,436,468 fork cases and two finite incidence constructions. No unbounded search guarantee follows from the finite checks alone.

**Paper.** Two cached Tectonic 0.17.0 renders of the [source](preprints/hasse-jump-treewidth/paper.tex) produced byte-identical [169-page PDFs](preprints/hasse-jump-treewidth/paper.pdf). The [preprint README](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) records both hashes. The TeX logs show no overfull or underfull boxes, missing characters or unresolved references. The host emitted fontconfig warnings. All PDF fonts are embedded. The title page, new Sections 11.77–11.80 and closing discussion were checked in the PDF.

**Local evidence.** Private directory `/home/derekblair/projects/math/scratch/math-formalize85-196.Bj4KpuJh` on bakkie. The combined library log collects the final successful per-module records. The whole source graph, including the two unchanged roots, is recorded in `source-graph.txt`. Logs and build products remain local.

| File | SHA-256 |
|---|---|
| `source-graph.txt` | `e78f20341a20f6a56eed6c397f0b822daef40d8fe3bd98af3a4dfaabbd06dd30` |
| `verify-git.log` | `29459609105e4b92cb8acb1571bf8c4349168f4a8ad1c5589f4f14e450ba4a59` |
| `library.log` | `b11459193d57a24159cfc8855b814e264ba8ab6086a5e6c43e488d933dd0d690` |
| `preflight.log` | `95e24cdd17dfe14a7adeba808a24430ed2a79255c1561c6561ea4e8fca948f3b` |
| `joint-plan.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `CoreAudit.1.log` | `91ce4abf1dd68edb33ad552e7d8dac773c472a2ca3a4043b4fe8a37b02c725cf` |
| `HasseJumpAudit.1.log` | `fd191177b861c4d0b8b9053de1ab9497521bdf5ad6ee87268e5042cf899e27c5` |
| `changed.kernel.log` | `860e4cb2dc2cc95ce1e481691fe934a233f6cdb88a5431400a6364b8f40276b5` |
| `jump_core_windows_replay.py.log` | `9bc8d3c23db67831cd8a951ab4275fc2b6c0a527a4cc3d77c9516588e29ef369` |
| `jump_core_distance_replay.py.log` | `8911865f85f5c22f3b5c2f7c717eaf27515027c81871e92e18b0f67efde6f0ac` |

## Tranche 86

**PARTIAL.** This tranche starts at `d5aa75cc0234` on bakkie. It advances G4. See the [proof map](lean/docs/hasse-jump.md#tranche-86), [paper](preprints/hasse-jump-treewidth/paper.pdf) and [finite checks](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-86-replays).

| Gap | Status | Current scope |
|---|---|---|
| G1 | Partial, unchanged | The automatic algorithm recovers a minimum-jump list. Simultaneous minimum-width recovery still depends on a width decision bound. |
| G2 | Joint reduction, unchanged | The nonadaptive height-two counting reduction stands. The implications for efficient counting retain their hypotheses. |
| G3 | Closed earlier | Hasse-treewidth counting implication. |
| G4 | Partial | Exact FPT discovery is equivalent to generating partial membership information for the hard supports of one optimum on the surviving orders. A general generator remains open. Polynomial preparation of the earlier sparse and signed packets for every fixed palette remains separate. |
| G5 | Closed earlier | Height-two hardness. |

**Reduced discovery problem.** In either reading, fix $e,\ell\ge0$ and use the previous guide palette $K$ to set $B=2^{K^2}(n+1)^e$. A hint fixes membership on a subset of names. It identifies a support $S$ if the indicated bits agree with $S$ and at most $B$ sides match them at or below the undirected cut rank of $S$. A support is hard if no hint on at most $\ell$ names identifies it. [Traces.unrestricted](lean/MathProofs/HasseJump/ExpressionCoreShortHints.lean) requires the generator to identify only the hard supports of a single optimum, with no supplied palette, ranks or tree. The converse encodes intervals of an exact tape as full traces.

**When the generator is needed.** The [screen](lean/MathProofs/HasseJump/ExpressionCoreTraceReduction.lean) includes pruning, the earlier tests and the new search with all short hints. A survivor still has distinct profiles and connected covers. It has a nonempty induced set with neither low-degree vertices nor twins in the chosen reading. Its new palette $r$ exceeds three, and more than $B$ sides have rank at most $r-1$. Every three-colour presentation there would require a hard support. [The final certificate](lean/MathProofs/HasseJump/ExpressionCoreTraceSearch.lean) depends on the palette actually returned. A component whose quotient also misses needs only a term fitting the global minimum.

**Exact cases.** [Traces.discover_time](lean/MathProofs/HasseJump/ExpressionCoreRankTime.lean) gives a shortest tape at the unrestricted minimum $k$ in time polynomial in $n+C_k+(k+1)^k2^{k^2}$, counting both sides of each cut in $C_k$. The count can be exponential. [Traces.decide_iff](lean/MathProofs/HasseJump/ExpressionCoreRankDegree.lean) decides both outcomes at fixed threshold and fixed degree bound on the component profile quotients. The exponent may depend on the threshold. [Prune.minimum](lean/MathProofs/HasseJump/ExpressionCorePrune.lean) synthesizes an optimum in polynomial time on successful deletion orders, including every Ferrers order.

**Written limitation.** Section 11.85 gives a family of grids with a path attached. For any fixed $e,\ell$ there are arbitrarily large survivors of bounded degree and bounded palette where every presentation has a hard support. The grid argument is outside the Lean development. It excludes relying on short identifying hints alone and leaves the general FPT question open.

### Tranche 86 checks

**Fresh library.** The final Lean changes are at `c3c7eeece9cb751bab3fa67c8443b23f9f0de5f2`. The build started at `d5aa75cc0234` with zero cached local modules and completed the 1,159-module predecessor closure. After correcting the added files and rebuilding the changed umbrella, all 1,179 library modules passed with zero failed or blocked. These comprise 1,127 HasseJump, 43 HasseTreedepth and nine URMTreewidth modules. Every Lean invocation used `-M49152`. Compilation used Lean 4.35.0, pinned packages and `--trust=0`. All 34 ExpressionCore files, including the 20 new ones, passed with `-DwarningAsError=true`. Older library modules still emit linter warnings.

**Source checks.** Both offline preflights passed. Across 1,241 distinct sources, including the audit roots and the pinned PR #194 input, the static scan found no forbidden markers including `sorry`, `admit` or `native_decide`. The manifest checked source bytes against Git and matched the ordered dependency digests of all 1,179 library modules to successful compilation records and existing objects.

**Targeted audit.** A scratch root imported the short-hint result and the matching example. All 205 paired declaration and axiom checks, three examples and an executable check passed with trust zero and warnings as errors. On two disjoint edges the rank-zero list overflowed at cap three, returned four sides at cap four and pruning succeeded in both readings. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

**Full audit.** The first invocation ended with exit 143 before the declaration totals. The partial log contained no Lean error. The subsequent strict [HasseJumpAudit](lean/HasseJumpAudit.lean) at `c3637d05339f` passed with trust zero and warnings as errors. The Lean sources match the library commit above. It swept 25,969 declarations including 18,456 theorems across 1,179 modules. The 20 new modules account for 355 declarations including 256 theorems. The root contains 7,258 axiom queries, 386 examples and 110 IO checks. The reported names and counts matched the source. Only the three standard axioms occurred. The targeted checks are included in these totals.

**Kernel replay.** The initial standalone `leanchecker -v` process ended with exit 143 on the first module. The completed check used Lean 4.35.0’s `Lean.Kernel.Environment.replay` with a shared base. The scratch driver read the single-part objects, checked the order of the 20 new modules, umbrella and full audit, imported their unchanged dependencies at trust zero and confirmed that all 22 targets were absent from the 1,158-module project base. It then replayed each target’s constant map into the kernel environment returned by the preceding step. It checked for preloaded names before replay and for missing names afterward. This checks the additions over imported dependencies. It does not repeat the fresh kernel replay of the full dependency closure.

The kernel accepted 439 eligible declarations, comprising 352 from the new files and 87 from the audit. The umbrella contributes no constants. These include all 256 new theorems and all 50 audit theorems. Lean’s replay omits partial and unsafe constants. A separate inventory identified exactly three partial compiler helpers, `Prune.Thin._unsafe_rec`, `Prune.double._unsafe_rec` and `Traces.short._unsafe_rec`. None is a theorem. The full axiom sweep above includes the corresponding project entries.

**Unchanged roots.** Every source and ordered transitive import digest for the focused solution audit and the pinned joint audit matches the [tranche 85 manifest](#tranche-85-checks). The [tranche 84](#tranche-84-checks) strict checks and fresh kernel replays for those two roots carry forward.

**Finite checks.** The [three new Python replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-86-replays) passed with assertions enabled. They cover 507,179 capped scans in the small-order suite, 243 path supports, 23,536 completed pruning tapes across the suites and 365,302 exhaustive balanced grid sides. The finite checks provide no general time bound.

**Paper.** Two offline cached Tectonic renders of the [TeX](preprints/hasse-jump-treewidth/paper.tex) gave byte-identical [174-page PDFs](preprints/hasse-jump-treewidth/paper.pdf). Both hashes are in the [preprint README](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper). The TeX logs have no overfull or underfull boxes, missing characters or unresolved references. Fontconfig issued host warnings. All 24 fonts are embedded. Visual inspection covered the title, Sections 11.81–11.85 and the closing discussion.

**Local evidence.** Private directory `/home/derekblair/projects/math/scratch/math-formalize86-196.YTq8PBG4` on bakkie. The library log concatenates successful final records in module order. The manifest includes both unchanged roots. Logs and build products remain local.

| File | SHA-256 |
|---|---|
| `source-graph.txt` | `a4d74b138cbbff610edebc63d261dfc632dcd1e590021353f42f9fe57b117a6d` |
| `verify-git.log` | `8fa289bce5171200daeb8f76e742a286d603e19080ba9aa7c76209428246bac9` |
| `library.log` | `3ef367d6b55292e21b7039ec712a86e1ec9f621d328e1b8718a5d3fab20b343e` |
| `preflight.log` | `f2e12ea40981bdf1e88df1b549f3a7eae17e28b1872beecf6ed536c1145ba4a5` |
| `joint-plan.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `TraceAudit.1.log` | `4a600dee4959378a0af9ee2ef7434a100cc2089d0e8036bebd9d612f25094a6c` |
| `HasseJumpAudit.2.log` | `c42b662b0357bd073dca67a823b21dc429050e0ffc5dce943ad18acaa132fed8` |
| `validated-full.2.log` | `a7844f412308968114b6fa4daa59ce083c05fcf3ef8077b5421a5bf97f21157f` |
| `jump_core_rank_replay.py.log` | `aa96f0276c4ffa7d3ce21b5de4a8d1c19341e5ada75c92b0a43def20ede2bffb` |
| `jump_core_pruning_replay.py.log` | `ec4678a3b69b977b467ddf521d564fdd6d82ad90b350c4ee2120f50e2e5085ca` |
| `jump_core_grid_replay.py.log` | `97efe8ab7f62a623a366680ee6a2ed28734c6ec94b9628557a22ce445de2b80f` |
| `publish.log` | `37ae95b62d9c8ff2774aa3df0a6c817afd32d88356ecc9c591e7e53c56a3c8b1` |
| `ReplaySet.lean` | `7494e4b0bed2a3b407e04a935ed5608ae7c2eed560e37d49a3e2929849b83755` |
| `shared.kernel.1.log` | `0f612a7bc0efaa9e45436a541702239601711a8518a6cbd2a4056407c397905c` |
| `Classify.lean` | `9f5892199c4929ca460e84d2fdc3359d63c16af8845917faeed3077e5ca97bfa` |
| `classify.1.log` | `1b5919629167664742e9bb69b140743619ff8216701a249a821740ce7602c122` |

## Tranche 87

**PARTIAL.** Started from `040c46de6c35` on bakkie. The [proof map](lean/docs/hasse-jump.md#tranche-87) lists the 20 new modules. Sections 11.85–11.88 of the [paper](preprints/hasse-jump-treewidth/paper.pdf) give the arguments. The new results hold for both directed and undirected presentations.

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial, unchanged | The automatic algorithm recovers a minimum-jump list. Simultaneous recovery of a minimum-width decomposition retains the width decision hypothesis. |
| G2 | Joint reduction, unchanged | The nonadaptive height-two counting reduction stands. Its efficient counting implications retain their hypotheses. |
| G3 | Closed earlier | Hasse-treewidth counting implication. |
| G4 | Partial | The grid proof, a smaller equivalent discovery task and additional polynomial cases are complete. Generating the required hints in FPT time on every residual input remains open. Polynomial preparation of the earlier sparse and signed packets at every fixed palette remains separate. |
| G5 | Closed earlier | Height-two hardness. |

**Grid obstruction closed.** The [written example in tranche 86](#tranche-86) is now [a Lean theorem](lean/MathProofs/HasseJump/ExpressionCoreGridObstruction.lean). For fixed allowance exponent $e$ and mark limit $\ell$, take $h\ge\max(4,e+2,\lfloor\ell/2\rfloor+e+1)$. Attach a sufficiently long path to the corner of a $6h$ square grid. The resulting height-two order has maximum cover degree four and $h\le k\le6h+2$ for the minimum palette $k$. Every presentation has a hard support of rank at least $h$. The screen misses regardless of the reference order and supplied hints. This concerns certification, so it is compatible with an optimal candidate.

**Limits of listing and positive cases.** Write $C_j$ for the number of sides of rank at most $j$ and $B_a=2^{K^2}(n+1)^a$ for guide palette $K$. The [directory criterion](lean/MathProofs/HasseJump/ExpressionCoreGridWriter.lean) rules out FPT writing of the complete list at $k$ on the tree machine for the surviving family as the square varies. For each fixed square a second exponent suffices. [Polynomial synthesis](lean/MathProofs/HasseJump/ExpressionCoreGridExactParts.lean) extends to orders whose component profile quotients all have $k\le J$ and a two-step neighbourhood bound $R$ satisfying $2^{kR+1}\le2^{k^2}(n+1)^a$, using local $k,n$ and fixed $J,a$. The mixed promise also permits quotients where the earlier answer fits the global minimum. The test is needed only on components for which both initial screens miss.

**Remaining discovery task.** For any fixed $e,\ell,b,r$, [`reduced_iff`](lean/MathProofs/HasseJump/ExpressionCoreGridSparse.lean) requires a generator only on previous survivors with $C_k>B_b$. On one optimum it suffices to cover a phase of the forks with two nonempty children, with at most $\lfloor\max(0,n-1)/(r+1)\rfloor$ distinct supports. Within it only hard supports $S$ with $C_{\rho(S)}>B_b$ need identification at allowance $B_e$. Extra hints are permitted. The phase, optimum and palette are unknown. The procedure tries all ranks and takes $r$ rounds of pairwise unions. [`long_required`](lean/MathProofs/HasseJump/ExpressionCoreGridLong.lean) rules out any fixed upper bound on the number of names per hint. It leaves open generators using longer traces.

### Tranche 87 checks

**Compilation.** The final Lean sources are at `9143109f84f77705adf039e02fd0aa1d37c24b4f`. Every Lean invocation used `-M49152` on bakkie. The fresh builds used pinned Lean 4.35.0 with `-j3 --trust=0 -DwarningAsError=true` and ran serially. All 20 new modules, the changed umbrella, the targeted root and [HasseJumpAudit](lean/HasseJumpAudit.lean) compiled successfully. For the 1,178 unchanged library modules we reused objects from tranche 86. We checked their bytes against the predecessor objects, matched source and ordered transitive import digests to the previous manifest and successful build records, and checked package revisions. The fresh full kernel replay below covers the reused objects too.

**Sources and earlier roots.** The [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed offline with PR #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The scan covered 1,261 distinct sources without forbidden markers. A separate raw scan of the additions, umbrella and full audit found no `sorry`, `admit` or `native_decide`. The focused solution and joint counting roots and their ordered import graphs (312 and 276 modules respectively) matched the predecessor manifest. Their [earlier strict audits and fresh replays](#tranche-84-checks) carry forward. We did not rerun these two smaller builds.

**Strict audits.** The targeted run checked 94 public names with paired `#check` and `#print axioms` commands, four examples and an executable union and cutoff check. The full audit includes these tests. It swept 26,297 declaration entries including 18,738 theorems in 1,199 library modules (1,147 HasseJump, 43 HasseTreedepth and nine URMTreewidth). The new files contribute 328 entries including 282 theorems. The full root has 390 examples and 111 IO checks. All 7,352 axiom reports matched their source queries in order. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

**Kernel replay.** The scratch driver read single-part objects, checked module order and imported only the 71 direct external dependencies at trust zero. No project module or target was present in the initial environment. It then applied Lean 4.35.0’s `Lean.Kernel.Environment.replay` in order to the 1,199 library modules and the audit. The first driver stopped on a repeated generated equation theorem, `HasseJump.init.eq_1`. The final driver rejects names from the external base, permits a repeated project name only for theorems with equal types and universe parameters, applies Lean’s own replay checks and verifies presence afterward.

All 1,200 targets passed. The 26,384 entries include 87 from the audit. Replay processed 26,242 eligible entries, including 117 repeated theorem entries. None of those repeats occurred in the new modules. The remaining 142 entries were partial, with no unsafe entries and no excluded theorems. In the additions the only exclusions were `Grid.expand._unsafe_rec` and `Grid.marks._unsafe_rec`. All 326 eligible new entries, including all 282 theorems, passed.

**Finite checks.** Both [new Python replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-87-replays) passed twice with assertions enabled and matching logs. They cover 180 tape readings, 468,958 partial assignments, 2,160 strict inequalities, all 6,270 phase choices on the tested shapes and seven matching examples attaining the rank factor.

**Paper.** Two fresh cached offline Tectonic builds of the [TeX](preprints/hasse-jump-treewidth/paper.tex) produced byte-identical [177-page PDFs](preprints/hasse-jump-treewidth/paper.pdf) at `ed8ad4fa2`. See the [hashes and rebuild instructions](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper). Both TeX logs were free of box warnings, missing characters and unresolved references. Fontconfig emitted host warnings. All 24 fonts are embedded. Visual checks covered the title, verification paragraph, Sections 11.85–11.88 and closing discussion.

**Local evidence.** Bakkie scratch directory `/home/derekblair/projects/math/scratch/math-formalize87-196.zt6MUikM`. The library log concatenates the successful final builds of the 20 additions and umbrella in dependency order. Logs, manifests, temporary roots and build products remain local.

| File | SHA-256 |
|---|---|
| `source-graph.txt` | `ba5d31c751a9bcdf2831379a1433a7a9f96023235e429826e606c5ee98b2fb8c` |
| `verify-git.log` | `566c5da0cc715591c7af9d9c752bf23fc58d03ddbad20aa01c6f34c54ba591f0` |
| `library.log` | `8baa41c558672fca9b0e2ce6e50061f39b1b2f7df318430148e3a8bc1048f860` |
| `preflight.log` | `ab42c4bcbf9935bd2aef5928173bdda7d97f72d7020ebf0862cf4536f982f254` |
| `joint-plan.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `GridAudit.lean` | `b3e19cbe98d2e5005e0db915f15a94215313a825bd6fea29c857838e4f822bd4` |
| `logs/GridAudit.lean.1798654182273565724.log` | `23f30b14f8d3211eb87e6fe7c8b47253b4b920f6f3610f97bbb245848e7b0306` |
| `logs/HasseJumpAudit.1798654201748424174.log` | `c4f63bbdaf2d9b8f61041bd60759ca564511a6bb7c05bb4be16a31713f395aa0` |
| `validated-full.log` | `6b041e244612b30e7cd1ed16ed9cee0a353dcb75a1a399ff226e71dfc0947a50` |
| `ReplayLibrary.lean` | `d22866f7e5592df33aadcbb1c01b9899601d658dcdff3c52accde0894043764d` |
| `all-order` | `6c621233404c57be0b31ad668329d0a1282f1d30b3d8403769cb881710f01fdf` |
| `library-kernel.log` | `42853699ff08bd528eda0befe52d148adfe8eb9930050a3f716c7c4ecd8df7b7` |
| `validated-kernel.log` | `c1076c3ec7977c7167d830d8c6c470f23fdfe8361e556169a1ccf408492732c4` |
| `jump_grid_hints_replay.py.log` | `2f41e10c0377ed4b6714e3014c58437cfed5d3d7e26493f3479f9abe67f202d5` |
| `jump_grid_layers_replay.py.log` | `3c21b74d4dff270e16ef924b266d8e23f8c090fb4c05a51dcf9d57b4b16bc9ac` |
| `final-publish.log` | `b1e6eb4c701c4284b7863d453129813690dcb772864017541fe03daf80633609` |

## Tranche 88

**PARTIAL.** Started on nibbles at the clean fetched head `8a4e7346e4cc9381e8421709820f821147b1005a` of draft PR #196. Both Lean Action CI checks were queued. Checkpoints were pushed directly to `research/hasse-jump-treewidth` beginning with `c41cb79211` and `88a7016105`. The [proof map](lean/docs/hasse-jump.md#tranche-88) covers all 23 new modules. The following results have written arguments. The accompanying Lean source is **unverified**.

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial | Minimum-jump list recovery stands. Theorem 11.49 gives an equivalence for simultaneous recovery of that list and a minimum-width decomposition. The residual decision algorithm is missing. |
| G2 | Joint reduction, unchanged | The earlier nonadaptive counting implications retain their hypotheses. |
| G3 | Closed earlier | Hasse-treewidth counting implication. |
| G4 | Partial | Exact FPT discovery in both readings on the varying grid family, a general path shortening argument and a sufficient condition using a leaf order. Unrestricted discovery and polynomial generation of the earlier sparse and signed packets at each fixed palette remain open. |
| G5 | Closed earlier | Height-two hardness. |

**G4.** Sections 11.90–11.91 of the [paper](preprints/hasse-jump-treewidth/paper.pdf) use the last link acting on a four-edge stem, even if the link repeats an earlier one. At least one of positions 1 and 4 has a colour untouched by that link. Every neighbour of this vertex belongs to the stem, so later links cannot touch it either. This permits building the longer suffix from its tip, including cases in which the original owner of the unused colour is cut away. The [iteration](lean/MathProofs/HasseJump/ExpressionPendantKernel.lean) concerns every palette and partial supports of the original matrix. The ordinary polynomial procedure repeatedly deleting one tip, renumbering and undoing the deletions in reverse is written only. It reduces discovery to orders with no pendant path of five edges.

The [direct search](lean/MathProofs/HasseJump/ExpressionPendantGuide.lean) tries prefixes $U$ of the greedy leaf order. It suffices that some $U$ leaves at most $36k^2+4$ other names and some optimum meets $U$ in a prefix at every nonsingleton subterm. Here $k$ is the minimum palette. The algorithm also tries all prefix lengths within $U$ and uses the earlier window enumeration on the remaining names. The [grid application](lean/MathProofs/HasseJump/ExpressionPendantGrid.lean) covers every numbering of a square of side $6h$, $h\ge3$, with an arbitrary path at a corner. The square gives $h\le k$ and the forced initial deletions identify the suffix beyond four edges. Thus the varying family obstructing short hints has exact FPT synthesis despite the obstruction to writing the full rank-$k$ directory on the tree machine. The tape need not be shortest. A [mixed promise](lean/MathProofs/HasseJump/ExpressionPendantMixed.lean) applies to surviving component profile quotients.

**G1.** Section 11.18 gives a [reduction in both directions](lean/MathProofs/HasseJump/BagGrowthJoint.lean) for any fixed $K$. A question consists only of $i$ and the canonical incidence order $Z$ for the next vertex prefix of a height-at-most-two source. Unexposed vertices remain isolated in the source graph. Its width, floored at two, rises by at most one, since all newly exposed edges meet one vertex. A strict scan repeats the question on every remaining step if the new width would exceed the trial budget. The cost includes those repetitions.

After [local tests](lean/MathProofs/HasseJump/BagGrowthTail.lean) one needs a solver only when $i\ge K+3$, $a_i+2>(i+6)^{K+3}$ and $(a_i+2)^{i+1}>(|Z|+2)^{K+3}$, with $a_i$ the largest retained inseparable set at cutoff $i$ on $Z$. Then $i$ is the true preceding width, and the new width is $i$ or $i+1$. An easy test on positive instances alone suffices for the local algorithm. The [external request list](lean/MathProofs/HasseJump/BagGrowthQueries.lean) has length zero or one. Page 49 gives a written construction of opposite answers at identical $i,|Z|,a_i$ and code size, arbitrarily large for $i\ge2K+6$. It rules out deciding solely from those data.

### Tranche 88 checks

**Lean UNVERIFIED.** Final Lean sources at `ca3287d9174d4eeeab01274ba7a6714b430e62f8`. The lane required `-M24576` for every invocation. Nibbles reported 32,386,544 KiB of physical RAM and a 12 GiB hard limit for the lane. The required 24 GiB exceeds both that limit and half physical RAM. Available memory of 24,628,816 KiB also fell below the required 28 GiB including reserve. The host rule requires deferral and forbids lowering the cap. No Lean or Lake command, strict build, axiom report or kernel replay ran here. No result of the [tranche 87 audit](#tranche-87-checks) certifies the additions. The draft PR was mergeable with both CI checks queued at `2657a917f1dc0b025433a3dba6d8d45b9a7b022a`.

**Static checks.** The offline [preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed with PR #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` and all 43 shared sources matching. They cover 1,284 distinct sources including roots. The 23 new modules contain 124 explicit theorem statements including private ones. All appear in the umbrella in dependency order and in the proof map. The [full audit](lean/HasseJumpAudit.lean) queues 175 new paired name and axiom requests, two examples and one IO test. A raw scan of the 23 files, umbrella and full audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or axiom declarations. `git diff --check` passed.

| Audit source | Library imports | Axiom requests | Examples | IO tests |
|---|---:|---:|---:|---:|
| HasseJumpAudit | 1,222 | 7,527 | 392 | 112 |
| HasseJumpSolutionAudit | 312 | 1,010 | 53 | 14 |
| JumpStarAudit | 276 | 442 | 36 | 10 |

These are source counts. The full import graph comprises 1,170 HasseJump, 43 HasseTreedepth and nine URMTreewidth modules. A fresh build and check of every axiom dependency against `propext`, `Classical.choice` and `Quot.sound` remain required before any new Lean claim.

**Finite checks.** The [four replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-88-replays) at `2657a917f1` each passed twice with assertions enabled and matching output. Tests cover 5,832 path splices and converse restrictions, 4,096 successive single-tip restorations, 384 shared-attachment recoveries, 294 comparisons with exact palette search and 140 shuffled grid orders. Width tests include 595,021 questions before screening, 1,666 negative replies, 124,029 repeated ticks, nine matched numerical pairs with 6,714 clique deletions and 1,350 arithmetic pairs. The width-two control has 12 separating cuts. The large arithmetic tests do not build the guarded solver. Eight earlier replays also passed, covering core grids, hints, layers, rank, incidence, completion, the width machine and the tape.

**Paper.** At `006a61b17040df81e53f465a10394c6bab9cf1b3`, two fresh offline cached Tectonic 0.17.0 builds produced the same 182-page PDF byte for byte. Both match the [checked-in PDF](preprints/hasse-jump-treewidth/paper.pdf). Both logs are clear of box warnings, missing characters and unresolved references. All 24 fonts are embedded. Visual checks covered the title, verification paragraph, pages 47–49 and 149–151, and the closing discussion on pages 180–181. See [rebuild instructions and hashes](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper).

**Local evidence.** Nibbles scratch directory `/home/derekblair/projects/math/math-formalize88-196.XwHtDX32`. The manifest covers the 25 Lean files, four new replay scripts and both paper files. The regression batch log also contains an earlier path replay. The final paired results are recorded in `replay-check.log`. No Lean build log exists for this tranche.

| File | SHA-256 |
|---|---|
| `memory.log` | `71dfaeee2c839945f3ce639b44c31922129ccbb731c347b8ec565d1e87503cde` |
| `branch-check.json` | `e14ed44a5e9efb88d678889384448528437f8677d65d1f06a45b35db9b796da4` |
| `preflight.log` | `fbb7405eb014b522792617a1bc7460e80607bb7ee48c95f1f2b125835f2e8b2e` |
| `plan.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `sources.sha256` | `5b9861e93528a741820fdc0548597c3a7a63902b0c9c5dd1b0283045c1caded9` |
| `check-final.log` | `f7b50123fc99f17db9e6067d76ff739318277c0a95fb2f60220b86a5a2c72c9f` |
| `replays.log` | `57b770e20a53fb0c601dfd80cb655539e95bdffde1a315338501e46b67c8f8fd` |
| `replay-check.log` | `c53e32ab4d981f08d871f9b5d3cbf54e5ebb96e8ae37e97769997eda4e23a7c7` |
| `pendant-1.log` | `66ab5ec02fe23166f2f5f79d0f97cb735b3cc4b86eb6926cacd568b29e7ac281` |
| `pendant_directory-1.log` | `21e413613a80a22d13aaa60707d8f290cbec5313093e17818f6b1dfe37c876b7` |
| `growth-final.log` | `9000b920d59506552658b5c6b31b75ed98dae35e8970dae3037815532a9982a9` |
| `twins-1.log` | `5ac89c1288ad573675ead8bf7ae64c9092656b520921b0b5a46480004a792ec5` |
| `final-a-build.log` | `2feffda9b3a34a792be9540f182c4b9b6c7014c5632f38c621c5f244921d7b44` |
| `final-b-build.log` | `34b3114d4923f66035c883ce193fb176a5c95484d75418d3841960de4fa6d76f` |
| `final-a/paper.log` | `3d8b71da1baf290f3c58c0313d91f4faa19e57c4a74e97bee385c78457239edd` |
| `final-b/paper.log` | `3d8b71da1baf290f3c58c0313d91f4faa19e57c4a74e97bee385c78457239edd` |
| `final-a/fonts.log` | `37f21d4d5f6a7215e533450f4b644108875c0222e2c71a15f3aa4db6a2604761` |

## Tranche 89

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial, written FPT solution | Consecutive-width decisions and simultaneous recovery on arbitrary orders with a quadratic exponent. The sharper joint bound and a formal implementation of the decision algorithm remain open here. |
| G2 | Joint reduction, unchanged | The earlier nonadaptive counting implications retain their hypotheses. |
| G3 | Closed earlier | Hasse-treewidth counting implication. |
| G4 | Partial, written classification | Exact discovery on bounded cores with arbitrary attached trees. Unrestricted exact FPT discovery in the optimum is equivalent to $\mathrm{P}=\mathrm{NP}$ in the ordinary deterministic bit model. The reduction has no full formal proof. Fixed-palette generation of sparse and signed packets remains separate and open. |
| G5 | Closed earlier | Height-two hardness. |

**G1.** In §11.19 of the [paper](preprints/hasse-jump-treewidth/paper.pdf), symmetrize the strict order matrix at height at most two. [Korhonen and Lokshtanov, Theorem 1](https://arxiv.org/pdf/2211.07154#page=3) decides exact graph treewidth at a given budget, including failures. This answers the full consecutive promise and every residual question, even with no witness to the preceding width. A fixed binary program, clock construction and simulation transfer the decision time to every cost model. Theorem 11.50 gives a minimum-jump list and a minimum-width decomposition tape of $2n+1$ records, passing both checks, in $2^{O((w+1)^2)}(n+1)^{O(1)}$ time. The sharper joint target with exponent $O((w+1)\log(w+2))$ is equivalent here to exact graph treewidth decision at that rate.

The [clock drafts](lean/docs/hasse-jump.md#tranche-89) separate charging an arbitrary table from the correctness premise [Solves](lean/MathProofs/HasseJump/BagClockJoint.lean). It requires a correct halt within the stated clock on every consecutive input. The external algorithm and its realization by a particular table are written only. The table used for finite testing covers a small domain.

**G4.** Theorem 11.159 in §11.93 retains at most $6c$ vertices in the undirected reading or $31c$ in the directed reading for a connected cover graph with nonempty 2-core of size $c$. The algorithm first shortens deep branches and then reduces groups of siblings. Restoration handles a last link acting on a side child and a link hitting both surviving roots. The result preserves palette feasibility, with no assertion about shortest tapes. Combined with the forest case it allows arbitrary attached trees when every component's core size is bounded by a computable function of the minimum palette.

Theorem 11.160 in §11.94 adapts [Balabán's general graph reduction](https://arxiv.org/abs/2612.33509) from Unary 3-Partition. Guards on both sides force a common arrival. Alternating roles and two final tests keep the graph bipartite. A budget of 151 leaves thirteen temporary colours. Ten arriving and four waiting colours must overlap, and no item can straddle a saturated block boundary. Conversely a partition gives a 151-colour presentation and one more colour suffices unconditionally. On the resulting height-two orders, both readings have optimum 151 on yes instances and 152 on no instances. Thus the threshold 151 is NP-complete even with a supplied 152-colour presentation.

Corollary 11.161 also rules out an FPT ratio strictly below $152/151$ unless $\mathrm{P}=\mathrm{NP}$. The written lower bound applies to the concrete tree machine by polynomial simulation and therefore to algorithms claimed for every cost model. No separation is asserted. The [transfer draft](lean/MathProofs/HasseJump/ExpressionBipartiteTransfer.lean) assumes the upper constructions and the lower bound and placement extracted from a small expression. [Block recovery](lean/MathProofs/HasseJump/ExpressionBipartiteBins.lean) begins at that placement. The whole reduction, its complexity classification and the attached-forest theorem are written only.

### Tranche 89 checks

**Lean UNVERIFIED.** Final Lean sources at `928904e255da9977c88b3cfa1d77a057276bebf0`. Nibbles reported a hard lane limit of 12,884,901,888 bytes (12 GiB), 32,386,544 KiB physical and 22,824,016 KiB available. The required `-M24576` exceeds the cgroup and half physical RAM. The required 28 GiB including reserve also exceeded available memory. The host rule requires deferral. No lower cap was substituted. No Lean or Lake invocation, build log, new axiom report or kernel replay exists for this lane. The [tranche 87 audit](#tranche-87-checks) predates the 23 drafts from tranche 88 and the ten added here.

**Branch.** Work began on a clean checkout at `79b2779e4c739e602e3dd4721e4ba9870cf07326`. GitHub reported draft PR #196 on `research/hasse-jump-treewidth` with two queued checks. At the paper checkpoint `060511ee7f` and the final source checkpoint `928904e255` it reported mergeable, draft and both checks queued. These snapshots certify no CI success.

**Static checks.** The offline [preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed with PR #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` and all 43 shared sources matching. The graph contains 1,294 distinct sources including roots. The new files contain 66 explicit theorems including private ones. All ten modules occur once in dependency order in the umbrella and have entries in the [proof map](lean/docs/hasse-jump.md#tranche-89). A raw scan of the ten modules, umbrella and full audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or axiom declarations. The [full audit](lean/HasseJumpAudit.lean) queues 96 new paired name and axiom requests, two examples and one executable test. `git diff --check` passed.

| Audit source | Library imports | Axiom requests | Examples | IO tests |
|---|---:|---:|---:|---:|
| HasseJumpAudit | 1,232 | 7,623 | 394 | 113 |
| HasseJumpSolutionAudit | 312 | 1,010 | 53 | 14 |
| JumpStarAudit | 276 | 442 | 36 | 10 |

These are source counts. The full audit imports 1,180 HasseJump, 43 HasseTreedepth and nine URMTreewidth modules. Elaboration, kernel acceptance and the standard-only axiom dependency check against `propext`, `Classical.choice` and `Quot.sound` remain pending.

**Finite checks.** All [three new replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-89-replays) at `0edf8fbb95` passed twice with assertions enabled and byte-identical outputs. The clock tests compare 20,226 runs to a signed-index tape and check 25,598 bounded width replies. Forest tests restore 622 edits across 64 mixed cases and compare minima on 156 pairs. The two-copy construction tests compare the directed and undirected matrices for three examples. The placement test tries 244,080 assignments. It does not certify palette optimality or build all 3,625 copies. Eleven earlier replays passed for the width machine, tape, completion, incidence, consecutive questions, matching numerical examples, core grids, pendant paths, support directories, forest palettes and expression search.

**Paper.** At `060511ee7f62e4a34b4d7c3a3ee493a91d3991ad` two fresh cached offline Tectonic 0.17.0 builds produced byte-identical [190-page PDFs](preprints/hasse-jump-treewidth/paper.pdf) and matching TeX logs. The tracked PDF matches both. Neither log has box warnings, missing characters or unresolved references. All 25 fonts are embedded. Visual checks covered pages 1–2, 49–51, 152–159 and 188. See the [rebuild instructions and digests](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper).

**Local evidence.** Nibbles scratch directory `/home/derekblair/projects/math/math-formalize89-196.0DxjUphF`. The manifest covers twelve Lean files, three replay scripts and both paper files. The paired replay outputs have equal digests. The local evidence contains no Lean build log.

| File | SHA-256 |
|---|---|
| `memory.log` | `5b85cbf0549878dc3f5bb348a4cb91e9ecce950ff55e67ed004c9a4d0777ed1c` |
| `initial.json` | `1a1ec63432e412a7a7667de4e5fcc21ed78bc7a6eb3747bba4c89a672c84f9a4` |
| `branch-check.json` | `32b8d2244d2876d2347c2880182d8143144de25cf3e633cf0074be2632b1ada5` |
| `docs-check.json` | `b785a5ebbd3fa4f6a9bdaaa746beab6a9da7a9b1839c2627bdc3abe024cc9a69` |
| `preflight.log` | `e1bae2e75604ca848c2fed3b0a1bf80c2e227aa283b8c78effb72e236c97073e` |
| `plan.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `sources.sha256` | `145c39a331ac016dc6bb533d15bb1b5f0dafcb0d3c7ca0b60b41ab6ace516b4a` |
| `check-final.log` | `4ac124def6592f66596680b5ecaf5ccc8d82a8cd42700eaf3bf72551bb7b8219` |
| `regressions.log` | `b0a94cc585fb2835f8c8921c4a8208f16c18db783d0f4ce79e17c2f2a976dee4` |
| `compare.log` | `3cc40e9348dc00bd69db0638df4714911e678059e9cbdf38a5117929f39a1cd3` |
| `clock-1.log` | `982fed063c107379105c31b67471218a9e1be3b4946edff3ead9e23a6d49a6d8` |
| `fringe-1.log` | `aa89ea7db7cb9348c2c11a24e2c96b345be150e48554d2b41af10133be018f1d` |
| `bipartite-1.log` | `85b02d342a66aab6d92b609455e8d551a51e56ad83abd5cd14dc33d445f44595` |
| `final-a/build.log` | `d6893adbe32c314474991f1e9bb7053429c5bf9a18e7b5bb0ae3b0aefc69d34e` |
| `final-b/build.log` | `2df21cc4faf691d190d9dba8325db7f51a593cdb262aa512cf8036cde660adc1` |
| `final-a/paper.log` | `cd4a76e85cb7e5c9a0d732e061734939c39cee1943265db283cfe39904ff9563` |
| `final-b/paper.log` | `cd4a76e85cb7e5c9a0d732e061734939c39cee1943265db283cfe39904ff9563` |
| `final-a/fonts.log` | `4f2375e4f9960b461bc8c8bdad746594fbe6d9150c6d146c6f29cf98638896c4` |

## Tranche 90

| Gap | Status | Scope |
|---|---|---|
| G1 | Partial, written algorithm and executable replays | General width decisions including rejections, constructive recovery of both minima without pair trials and a third verdict bit. The sharper joint rate and the full formal algorithm remain open here. |
| G2 | Joint reduction, unchanged | The earlier nonadaptive counting implications retain their hypotheses. |
| G3 | Closed earlier | Hasse-treewidth counting implication. |
| G4 | Partial, unchanged | The 151 versus 152 reduction remains written only. Fixed-palette generation of sparse and signed packets remains open. |
| G5 | Closed earlier | Height-two hardness. |

**General decisions.** Section 13 of the [paper](preprints/hasse-jump-treewidth/paper.pdf#page=188) supplies the search itself. Theorem 13.1 uses the earlier separator trial for a guide, then enumerates candidate boundary trees with typical load words. The method follows Bodlaender and Kloks, as reviewed by [Althaus and Ziegler](https://arxiv.org/abs/1912.09144). Lemma 13.2 compares paths of load sums in both directions under reduction. The output sets may differ. The table uses the comparison to preserve existence of a fitting path. Acceptance produces the bags of a realizing decomposition. Rejection and acceptance both cost $2^{O((k+1)^3)}(n+1)^{O(1)}$ in the written proof. Symmetrizing the strict matrix covers the consecutive and residual questions, even without a preceding decomposition.

**Simultaneous recovery.** Theorem 13.3 tries budgets from zero to $w$. The [constructive route](research/reports/2026-11-29-hasse-jump-treewidth/jump_width_witness_replay.py) retains nonempty blocks of actual bags for each recorded load and saves pruned bags. Pair co-occurrence suffices for extraction even if the resulting graph is nonmaximal. The occurrence subtree of a component meets the occurrence subtrees of all its exterior contacts. Their common node supplies a pivot. No missing-pair decisions follow the first success. The $2n+1$ records have measured width $w$ and support the tagged minimum-jump computation. The [decision-only route](research/reports/2026-11-29-hasse-jump-treewidth/jump_joint_replay.py) separately tests the completion scan from earlier tranches.

The explicit algorithm has a cubic exponent. The better quadratic exponent in Theorem 11.50 uses [Korhonen and Lokshtanov, Theorem 1](https://arxiv.org/pdf/2211.07154#page=3). Its constructive output also suffices for direct extraction. The target $2^{O((w+1)\log(w+2))}(n+1)^{O(1)}$ for both witnesses is still equivalent here to graph treewidth decision at that rate. The earlier list computation alone attains this target.

**Review.** Theorem 13.4 keeps validity and validity with least jumps as the first two bits. The third tests validity with least width. Recompute the first passing guess $g$ and use one height-two comparison at $\max(2,r-1)$ for a submitted width $r\le5(g+1)$, and at two otherwise. A local test handles $r\le2$. Even false claims cost at most $5(w+1)$ in query budget. The three bits hold together precisely for a valid report attaining both minima.

The [ten drafts](lean/docs/hasse-jump.md#tranche-90) cover load reduction, join replacement, bounds, pivots, the numerical bag interface, tape extraction and review. `Direct.fromBags_checked` assumes that the supplied pairs realize a decomposition at the optimum and the reviewer has a correct decision function. The Lean report uses the earlier `jumpResult` separately. `Review.exhaustive_joint` uses an exhaustive decision function without an FPT claim. `Review.check_time` assumes a decision time bound. The general tree transitions, preservation of an actual witness at each row and the FPT cost of the decision algorithm still lack a complete Lean implementation and proof.

### Tranche 90 checks

**Lean UNVERIFIED.** Final Lean and paper sources at `bcc49f982165a571b536c30bb2d0a7c0cf9b22c4`. Nibbles reported a hard cgroup limit of 12,884,901,888 bytes (12 GiB), 32,386,544 KiB physical and 22,370,296 KiB available. The required `-M24576` exceeds both the lane limit and half physical memory. With reserve it requires 28 GiB available. The host rule requires deferral. No lower cap was substituted. No Lean or Lake invocation, fresh build log, new axiom report or kernel replay exists for this tranche. The [tranche 87 audit](#tranche-87-checks) predates the 23 drafts of tranche 88, ten of tranche 89 and ten added here.

**Branch.** Work began on a clean checkout of `68d725465c39ef1f2412a5ea0326f3b04f7f2ab4`. GitHub reported draft PR #196 on `research/hasse-jump-treewidth`, mergeable with two queued jobs. Pushed checkpoints were `628478a67b` (guide), `e17e20e109` (profiles), `570a70ad7b` (joins and review), `c15bcb183b` (reduction), `0c14ca5336` (witnesses), `bcc49f9821` (numerical bag lists and paper) and `510f87d974` (maps and replay documentation). GitHub reported draft, mergeable and both jobs queued at the last two of these checkpoints. These snapshots give no passing CI result.

**Static checks.** The offline [preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed with PR #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` and all 43 shared sources matching. The graph has 1,304 distinct sources including roots. All ten modules appear once in dependency order in the umbrella and have [proof map](lean/docs/hasse-jump.md#tranche-90) entries. There are 64 explicit new theorems including private ones. The [full audit](lean/HasseJumpAudit.lean) queues 85 paired name and axiom requests, two examples and two IO tests. A raw scan of the drafts, umbrella and full audit found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or axiom declarations. The only `axiom` hit is the existing rejection diagnostic. Local link destinations and `git diff --check` passed.

| Audit source | Library imports | Axiom requests | Examples | IO tests |
|---|---:|---:|---:|---:|
| HasseJumpAudit | 1,242 | 7,708 | 396 | 115 |
| HasseJumpSolutionAudit | 312 | 1,010 | 53 | 14 |
| JumpStarAudit | 276 | 442 | 36 | 10 |

These are source counts. The full audit imports 1,190 HasseJump, 43 HasseTreedepth and nine URMTreewidth modules. Elaboration, kernel acceptance and the standard-only axiom dependency check against `propext`, `Classical.choice` and `Quot.sound` are pending.

**Finite checks.** All [five replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-90-replays) passed twice with assertions enabled and matching outputs. Guide checks covered 5,406 graph and budget combinations plus separate controls. Load tests exercised 87,381 words and 10,305 capped joins. Forced profile trials covered 3,300 graph and budget pairs and seven extra cases. Decision-only recovery made 96,670 search calls across 9,303 runs and checked 73,750 reports. A mixed-orientation graph initially exposed an edge ordering mismatch in the direct replay. After normalizing undirected pairs, direct extraction passed on 79 graph cases and 408 orders. Both recovery scripts were replayed twice again after a docstring correction. The finite suites do not certify the general bound.

Sixteen earlier replays passed. Their `jump_*_replay.py` stems are `schedule_search`, `automatic`, `solution`, `decomposition`, `bag_exact`, `bag_signals`, `bag_table`, `width_tape`, `width_completion`, `width_incidence`, `width_fill`, `width_machine`, `clock`, `growth`, `growth_twins` and `atoms`.

**Paper.** Two fresh cached offline Tectonic 0.17.0 builds produced byte-identical [195-page PDFs](preprints/hasse-jump-treewidth/paper.pdf) and matching TeX logs. The tracked PDF matches both builds. Neither log shows box warnings, missing characters or unresolved references. All 25 fonts are embedded. Visual checks covered pages 1–2 and 188–195. See the [rebuild instructions and digests](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper).

**Local evidence.** Nibbles scratch directory `/home/derekblair/projects/math/math-formalize90-196.M1o9YbXK`. The source manifest covers twelve Lean files, five replay scripts and both paper files at `510f87d974e8a50aeb3cf7c10527ed7264bb9a48`. The table gives one output per matching replay pair. No Lean build log is present.

| File | SHA-256 |
|---|---|
| `memory.log` | `43b04fae72f8d426530d03117a847893e294368dc2b4f8d90da6240363396557` |
| `initial.json` | `61b3f6af3eb6e46fbab73bbde773b800ea8006ae6a98ea608761e469fdf200c0` |
| `source-head.json` | `88ad5ab19f309bfd9efc46279e3748ede31252bf6b36ecc950d23dff6e2a2e87` |
| `docs-head.json` | `66a71ff293ba6ae7316ee84f1566be25586222eec3145757ad9fb1f5d42340f1` |
| `preflight.log` | `38a0abd159b68f40ab19d8eac61c7478f80ff50eab5d060f53c0558f45b0d914` |
| `plan.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `sources.sha256` | `4d519800285e5cd137a86e8d6d78824ae776a7a79331370f173156dd8c08ecef` |
| `check-final.log` | `9ea4860bc16feb12b75475e65a26ff437ba38d40c8ec1823f7f7e258209c0ee8` |
| `regressions.log` | `a4ee6e3c9c3377b176cde82622b3e713a12c6654ae87ffabdcc1e6ca20de82a5` |
| `width_guide-1.log` | `eda95ed362e0fe3b31eab3e7094ffc436bad9842e124be0d9c190c30f3942afe` |
| `width_loads-1.log` | `169ab69dd59fa2ee94ffa68dd5489308b9e2ff64c40b61d825cdf5713943b97a` |
| `width_profiles-1.log` | `8cf3c96e569f83efd9a19476327d9cb51a27f0a81250905ca34ff3e66bab8340` |
| `joint-1.log` | `aa826f8d00e18ead1598af1d77553cdea4acf06a0b28c887efcde31b1b693666` |
| `direct-1.log` | `1669c455a35ac71aa12472c8f834dcc7dbc262d5aec80e9afb12108efafc87b2` |
| `final-a/build.log` | `fb0ec39012898961b89e203f7cb3926b4620bac84649a8828d70023e482873e8` |
| `final-b/build.log` | `c6561109f035886d224c1bf84c06772093ee50af5cc1c6c0afd94508d1b11fb3` |
| `final-a/paper.log` | `4cbe443e503c33d3064534febc1e91a26558135d7393afbba9c0c46e1242a765` |
| `final-b/paper.log` | `4cbe443e503c33d3064534febc1e91a26558135d7393afbba9c0c46e1242a765` |
| `final-a/fonts.log` | `20715f06cde3ad706c277a66d9a3be5f7404965a5162d9b71f0364621dc0c221` |

## Tranche 91

**PARTIAL.** [Section 14](preprints/hasse-jump-treewidth/README.md#tranche-91) proves a bound of $2^{O((w+1)\log(w+h+2))}(n+1)^{O(1)}$ for both minima. Here $h$ is the maximum of three and the longest induced cycle length. A guide suffices to compute it. Single restorations at a minimal separator share a pair of terminals with paths of at most $2h$ edges. Searching all terminal pairs, retaining one successor per old bag and adding bags from small separators covers an optimum. A table can recover a short tape even when the directory contains mutually incompatible choices. The theorem charges rejections and recovery.

The sharper target follows when $h$ is polynomial in $w+2$, including after degree-two fill and clique splits. Arbitrary subdivisions of graphs in this class are covered. For unrestricted cover graphs we still have the quadratic exponent of §11.19 via the external theorem. Lemma 14.6 gives $2^{\Omega(k^2)}$ small separators on examples of size $2^{O(k)}$ surviving the reductions. Lemma 14.7 realizes $2^{m^3}$ rows on one prescribed guide at $k+1=5m$. Neither example proves a lower bound against arbitrary width algorithms.

The [29 draft modules](lean/docs/hasse-jump.md#tranche-91) include a second coverage argument. Minimize an extension with a pivot for each connected region touching a clique. Splitting at a clique preserves that property. At a minimum every maximal clique is a candidate and one can rebuild a width certificate from their subsets. The [entry points](lean/MathProofs/HasseJump/BagDetourExact.lean) are `Corridor.wide_trial`, `wide_width` and `wide_joint` with allowance $h=n+1$. They take no bag or metric premise. The last uses an exhaustive reviewer and the existing `jumpResult`. `exact_trial` and `exact_joint` permit shorter searches given the geometric hypotheses. The wide allowance has an input-dependent base. The polynomial bank bound takes a supplied directory.

**Still open.** The sharper simultaneous bound on arbitrary inputs and full Lean verification of an FPT decision algorithm remain open. The draft does not derive `Geometry` from the cycle bound, implement the guide cycle table or prove the machine cost of directory generation. The other profile drafts address path operations. They leave the entire tree transition proof and its cost unfinished.

### Tranche 91 checks

**Lean UNVERIFIED.** Nibbles reported a hard cgroup limit of 12,884,901,888 bytes (12 GiB), 32,386,544 KiB physical and 22,699,688 KiB available. The required `-M24576` exceeds the lane limit and half physical memory. With reserve it requires 28 GiB available. The host rule requires deferral. No lower cap was used. No Lean or Lake invocation, build log, elaboration result, axiom result or kernel replay exists for this tranche. Tranches 88–91 remain outside the tranche 87 audit.

**Branch.** Started clean at fetched PR head `0934eee5154bc47acdc7c9468e9b4ae798559e1f`. Checkpoints on `research/hasse-jump-treewidth` were `890222dad9` (comb), `2ab97368f4` (cycles and path drafts), `8fd234f60c` (joint search), `2924e08159` (short paths and tape table), `7d3805dedb` (prefix coverage), `d10ff3d132` (degree reductions), `12753ae179` (decision bridge), `cc143898d0` (coverage without supplied bags) and `d61edb84ae` (audit requests). The source and paper checkpoint is `babf171984f668873d246406e46d861c32dc6c8c`. The catalogue and proof map are at `2b4e5f7f40027d34ff58ff54d7146542acdde285`. GitHub reported draft PR #196 open and mergeable, with two queued build jobs at the initial and source checkpoints and one queued build at the documentation checkpoint. No CI pass is claimed.

**Static checks.** The offline [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) each passed twice with matching logs. All 43 shared sources matched PR #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The source graph contains 1,333 distinct files including roots. All 29 new modules occur once in dependency order. There are 264 additional paired `#check` and `#print axioms` requests, including 169 public theorem declarations, plus three examples and two IO blocks. The static scan found no forbidden proof markers. The full audit would inspect 1,219 HasseJump, 43 HasseTreedepth and nine URMTreewidth imports and allow only `propext`, `Classical.choice` and `Quot.sound`. The following counts describe the audit sources.

| Audit source | Library imports | Axiom requests | Examples | IO blocks |
|---|---:|---:|---:|---:|
| HasseJumpAudit | 1,271 | 7,972 | 399 | 117 |
| HasseJumpSolutionAudit | 312 | 1,010 | 53 | 14 |
| JumpStarAudit | 276 | 442 | 36 | 10 |

**Finite checks.** The [eight new replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-91-replays) passed twice with assertions enabled and identical paired outputs. The cycle length matched literal selection on 33,868 labelled graphs. Filtered and unfiltered prefix searches covered 6,505 graph and budget pairs each. In 323 cases extra rows alone destroyed compatibility with one optimum. The combined run checked both optima and the tie tag on 5,232 shuffled orders through six vertices, with 7,221 failed budgets and 67,062 tape records. The split experiment covered 765,808 strict splits and 1,341 stable tapes. Ten tapes exceeded optimum when starting wider. Subdivision checks reached 551 vertices. The obstruction tests checked 4,593 terminal cuts. The two profile tests included 65,572 ordered row comparisons and 9,000 triples of words.

All 21 earlier regression scripts passed. Their `jump_*_replay.py` stems were `schedule_search`, `automatic`, `solution`, `decomposition`, `bag_exact`, `bag_signals`, `bag_table`, `width_tape`, `width_completion`, `width_incidence`, `width_fill`, `width_machine`, `clock`, `growth`, `growth_twins`, `atoms`, `width_guide`, `width_loads`, `width_profiles`, `joint` and `width_witness`.

**Paper.** Two fresh cached offline Tectonic 0.17.0 builds produced byte-identical [202-page PDFs](preprints/hasse-jump-treewidth/paper.pdf) and matching TeX logs, font reports and extracted text. The tracked files match both builds. Neither log shows box warnings, missing characters or unresolved references. All 25 fonts are embedded. Visual checks covered pages 1–2 and 193–202. The [rebuild notes](preprints/hasse-jump-treewidth/README.md#rebuilding-the-paper) include both source and PDF hashes.

**Evidence on nibbles.** `/home/derekblair/projects/math/math-formalize91-196.5ccPny1R` holds the logs. The manifest includes 31 Lean files, eight Python scripts and the two paper files at the source checkpoint. The table lists one output per matching replay pair.

| File | SHA-256 |
|---|---|
| `memory.log` | `e6fc0d6eacf947875b99b94350bd4a9f9969406b73cc166b44a8636ad80ae1a3` |
| `initial.json` | `553c33d66fb65f159aafcb287e5a75accded7ef8042949bf5bbecdbdafa690f5` |
| `source-head.json` | `9e9483f021dd1e3c6cf8a76e9b8689f2753c43baeeb46658dfa3ebc5c9c055b2` |
| `docs-head.json` | `1207fd4ff0401ef044d851e996c4cdc644c6891bc8e47013aae6970542362f6b` |
| `preflight.log` | `62f0795b5d8fa364d12a00ac7338a3c3c2c700aec26f25862f543747c27b24c9` |
| `plan.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `sources.sha256` | `dfb66ff0f30f8326cda23ff3900f212ed5ea4c92725a41ad6b2b2f7440969630` |
| `public.txt` | `9184379f73844e21ce85f908c10e1441b04f7a0e98151251adfa766f9ff6769f` |
| `check-final.log` | `52d1593385fb849a0b11df6089c74a321ec47427974f2374b9ff515172c7b4c9` |
| `regressions.log` | `4ef35c827fdde73586cf2d0e5825f328815751cf53745d173a2f1ef291108116` |
| `holes-1.log` | `ab531bfc11f5872fb470de3f16ed3f5220cfb9779d62bc9457b08aeed94efa2f` |
| `detour-1.log` | `710888fd205285c0c83a0609c402d14c6ea7c015f9436000cf2e8ca8d37991a6` |
| `corridor-1.log` | `c95d7d23fdd53ad86536545936a9141f8e1ce77b4257903efc074b17f63ce4ad` |
| `inherit-1.log` | `5f83b012edeed7e0b20c75ebb87691cb8516c07b6e2f22f04a0e3bdb0d5eb8e5` |
| `stable-1.log` | `5713959fa241de9cabe79edf8d3cb7401aa4dec0fb6a90bed5a9a0fb48f3f0be` |
| `core-1.log` | `1bdd8e49a67152d0fbd6b901f5c7c1f34ce728b4a0c64cd3a5eb56d42519aecc` |
| `comb-1.log` | `ec0edcca6672a5f035e7e69854cb7600293bde7a0ccec78291584e04665fdfac` |
| `align-1.log` | `7e3eb53273eaf482f10699f43071a4b8dbd229431c18886aea7c8aa3f3a636c4` |
| `release-a/build.log` | `0bb64167f15f85a4b3d1a91b5935b8206db66ccf2e2999e39400e12c771446b5` |
| `release-b/build.log` | `2625b69e41779947d70bb0ad30db5ca8631bacadf72878993984124ba40499fd` |
| `release-a/paper.log` | `303a93ab7dc02a91e099906d170d993ebb654f24c35de0785b611f4323d062c0` |
| `release-b/paper.log` | `303a93ab7dc02a91e099906d170d993ebb654f24c35de0785b611f4323d062c0` |
| `release-a/fonts.log` | `7c2dd58032ba1b643add81cb1eb506af73c1b500682348243079e4303453baea` |

## Tranche 92

**PARTIAL.** [Theorem 15.1](preprints/hasse-jump-treewidth/paper.pdf#page=201) gives exact width decision at budget $k$. With $w$ the treewidth of the cover graph it recovers a minimum-width tape of $2n+1$ records and a minimum-jump extension in

$$
2^{O((w+1)\log(w+D_e+2))}(n+1)^{O(e+1)}.
$$

Here $D_e$ minimizes, over binary cycle bases with $e$ cycles exempted, the maximum over vertices of the number of distinct edges covered by the remaining cycles through that vertex. The algorithm needs neither a basis nor these parameters. For bounded $e$ and $D_e$ polynomial in $w+2$ this gives the sharper simultaneous bound. Examples include elongated toroidal grids. See the [paper overview](preprints/hasse-jump-treewidth/README.md#tranche-92).

**Written argument.** Count each small minimal separator $S$ with weight $f(S)(f(S)-1)$ for its $f(S)$ full components. A guide table counts ordered triples before enumeration. This permits comparing insertion orders, unranking triples and testing completeness of a distinct list of genuine cuts. For a balanced order keep the chosen cycles meeting the separator or the exterior of the prefix. Crossing parities put the contacts on each full side in at most $e+1$ components of the retained edges on that side. Multiple terminals then bound the output size. The rank lost locally can replace the global exception count. Lemma 15.5 separately constructs a family of controlled load in polynomial time.

**Open.** The final prefix alone can have $2^{\Omega(k^2)}$ small minimal separators even when clique-plus-one splits are unavailable. This obstructs explicit enumeration, leaving other width algorithms possible. Neither the unrestricted sharper bound nor a full Lean proof of the simultaneous algorithm is claimed.

**Drafts.** The [seven new modules](lean/docs/hasse-jump.md#tranche-92) connect short-path probes, packings, prefix coverage and binary tests to exact recovery. `rank_joint` assumes the required tests, and `census_joint` assumes valid lists with totals matching the wide reference search. `fallback_joint` allows $n$ centres per side and exhaustive review. The fast count and unranking, the derivation of the trace identities from graphs, the balanced order, the basis algorithm and the end-to-end time analysis remain written arguments.

### Tranche 92 checks

**Lean UNVERIFIED.** Nibbles reported a hard cgroup limit of 12,884,901,888 bytes (12 GiB), 32,386,544 KiB physical and 23,251,496 KiB available. The required `-M24576` exceeds the cgroup limit and half physical memory. Available memory also fell short of the 28 GiB reserve requirement. No Lean or Lake invocation ran, and no lower cap was used. There is no fresh build, elaboration or axiom output. Tranches 88–92 remain outside the [last full audit](#tranche-87-checks). A fresh build and a review of the resulting axiom reports against `propext`, `Classical.choice` and `Quot.sound` remain due.

**Branch.** Started clean at fetched PR head `f8a1338e2b7fc9496ed92ca74acce9a2983990fc`. Pushed `99fe929aa1` (guide count), `b7107f7238` (terminal search), `66c6ef02fa` (prefix coverage and exceptions), `4b61c08ecd` (joint recovery and audit), `a7cfeabb731dc60afac1903a3834ecc8f2aef603` (source and paper) and `cb0fdc5d3d` (documentation) to `research/hasse-jump-treewidth` before this record. [PR #196](https://github.com/derekblair/math-proofs/pull/196) remained an open draft. The initial, source and later documentation snapshots each showed two queued builds. No CI pass is claimed.

**Static checks.** The [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) each gave identical results twice. All 43 shared sources matched companion #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The 1,340 distinct sources including roots had balanced delimiters, acyclic imports and no forbidden markers. The new files also passed a direct scan for `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` and `axiom`. All seven imports occur once in dependency order. The [audit source](lean/HasseJumpAudit.lean) pairs 72 new `#check` and `#print axioms` requests including 39 theorems, plus two examples and one IO block. These are counts of source requests only.

| Audit source | Library imports | Axiom requests | Examples | IO blocks |
|---|---:|---:|---:|---:|
| HasseJumpAudit | 1,278 | 8,044 | 401 | 118 |
| HasseJumpSolutionAudit | 312 | 1,010 | 53 | 14 |
| JumpStarAudit | 276 | 442 | 36 | 10 |

**Finite checks.** The [eight new replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-92-replays) each passed twice with assertions enabled and identical output. Counting and unranking matched 34,522 triples across 11,982 queries. The adaptive tests covered 1,100 labelled graphs through five vertices and 5,232 shuffled orders through six. On the orders both optima and the tie tag agreed, with 73,715 prefix and budget pairs, 7,221 rejected budgets and 67,062 tape records. In 19,515 small terminal trials the count detected every incomplete filtered list and certified 919 despite the packing hypothesis failing. Two centres per side at radius zero recovered all 104 two-vertex cuts on the 16-cycle.

The packing replay made 4,788 comparisons. The cycle replay checked 209,772 prescribed quadruples. Of 67,386 exceptional side cases, 1,842 attained the component bound. The rank replay compared 87,946 factorizations and 97,230 unit traces, saving coordinates in 43,767 cases. The exchange replay checked 6,984 weighted minima. Its final incidence peak exceeded optimum in 258 small cases, consistent with the approximation guarantee. All 29 previous regression scripts passed, comprising the 21 listed under [tranche 91 checks](#tranche-91-checks) and its [eight new replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-91-replays).

**Paper.** Two fresh cached offline Tectonic 0.17.0 builds produced byte-identical [209-page PDFs](preprints/hasse-jump-treewidth/paper.pdf) and identical TeX logs, extracted text and font reports. All 25 fonts were embedded. The final logs had no warnings, unresolved references, missing characters or box diagnostics. Pages 1–2 and 201–209 were inspected visually. An earlier preview lacked a cached symbol font, so the final text spells out the Cartesian product. No installation was needed.

| Paper file | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-jump-treewidth/paper.tex) | `addc529627956eb9b0645fefbcdcc30c375a020b576e2464bd18120d7080d45c` |
| [paper.pdf](preprints/hasse-jump-treewidth/paper.pdf) | `4ff1dd0c2a8997b20e3446c776f354c2294092206a05e362a6b57b8bf7855aa2` |

**Evidence on nibbles.** `/home/derekblair/projects/math/math-formalize92-196.pVP0a519` holds the logs. All 19 manifest entries match the source checkpoint, covering nine Lean files, eight replay scripts and both paper files. For identical paired runs one digest suffices.

| File | SHA-256 |
|---|---|
| `memory.log` | `a6181d1a31878175912c905beee6451de2d650de807ec2cf178e7c0795c67829` |
| `initial.json` | `6bb4ffd4f1ddab2fd8101d31ffad177470f373ab17b95d1c18259d780b3d0107` |
| `first-head.json` | `55da3c99afa17e74b9f385e6da5b620a4526c444cb7b7298c1e6a47a649ccee2` |
| `drafts-head.json` | `8af523caf58ebdeb0262148e19033048250ed84585ad95397bba9bb71729780f` |
| `source-head.json` | `b2d639eda3f3ebe027f118ce9b76bc6ab5a89a34b12dfdf18b03f17c7f2da836` |
| `docs-head.json` | `032d50c307507e569fa42cc7a2df8b48fff340913044509041fc7c79375fdc04` |
| `docs-late.json` | `acc7744624d8752e63ab3c95e6e8ea8b94905bfe37ef36d8b9cd7e940fe24607` |
| `preflight-1.log` | `c110e7e5822fa5627454cc795861f0fa66e53b385be3b2f356b1380d2332ff0d` |
| `plan-1.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `sources.sha256` | `02fe519d1d4f544edb66f82660f73d5bdc3fe703c309a893ade20fc92dbc302e` |
| `public.txt` | `4e46275e8416d943f1bb19e9b4ebeb070029d4a68aa1667f0ecde53be0159707` |
| `check-final.log` | `8f39ce35b3b2db07f91c4f4251888cedb5719318404bdcc9696fb13434cdc6b7` |
| `regressions.log` | `75e9089284ab8310737cd686935118b0091b44d127073b302ae40017cf9a5842` |
| `census-1.log` | `e1e9dbcf2d6c8bb494966abb774c64208b727a44c9645ae25c858dcc3f23a6b3` |
| `adaptive-1.log` | `964259ead4b7e32b49cdf6b6ba491582b4c79ecab0b0ac220fa7cc610b880b2d` |
| `terminals-1.log` | `3c3cb945ce930c570cf96f5b8ef16b52fdb34d92a5d2c6ba9ef3806ac6df1028` |
| `packing-1.log` | `2bcdc113738f41750eff8161760e24daf918cb6714c38c02588e9b9b98db8406` |
| `basis-1.log` | `ea78b70551cf3ba0499d83bbd73bd0b93591d745ce5138b7a3ed407ccd8c6b00` |
| `exceptions-1.log` | `1aa35e88ecdcfce91f5a6e184fa3cdfa1a1c9ecc119e95d31020c2c83bbcda06` |
| `trace-1.log` | `97a9c8d0e4a6e69a218f9edace441d0fc9478710c09d7232b6c5d26030de65f9` |
| `exchange-1.log` | `aa66c4ff8bdaf3caa8096389d99231bddd28752a3af6de9b4f4172cb0ff7694c` |
| `release-a/build.log` | `f727e5fbb639c4a232070f3be1d0e63ef1437a162d6fb844ef4ccc81cba8152c` |
| `release-b/build.log` | `f9cb6dd9ae76479cf081eeef470122705c24fbc49cae35ce60ad737151b2c0a5` |
| `release-a/paper.log` | `4d35c407f644e160c2beabe07de8ea2827b5bbb7b71c781f5af766688103c7dd` |
| `release-b/paper.log` | `4d35c407f644e160c2beabe07de8ea2827b5bbb7b71c781f5af766688103c7dd` |
| `release-a/fonts.log` | `5a082cb5f657a47adb7bbcd0787a5a65f6a62dd0bb3609e065c900dcd8870944` |
| `release-a/paper.txt` | `79423cf8da9fb81aad54c89e53246a3e0b9a982c16f52990b6fab0ed4606d11e` |

## Tranche 93

**PARTIAL.** In [Theorem 16.1](preprints/hasse-jump-treewidth/paper.pdf#page=208) a binary tree partitions the vertices into leaf blocks of size at most $p$. Each tree cut admits a set of at most $t$ vertices meeting every crossing edge. The set may depend on the cut and use vertices from either side. With $K=k+1$, the written decision and construction bound at budget $k$ is

$$
2^{O(K(t+1)^2+\min\{p,K\log(p+2)\})}(n+1)^{O(1)}.
$$

For both the minimum-width tape of $2n+1$ records and the minimum-jump extension, substitute the cover graph width $w$ for $k$ and add $O((w+1)\log(w+2))$ to the exponent. All rejected budgets are included. The algorithm takes the order matrix alone and interleaves the choices of parameters and leaf procedure. When $t=O(\sqrt{\log(w+2)})$ and $p$ is polynomial in $w+2$ it achieves the sharper bound for both optima. See the [paper overview](preprints/hasse-jump-treewidth/README.md#tranche-93).

**Written argument.** One approach restricts the prefix separator lists to a hereditary family on the original graph containing all bags of one optimal tree. Minimizing the numbers of large bags gives such a tree with well-linked bags. A linked set of size greater than $3t$ has at most $t$ members outside some block. The weighted count can charge outsiders at forget steps. The time bound above uses a different approach. Find an ordinary guide with bags of size at most $5t+1$ supporting additional leaves with private sets of size at most $p$. At a leaf either guess the private vertices on the retained tree or infer directions from components after deleting each proposed bag. The latter test allows several possible sites for a component with no boundary vertex. Closing under unary steps accounts for repetitions of nonterminal entries.

**Open.** Both earlier examples with parallel arms fit this bound. [Lemma 16.6](preprints/hasse-jump-treewidth/paper.pdf#page=215) rules out listing every well-linked small minimal separator within the sharper bound even on some graphs in the stated class. On unrestricted height-two examples there can be $2^{\Omega(k^2)}$ such cuts with $n=2^{O(k)}$. This leaves the complexity of other width algorithms open. No unrestricted improvement of the quadratic exponent is claimed.

**Drafts.** The [eight modules](lean/docs/hasse-jump.md#tranche-93) cover the hereditary restriction through stabilization, the descent to a leaf, explicit lists, weighted certification, recovery and local laws for directions. `layout_joint` and `counted_joint` require the existence of a decomposition with linked bags at the optimum and a correct reviewer. The `counted_joint` statement also assumes that the list totals match a filtered wide search. The derivation of the linked tree, fast count, guide construction, complete leaf algorithms and machine time bounds remain on paper.

### Tranche 93 checks

**Lean UNVERIFIED.** The nibbles lane had a hard memory limit of 12,884,901,888 bytes (12 GiB), with 32,386,544 KiB physical and 22,049,744 KiB initially available. The required `-M24576` exceeds the cgroup limit and half physical memory. Available memory also fell short of the required 28 GiB. No Lean or Lake invocation ran. No lower cap was used. There is no fresh build, elaboration result or axiom output. Tranches 88–93 remain outside the [last full Lean audit](#tranche-87-checks). A fresh build and a review of all axiom dependencies against `propext`, `Classical.choice` and `Quot.sound` are still due.

**Branch.** The fetched head and clean worktree matched `09ee90bf20964296580def6193af3efa7f6cda1a`. The following checkpoints were pushed to `research/hasse-jump-treewidth` before this record. [PR #196](https://github.com/derekblair/math-proofs/pull/196) remained an open draft. The initial head, the later recheck of that commit, the paper checkpoint and the documentation checkpoint each showed two queued builds. No CI pass is claimed.

| Commit | Change |
|---|---|
| `6490387d86` | Hereditary selection on prefixes |
| `873ec0b900` | Original bag constraint, width and joint recovery |
| `833f30d931` | Selection, regions, guide and private subset replays |
| `d5b5ccdf13` | Layout descent, list size, weighted checks and recovery |
| `ecc88a28ba` | Local direction laws |
| `8aa60dc8bd` | Direction and two-leaf comparisons |
| `71349c9a71c7a94f5ff1c7d981986f5d329ab111` | Crossing examples, paper and PDF |
| `26e24125809d7e3a8d59a219671911161e2e4088` | Proof map, catalogue and READMEs |

**Static checks.** The [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) each produced identical results twice. All 43 shared sources matched companion #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Across 1,348 distinct sources including audit roots the delimiters balanced, the import graph was acyclic and the marker scan was clear. A direct scan of the eight drafts found no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe` or `axiom`. Each new import occurs once in dependency order. The [audit source](lean/HasseJumpAudit.lean) pairs 46 new `#check` and `#print axioms` requests for 30 theorems, 13 definitions, two structures and one inductive type. It adds two examples and one IO block. These are source counts only.

| Audit source | Library imports | Axiom requests | Examples | IO blocks |
|---|---:|---:|---:|---:|
| HasseJumpAudit | 1,286 | 8,090 | 403 | 119 |
| HasseJumpSolutionAudit | 312 | 1,010 | 53 | 14 |
| JumpStarAudit | 276 | 442 | 36 | 10 |

**Finite checks.** The [seven new replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-93-replays) each passed twice with assertions enabled and identical output. Selection matched width on 1,100 labelled graphs through five vertices and both optima and the tie tag on 5,232 shuffled orders through six. The latter included 7,221 rejected budgets and 67,062 records. The small orders skipped no genuine cuts. The parallel-pair controls skipped two and omitted four candidates. The regional table matched 14,284 triples in 5,405 queries. On ten parallel paths the final weighted count at budget ten fell from 564,951,128 to 630.

The guide passed all 8,602 cases satisfying an independent torso test out of 16,284 comparisons. Four further promised controls passed. Direct comparison with 2,863 layouts included 81 outside the torso condition. On the two-biclique examples through 1,260 vertices, the replay checked 672 prescribed cuts and, on the smaller examples, witnesses for 18,480 pairs of terminal subsets.

The private subset test agreed with sequential processing up to dominance on 11,932 targets. The direction test agreed with the subset test on 91,438 targets, including 4,211 from seeded trials on five through eight vertices. For those trials the script samples at most twelve initial shapes per graph. Two-leaf joins agreed with elimination on 8,480 budget decisions across 2,144 graphs. Both leaves were independently feasible in 132 rejected joins. The prescribed root in the six-vertex cases is specific to the final join. These checks do not cover arbitrary guide compositions. All 37 previous regression scripts passed, comprising the 29 in [tranche 92 checks](#tranche-92-checks) and its [eight new replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-92-replays).

**Paper.** Two fresh offline builds with Tectonic 0.17.0 and cached resources gave byte-identical [217-page PDFs](preprints/hasse-jump-treewidth/paper.pdf), TeX logs, extracted text and font reports. All 25 fonts were embedded. The logs showed no warnings, unresolved references, missing characters or box diagnostics. Pages 1–2 and 208–217 were inspected visually.

| Paper file | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-jump-treewidth/paper.tex) | `260f88af8b5db00bffb5f8ff5ec5cd4e36327b1a6e450695ca65234e2280c1c0` |
| [paper.pdf](preprints/hasse-jump-treewidth/paper.pdf) | `c848aa5027833120e66facb8ce88b273bfceeffbb533d0244b7acf8641cd2c29` |

**Evidence on nibbles.** `/home/derekblair/projects/math/math-formalize93-196.KZYeiOSC` holds the logs. All 20 source manifest entries match the paper checkpoint, covering ten Lean files, seven new replay scripts, the extended count script and both paper files. Paired replays and preflights use one digest each. The `arrow` log is the `compass` replay.

| File | SHA-256 |
|---|---|
| `memory.log` | `05850d158a350f845695694eefa12150367be5480e63b17c94cb591f296a99c0` |
| `initial.json` | `70e6164f6eb1cf60f7bf570924c81d4529d2790e545e9ef6f7062dcb1e82903d` |
| `base-recheck.json` | `b2b8fd655701bdc3c4176b39db0887dea52a593edd8ff70ba4050d646dc284fd` |
| `first-head.json` | `15c9356d2b5204c878e59cd19579a491cb60b12842ee14f8ff8b2e25376b4075` |
| `drafts-head.json` | `e4d2714d9f4d5cc78a730432ac4c9e0169ab01df1c5f77aecb25076be39c472d` |
| `source-late.json` | `2809a4f296edbe41760ec092ff7c9744404a888fad14560177cca9fccde1ad97` |
| `docs-head.json` | `aae9860dcdab636f6bc3c7692f0325f394913f4ba6f8136b3041cb7595cff7ec` |
| `preflight-1.log` | `3c552308029561872c092b278e6006a78cb347afb4f4b58719e1f7c14ffbaddc` |
| `plan-1.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `sources.sha256` | `3438c511ad9a3f29eff0ca9e9e018683d680e20ccebaa8f3d61db5052b20b9d0` |
| `public.txt` | `26ec9f3ae0253eb836cea1767a2cb6f853bf95eec6c5868c29cd783eeb9bd1ed` |
| `check-final.log` | `057eb29cc5a4b71ea6c06001de95caf40e9d2536b2e9f5406b0d1a9bba304a9a` |
| `regressions.log` | `8967195afc4d8eb4bdebebac75b4e09aa4ab020954ae1261848dd23ea8ba6edf` |
| `select-1.log` | `ce1cbb90f08943a603a2e280a92e401f7b29295f756c396bd545d018d0fea662` |
| `regions-1.log` | `b98e3225158fed0b74117559b5e26159cc8a246d34b5b9539575b32ffb1ef95b` |
| `pockets-1.log` | `24ef6d417beb5cae8343c444a98dd9d7ff5b92ebe846cf8f1a726399043b54ab` |
| `bulk-1.log` | `a343937c99db74c8de89009954694b68e329ff47b2c08a167519a03f79de79f4` |
| `arrow-1.log` | `24d2fc9ef712f39dd6299782a6bf4467ab10c99bed57e7a7be8d88e9a9196711` |
| `leafjoin-1.log` | `8adda9dddab014c94f1dee5ff3a15a3de4b1e44e54485348fa376fe847efc63c` |
| `crossing-1.log` | `107f31bb30bee3881856a67e225330582bc9cdc65cf0ef067dbe722dff40cd66` |
| `release-a/build.log` | `fcaae9059307abde1f4dbe94c1c54670c1bba02e03321185abb34d699a28d624` |
| `release-b/build.log` | `fcaae9059307abde1f4dbe94c1c54670c1bba02e03321185abb34d699a28d624` |
| `release-a/paper.log` | `2e4201860213db3cf08ee230f23440321dd94f6184d616799bde9947c8c85ee4` |
| `release-b/paper.log` | `2e4201860213db3cf08ee230f23440321dd94f6184d616799bde9947c8c85ee4` |
| `release-a/fonts.log` | `bf4b722c18b18f7164f0f9e4c7f27f9635670b92202d1ae01a37db82c2c88b87` |
| `release-a/paper.txt` | `8694bebfdc1c0056304b228d06182d9155406ef8f3a45ea109cc131eefa2ba8e` |

## Tranche 94

**PARTIAL, Lean verified.** Fresh Lean ran on nibbles. Every module of the library, the three audit roots and the drafts of Tranches 88–93 compiled with Lean 4.35.0 at `-M24576` inside the lane's 12 GiB limit. The first compile of 29 drafts failed; the repairs keep the statements apart from two renamed declarations, two binder changes and one corrected transitivity proof. The full audit swept 28,149 declarations in 1,287 project modules, including 19,918 theorems, and every axiom report is one of `propext`, `Classical.choice` and `Quot.sound`. The build ran at the default trust level and no kernel replay was run, so the imported objects were not rechecked by the kernel.

**The two counts as a disjoint union.** [Section 16.1](preprints/hasse-jump-treewidth/paper.pdf#page=210) counts the selected cuts of size above $3t$ separately per block. For pairwise disjoint blocks this is an identity for arbitrary weights and candidate families. Charge a cut of that size to a block if it keeps at most $t$ names outside the block. At most one block is charged, since the cut then has at most $t$ names inside any other block and at most $t$ names outside both. The selected cuts are therefore the small cuts together with the disjoint union, over the blocks, of the charged cuts. The weighted sum over the selected cuts is the sum over the small cuts plus one sum per block. This holds in particular for the census weights of Section 15.1 on every prefix, and the number of selected cuts is at most the number of small cuts plus the numbers of charged cuts. The [new module](lean/docs/hasse-jump.md#tranche-94) proves these statements.

**Open.** The unrestricted sharper bound for both optima remains open; by the reduction of Section 11.19 it would improve exact treewidth decision on unrestricted graphs. The linked decomposition, the guide construction, the complete leaf procedures, the fast computation of either count and the end-to-end time bounds of Sections 13–16 remain written arguments.

**Drafts.** The new [module](lean/docs/hasse-jump.md#the-selected-cuts-as-a-disjoint-union) is `Detour.Select.BagSelectDisjoint`. The [29 repairs](lean/docs/hasse-jump.md#repairs-to-the-earlier-drafts) to the drafts of Tranches 88–93 are listed in the proof map. `Below.trans` and `SumPath.replaceLeft` are now proved by well-founded recursion on the three list lengths through private auxiliary definitions; the earlier case analyses for a right step of the second comparison did not type check. `Copies.below` and `Shortens.preserves` are renamed, `Ray.strip` takes its length hypothesis once, and `Shortens` takes the order implicitly.

### Tranche 94 checks

**Lean, fresh build.** The nibbles lane had a hard memory limit of 12,884,901,888 bytes (12 GiB) with `memory.oom.group` set, 32,386,544 KiB physical and 23,815,640 KiB available at the start. The required `-M24576` exceeds the cgroup limit. Every invocation used `-M24576` with one elaboration thread; no lower cap was used. So that an over-limit module could not take the whole lane down, the compiler processes ran in a user scope with the same 12 GiB `MemoryMax` as the lane and no swap limit, while the agent stayed in the lane scope. No module exceeded the limit: the largest peak resident set of one `lean` process was 6.51 GiB and the mean over the 1,349 modules was 3.03 GiB. No process was killed by the limit. The external objects of Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and its eight dependencies were read from the existing build of another worktree, whose `lake-manifest.json` is identical to this tree's; nothing was copied, installed or built for them. The 30 `HasseStarForest` modules of companion #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8` were extracted from local Git objects; its 43 `HasseTreedepth` sources are byte-identical to this tree's. The [driver](/home/derekblair/projects/math/math-formalize94-196.bLpapW4g/build_lean.py) compiled each module once, in dependency order, resuming after each repair.

The 1,349 compiled modules are the 1,287 project modules of the full audit, the umbrella counted among them, the three audit roots, 28 further joint proof modules and the 30 companion modules. The first 112 modules compiled with `-DwarningAsError=true`; one older module failed on a linter warning, so the remaining modules compiled without warnings as errors. The logs hold 912 linter and deprecation warnings in 274 modules, no error, and no `sorry`, `sorryAx`, `admit`, `native_decide` or `ofReduceBool`. The sum of the per-module compile times was 10,050 seconds; the wall time from the first module to the last audit was 3 hours 52 minutes, including the repairs. Every module of Tranches 1–94 is inside this build at the default trust level; the last kernel replay is the one of [Tranche 87](#tranche-87-checks).

**Strict audits.** [HasseJumpAudit](lean/HasseJumpAudit.lean) compiled in 253 seconds with a peak of 4.77 GiB. All 8,103 `#print axioms` requests produced their report: 7,462 list a subset of `propext`, `Classical.choice` and `Quot.sound`, and 641 declarations depend on no axiom. The 7,083 `#check` requests, 404 examples and 120 executable checks ran, including the new example and the census identity on eight names. The closing sweep reports `modules=1287 declarations=28149 theorems=19918 axioms=#[propext, Classical.choice, Quot.sound]`. [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) and [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) compiled with all 1,010 and 442 reports in order.

**Repairs.** The first compile failed in 29 of the 87 drafts of Tranches 88–93 and in two executable checks of the audit source. The [proof map](lean/docs/hasse-jump.md#repairs-to-the-earlier-drafts) lists each change. The repairs are syntactic apart from the two well-founded recursions, the budget bound of `BagGrowthProjection`, which now factors through the product of the two factors, and the descent of `BagSelectLayout`, which closes at the full region.

**Static checks.** The [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed offline with PR #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The plan is identical to the record of Tranche 92. Across 1,349 distinct sources including audit roots the delimiters balanced, the import graph was acyclic and the marker scan was clear. The full audit pairs 8,103 `#check` and `#print axioms` requests, 404 examples and 120 executable checks.

**Finite checks.** The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-94-replays) passed twice with assertions enabled and identical output. It checked the identity for every family of pairwise disjoint blocks on up to six names (1,155 families at three budgets), with all candidate sets and three random subfamilies under random weights, a double counting control with two overlapping blocks, and the weighted census of 65,153 minimal separators on the 1,100 labelled graphs through five vertices, where 357 cuts are charged to a block. All 45 regression scripts passed: the 37 of [Tranche 93 checks](#tranche-93-checks), its [seven replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-93-replays) and the new one.

**Paper.** Two fresh offline builds with Tectonic 0.17.0 and cached resources gave byte-identical [217-page PDFs](preprints/hasse-jump-treewidth/paper.pdf), TeX logs, extracted text and font reports. All 25 fonts are embedded. The logs showed no warnings, unresolved references, missing characters or box diagnostics. Pages 1, 210 and 217 were inspected visually.

| Paper file | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-jump-treewidth/paper.tex) | `060e3627b2daedc28d272fd95fed70667c3d6b0ded424138311608e6e29c1118` |
| [paper.pdf](preprints/hasse-jump-treewidth/paper.pdf) | `4b305466ed746582b687e85e75be5c3c728d4297167f53d5d45c62a9b275f6ba` |

**Branch.** The fetched head and clean worktree matched `6737caaf10ad2d3065c25735ef256f80fa55dd7c`; no newer commit was on the PR branch. The following checkpoints were pushed to `research/hasse-jump-treewidth` before this record. [PR #196](https://github.com/derekblair/math-proofs/pull/196) remained an open draft. The two integration runs of each push have stayed queued; no CI pass is claimed.

| Commit | Change |
|---|---|
| `56a4bde1c5` | Disjoint-union draft and replay |
| `d7a59f95e2` | Strict subset lemma in the detour search |
| `54ff561ac2` | Strict subset lemma in the search specification |
| `ba0560aa70` | Indexed fetch in the shortest-path table |
| `08590faf91` | Fold, piece and mixed drafts |
| `b19ed91870` | Path probe, projection and suffix drafts |
| `9d58bc3adf` | Strip, tail and net drafts |
| `e74aecd3a0` | Grid and queries drafts |
| `a5e2e79482` | Transitivity of the load comparison |
| `9c4b9d34b2` | Sum replacement, mark cut and kernel |
| `468e19a117` | Sums, extract and review cost |
| `40e28c3692` | Mark, block cell and rebuild |
| `0a8445d780` | Block table and select decision |
| `9e76ffc982` | Descent at the full region |
| `cd06ac3233` | Module in the umbrella and the audit |
| `08fb8db407e4d2b0a5e37c8b6c0f4a1c2c9f0b7d3` | Executable checks in the full audit |

**Evidence on nibbles.** `/home/derekblair/projects/math/math-formalize94-196.bLpapW4g` holds the driver, the module records, the 1,349 logs and objects, the companion sources, the replay and regression logs and both release directories. Paired replays use one digest each.

| File | SHA-256 |
|---|---|
| `build.jsonl` | `3c5543f900c093b01ae5368763f16910b03b57b864c5cada9558a3f0300ebd3d` |
| `memory.log` | `0108737f6b9952a6a2b5529af531f886d175cc9d270222d228bccb14ef1a2231` |
| `build_lean.py` | `47492d9d1ebcef79b227c02bbd2060d60ecd4f03cbe8af76828eb9972c329a7f` |
| `preflight-1.log` | `a3a88d0f3708d9b31d159182f6f9e1d633e0692f6879875768b828807e5b2083` |
| `plan-1.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `disjoint-1.log` | `60487cbda8af5d13d485e03fceed28f7415b9dbdc77106542b3ada595dc71845` |
| `regressions-1.log` | `5b96a6de9b1b17f6ed85b4151640d9cf99f6a0d1727b01c1182fa0bccee8c355` |
| `release-a/build.log` | `2b5e3d236b52f69ddb0157540d4cd18fdda50e317cf1abfa173afd10035f1fea` |
| `release-b/build.log` | `5c6c106cc1c7a1a6845bc17112ab52c4631a725267d177dcc9a9f536d823aab7` |
| `release-a/paper.log` | `39bdb6c9d6b484d21b3a9f61875edde3909f195dc9b88b092329a9532d870486` |
| `release-a/fonts.log` | `7cb1531ff8d60edd6e3593350c507180aa6fdf3609d4e7370f97f03169097bd7` |
| `release-a/paper.txt` | `6d724cafabe1180885e373f1ec61e3cab628fadf37e554123f94f21b7d3d608d` |
| `logs/HasseJumpAudit.log` | `081eb838bbbeb2c46a65236324d550f9fd3ed617af36e8b228c63ac3404fe83e` |
| `logs/HasseJumpSolutionAudit.log` | `10adab627efcada9cc30f1872a25400d1f24a0f3453f71e93709e98d1cfdc800` |
| `logs/JumpStarAudit.log` | `569b260b1d857966793ca1554237da2570a3a838898bc86a9604e92b226af860` |

## Tranche 95

**PARTIAL, Lean verified on nibbles; kernel replay passed.** Three new modules in `HasseJump.Frontier.Detour.Guide` prove three statements of the guide construction in [Section 16.2](preprints/hasse-jump-treewidth/paper.pdf#page=211). They compiled afresh with Lean 4.35.0 at `-M24576`, with warnings as errors, inside the lane's 12 GiB limit, as did the changed umbrella and the full audit. The kernel then replayed every object of the library, the 30 companion modules and the three audit roots, first over the imported external base and then from an empty environment through `Init`, `Lean` and Mathlib. The external objects were read from the build of [tranche 94](#tranche-94-checks); the 1,349 project objects of that tranche were reused after a digest check against its records. Nothing was installed.

**The centroid of a marked layout.** The guide search pads its boundary to $4t+1$ marks, assigns them to the leaves of a witnessing layout and chooses a centroid. [BagGuideCentroid](lean/MathProofs/HasseJump/BagGuideCentroid.lean) defines a `Tree` with regions at its leaves, `region` as the union below a node and `node` as the subtree at a position. `Tree.centroid` proves that descending into a child with more than half of the marks stops at a position whose upper side and children each hold at most half of the marks. With $4t+1$ marks, `Centroid.edge` shows that at a fork centroid one of the three branches has at least $t+1$ and at most $2t$ marks and that the edge into it has at most $3t$ marks on the near side. `fork_not_root` excludes the root once the marks lie in the tree. `leaf_marks` and `leaf_choice` give the $2t$ marks above and $2t+1$ marks inside a leaf centroid. `Realizes` and `Layout.tree` produce such a tree from a `Layout` derivation of `Detour.Select`.

**The covered cut.** [BagGuideCover](lean/MathProofs/HasseJump/BagGuideCover.lean) proves that a route through the complement of a cover cannot join a name inside the region to a name outside it: its first crossing edge would have both ends off the cover. `Guards.separate` states this for the two open sides, and `Guards.classes` applies it to the two mark classes of the first test, which `classes_off` keeps off the cover.

**The branching rule.** [BagGuideBranch](lean/MathProofs/HasseJump/BagGuideBranch.lean) defines a set grown from one of its members through itself and a solution of the second test. `Spread.must_delete` shows that every solution deletes an unprotected member of a grown set of $p+1$ vertices through a protected mark: otherwise the set lies in the residual component of that mark, which the solution bounds by $p$.

**The trust flag.** On this toolchain `lean --trust=0` does not send imported declarations to the kernel. An object holding an unchecked theorem `bad_false : False`, added with `debug.skipKernelTC`, imported without complaint under `--trust=0`, and the same declaration was rejected at once by `Lean.Kernel.Environment.replay`. Both replays below therefore apply the replay function to the stored objects and do not rely on the flag. A kernel check of the imported base requires the second replay.

**Open.** The guide search itself, its budget arithmetic, the bound on its number of calls and the recovery of the guide remain written. So do the linked decomposition of Section 16.1, the complete leaf procedures of Section 16.3, the fast counts and the end-to-end time bounds. The unrestricted sharper bound for both optima remains open.

### Tranche 95 checks

**Lean, fresh compile.** The nibbles lane had a hard memory limit of 12,884,901,888 bytes (12 GiB) with `memory.oom.group` set, a soft limit of 9,663,676,416 bytes and 32,386,544 KiB of physical memory. Every invocation used `-M24576 -j1`; no lower cap was used. The compiler processes ran in user scopes with the lane's 12 GiB `MemoryMax`; these scopes lie beside the lane, so an over-limit compiler would have been killed alone. No process was killed. The external objects of Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies were read from the same build as in tranche 94, whose `lake-manifest.json` is identical to this tree's. The 1,349 project objects of tranche 94 were reached through a directory of symbolic links after all 1,349 source digests had been matched to this worktree at `092350a76663` and all 1,349 object digests to the tranche 94 records.

The three modules, the umbrella and the full audit compiled with `-DwarningAsError=true` and empty logs for the four library modules: [BagGuideCentroid](lean/MathProofs/HasseJump/BagGuideCentroid.lean) in 4.6 s, [BagGuideCover](lean/MathProofs/HasseJump/BagGuideCover.lean) in 2.6 s, [BagGuideBranch](lean/MathProofs/HasseJump/BagGuideBranch.lean) in 3.7 s and the umbrella in 4.7 s, each below 3.4 GiB. [HasseJumpAudit](lean/HasseJumpAudit.lean) exited 0 with a peak resident set of 4.12 GiB. The first attempts failed: six at the centroid module (two clashes with tactic keywords, a fork region that could not be unified as an index, and a projection), four at the cover module and one at the branch module (a reversed case split and the types of three members). The first position relation indexed by the layout derivation was replaced by a tree in `Type`. The first compile of the audit failed in its new block: two definitions without `Decidable` instances, a missing `open` and two missing explicit arguments. The repairs touch the new sources and the new audit block only.

**Strict audit.** [HasseJumpAudit](lean/HasseJumpAudit.lean) produced all 8,129 `#print axioms` reports: 7,488 list a subset of `propext`, `Classical.choice` and `Quot.sound`, and 641 declarations depend on no axiom. All 26 new names report a subset of the three. The 7,109 `#check` requests, 407 examples and 121 executable checks ran, including the 26 new requests, the three new examples and the new positions, covered cut and residual components check. The closing sweep reports `modules=1290 declarations=28235 theorems=19962 axioms=#[propext, Classical.choice, Quot.sound]`. The new modules contribute 86 declarations and 44 theorems. [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) and [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) are unchanged, import neither the umbrella nor the new modules, were not recompiled and were replayed from their tranche 94 objects.

**Kernel replay over the imported base.** The [driver](#tranche-95-evidence) imports the 71 direct external dependencies and no project module, reads each single-part project object with `Lean.readModuleData` and applies `Lean.Kernel.Environment.replay` in dependency order. It rejects a constant already in the base, permits a repeated project name only for a theorem equal in name, type, universe parameters and value to the one present, hands it to Lean's own check, and verifies afterwards that every eligible constant is present. Two runs on the 1,349 objects of tranche 94 and one run on the 1,352 objects of this tranche passed. The last run replayed 30,094 constants, including 21,403 theorems: 29,807 were checked by the kernel and 122 were repeated theorem entries; 165 unsafe or partial constants were skipped by the replay function. No project object declares an axiom. The base held 815,823 constants at the default trust level and was not rechecked in these runs. The two runs on the earlier objects agree apart from their timings. Each run took about 2 minutes 10 seconds, with a scope memory of at most 1.99 GiB; the resident peak of 8.09 GiB consists mostly of mapped object pages.

**Fresh kernel replay.** The second [driver](#tranche-95-evidence) imports `Lean` only and starts from `Lean.mkEmptyEnvironment`. It computes the import closure of the 71 direct external dependencies from the `imports` field of their objects, loads the main, server and private parts of each together and replays them in dependency order, then the project plan. Unsafe and partial constants are added with `addDeclWithoutChecking`, since later declarations refer to them and the replay function skips them; the 733 unsafe and 4,029 partial external constants are therefore not kernel-checked. Constructors and recursors of unsafe inductives are generated with them.

The first run passed: 10,976 external modules, namely Mathlib 8,625, `Lean` 792, `Init` 653, `Std` 494, Batteries 195, Aesop 132, ImportGraph 35, Qq 14, Plausible 13, ProofWidgets 13, Lake 6 and LeanSearchClient 4, with 798,311 constants including 549,030 theorems. The kernel checked 792,532 constants and passed 1,017 repeated theorem entries through the equality test. The only axioms in the environment are the twelve of `Init`: `propext`, `Quot.sound`, `Classical.choice`, `sorryAx` and the eight compiler constants `lcProof`, `lcCast`, `lcUnreachable`, `lcErased`, `lcVoid`, `lcAny`, `Quot.lcInv` and `isScalarObj`. No project theorem depends on `sorryAx`, as the axiom reports above show. This run then replayed the 1,349 project objects of tranche 94 with the new umbrella and audit objects and missed the three new modules, which its plan predates. The second run used the plan of this tranche and passed: the same 10,976 external modules with the same counts, then all 1,352 project objects with 30,094 constants including 21,403 theorems. The kernel checked 29,807 of them and 122 repeated theorem entries passed the equality test. The 165 partial constants that the replay function skips are compiler-generated `_unsafe_rec` helpers, three of them in the new centroid module; no project object declares an axiom. The external lines and the 1,349 common project lines of the two runs agree apart from their timings. The first run took 64 minutes 37 seconds of wall time and 3,713 seconds of kernel time on the external modules, the second 60 minutes 13 seconds and 3,475 seconds, followed by 108 seconds on the project objects. The slowest modules were `Mathlib.CategoryTheory.Sites.SheafCohomology.Basic` at 88 s and `Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris` at 86 s. The scope memory peaked at 6.97 GiB in the first run and 9.48 GiB in the second, and the resident set at 8.98 GiB and 9.33 GiB, within the 12 GiB limit.

**Static checks.** The [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed offline with PR #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`; the plan is identical to the record of tranche 94. Across 1,352 distinct sources including audit roots the delimiters balanced, the import graph was acyclic and the marker scan was clear. The full audit queues 8,129 `#print axioms` requests, 7,109 `#check` requests, 407 examples and 121 executable checks; the preflight requires exactly one closing sweep. `git diff --check` passed.

**Finite checks.** The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-95-replays) passed twice with assertions enabled and identical output: 2,251,222 marked trees through six leaves and six marks, with 2,111,288 fork centroids, 139,934 leaf centroids, 68,520 balanced edges and 15,130 leaf choices; 12,198 covers and 4,734 uncovered cuts on all labelled graphs through four vertices; 11,768 solutions and 8,230 spread sets on the same graphs. All 46 regression scripts passed: the 45 of [tranche 94 checks](#tranche-94-checks) and the new one.

**Paper.** Two fresh offline builds with Tectonic 0.17.0 and cached resources gave byte-identical [218-page PDFs](preprints/hasse-jump-treewidth/paper.pdf), TeX logs, extracted text and font reports. All 25 fonts are embedded; the four math symbol fonts carry no Unicode map. The only match of the diagnostic grep is the banner line of package `infwarerr`. The text of pages 1, 211, 217 and 218 was inspected.

| Paper file | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-jump-treewidth/paper.tex) | `265a0089bb0ceaafe8c0a7dfbe010b58dc76666f4ae6eae9b99d6e65d89c5304` |
| [paper.pdf](preprints/hasse-jump-treewidth/paper.pdf) | `80a8e71478168c0d4b1cdeb234e85ae3905dbb854959e1c685b032542e983311` |

**Branch.** The fetched head and clean worktree matched `092350a766639f38a6da80f08cb482fd623af731`; no newer commit was on the PR branch and both integration runs were queued. The following checkpoints were pushed to `research/hasse-jump-treewidth` before this record. [PR #196](https://github.com/derekblair/math-proofs/pull/196) remained an open draft. No CI pass is claimed.

| Commit | Change |
|---|---|
| `17d603acd9` | Three modules, umbrella, audit and replay |
| `1e7bf3e078` | Paper, proof map, READMEs, contents and the checks of the first fresh replay |

**Evidence on nibbles.** `/home/derekblair/projects/math/math-formalize95-196.lPqMXr2PkV` holds both drivers, the run script, the overlay of objects, the logs and both release directories. The three drivers and scripts are not part of the repository.

<a id="tranche-95-evidence"></a>

| File | SHA-256 |
|---|---|
| `ReplayLibrary.lean` | `68dc42aef5cd294926bf3b059a3bdb963a403bcc88ee45e2c62230301e1e182d` |
| `ReplayFresh.lean` | `36a686d2ba932444fd019d30351afa752a90b5fac325ebeb6d96f33600a2212d` |
| `run_lean.sh` | `010b1694a987071bd4c3c00e19bbffe3a7de6641710fd85b029648e6572c6e48` |
| `replay-a.out` | `10e3a4a0c271e46d0d6af08b20ed0d8dfb68f2d153f246b96e57c70efd85882a` |
| `replay-c.out` | `c49210232a4b54ff6ad1489bfc6dd16d29e45d5c3892af6c4f971ee95e7b01e1` |
| `logs/centroid-7.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `logs/audit-2.log` | `0779ede08c08774a17e30a8ee3ecec85042c216579af6546213166292701c42d` |
| `fresh-c.out` | `f52f1bb3769e3a3c3dd543fc5c8e903fa50f95d311c17882b41b431642c605ab` |
| `fresh-d.out` | `3bad9c817747b3bd80c998623807f1e28d2fd50887abe40a2aeb92b90d7b0f44` |
| `fresh-d.memory.log` | `79eaec73bd8478b4480c16918d3cf97247509b9b275d10d04b1946946bd679d1` |
| `replay-guide-1.log` | `765b006d8ee378cf78e0e95951437126f02b20263d8cb2f67ffab563d875db3d` |
| `regressions-1.log` | `21770f021c53f272c17436059c2d214ec3da0084fd12446b852d89785b909752` |
| `release-a/paper.pdf` | `80a8e71478168c0d4b1cdeb234e85ae3905dbb854959e1c685b032542e983311` |
| `release-b/paper.pdf` | `80a8e71478168c0d4b1cdeb234e85ae3905dbb854959e1c685b032542e983311` |
| `release-a/paper.log` | `e276c2d3c82a09373d4df3bb1ac1f2094c1ffced93328de11292716603cbaebd` |

## Tranche 96

**PARTIAL, Lean verified on nibbles; kernel replay passed.** Five new modules in `HasseJump.Frontier.Detour.Guide` prove the guide search of [Section 16.2](preprints/hasse-jump-treewidth/paper.pdf#page=211) relative to its tests: the two tests and their success from a layout, the deletion tree of the second test with its node bound, the budget of the two tests, the bound on the number of calls and the existence of a tree of calls from a layout. They compiled afresh with Lean 4.35.0 at `-M24576`, with warnings as errors, inside the lane's 12 GiB limit, as did the changed umbrella and the full audit. The kernel then replayed every object of the library, the 30 companion modules and the three audit roots over the imported external base, which the second fresh replay of [tranche 95](#tranche-95-checks) had checked. The objects of the earlier tranches were the build of tranche 94 and the three modules, the umbrella and the audit of tranche 95, reached through a directory of symbolic links after digest checks. Nothing was installed.

**The two tests.** [BagGuideTests](lean/MathProofs/HasseJump/BagGuideTests.lean) defines `First`, the first test: the marks split into deleted names and two sides of at most $3t$ marks each, and a cut off both sides, of size at most $t$ together with the deleted names, keeps the sides apart in the residual graph. `Second` is the second test: $2t+1$ protected marks and a set of at most $t$ names off them whose residual component at every protected mark has at most $p$ vertices. Both are stated for a graph. `Layout.tests` shows that a layout with blocks of at most $p$ vertices makes one of the two tests succeed in the graph induced on the current set. At a fork centroid the cover of the branch found by `Centroid.edge` passes the first test with its own marks deleted (`first_of_cover`), where `Realizes.node` and `Realizes.parent_thin` locate the thin sides of the layout tree. At a leaf centroid the marks off the cover either fit in one side of the first test or leave $2t+1$ protected marks for the second test, whose residual components the cover confines to the block since no route through the complement of the cover leaves the block (`Guards.confine`, `leaf_tests`). A single leaf uses the empty cover in the induced graph.

**The deletion tree.** [BagGuideDelete](lean/MathProofs/HasseJump/BagGuideDelete.lean) specifies the deletion tree of the second test by `Grows`: a finder reports the unprotected part of a set of $p+1$ vertices grown from a protected mark off the current deletions whose residual component has more than $p$ vertices, and reports something whenever there is such a mark; `deleteFind` is such a finder for $p>0$. `Route.exit` finds the first edge of a route leaving a set and `Route.prefix` the part of a route up to a vertex, so `Grown.step` grows a set reached from its mark by one vertex of the residual component along an edge, `Grown.exists` grows $p+1$ vertices when the component has more than $p$, and `Grown.spread` turns a grown set with two members into a spread set, to which `Spread.must_delete` applies. `Grows.sound` shows that every set returned from a start avoiding the marks is a solution, `Grows.complete` that every solution of size at most the budget covers a returned one, `Grows.visits` bounds the visited nodes by $(t+1)(p+1)^t$ and `Grows.card_search` the returned sets by $(p+1)^t$, and `Solution.zero` that at $p=0$ a solution protects no mark.

**The budget.** [BagGuideBudget](lean/MathProofs/HasseJump/BagGuideBudget.lean) shows that two distinct names of one residual component are linked through the complement of the deleted names (`sideOf.link`) and that the component is the same from each of its names (`sideOf.same`). `First.set_budget` bounds the marks of every residual component of a successful first test by $3t$, since it meets at most one side, and `Solution.set_budget` bounds the components of a solution of the second test by $p$ vertices at the protected marks and by $2t$ marks elsewhere. `bag_size` gives the bag of at most $5t+1$ names, `First.child` the child boundaries of at most $4t$ names, `Second.child` the private components and the boundaries of at most $3t$ names off the marks, and `tests_budget` the common statement. In the graph induced on a set every residual component at a name of the set lies in the set (`sideOf_induced_subset`).

**The calls.** [BagGuideCalls](lean/MathProofs/HasseJump/BagGuideCalls.lean) defines a `Call` of the search on a current set $U$ with a boundary $B$: a single bag when $U$ has at most $4t+1$ names, or a successful test on marks $W$ with a set $S$ whose residual components with boundaries of at most $4t$ names are the children, one call each, in the graph induced on the component with $S$. `Guards.restrict`, `Thin.restrict` and `Layout.restrict` show that cutting the blocks of a layout down to a subset keeps every cover, so the layout promise passes to induced subgraphs. `Call.bound` shows that a tree on $U$ with a boundary $B$ inside $U$ of at most $4t$ names has at most $|U\setminus B|$ nonterminal calls: the interior of a child on the component $D$ is $D\setminus W$ (`child_interior`), these interiors are disjoint subsets of $U\setminus W$, and the marks $W\setminus B$ padded to the boundary lie in $U\setminus B$ off them. `Call.children_bound` shows that a call has at most $|U|$ children, since the components are disjoint nonempty subsets of $U$.

**The search from a layout.** [BagGuideSearch](lean/MathProofs/HasseJump/BagGuideSearch.lean) proves `Call.exists`: from a layout of the graph with blocks of at most $p$ vertices the search builds a tree of calls from the empty boundary. The proof is by induction on a bound on the size of the current set, for a graph induced on the set. A nonterminal call pads its boundary to $4t+1$ marks inside the set (`exists_pad`), and one of the two tests succeeds. Its deleted names are chosen inside the set: a cut of the first test by its part inside the set, which keeps the sides apart since the interior of a route of the induced graph lies in the set (`Link.induced_interior`), and a solution of the second test by its part inside the set, which changes no residual component at a name of the set (`sideOf_congr`). Every residual component that is not a private leaf becomes a child on $D\cup S$ with the boundary $(D\cap W)\cup S$ (`components`, `sideOf_apart`); that set is strictly smaller than $U$, since the component has at most $3t$ marks and $S$ at most $t$ names while there are $4t+1$ marks, and the restricted layout serves the child in its induced graph (`induced_induced`). So the search never certifies failure when a layout exists.

**The trust flag.** On this toolchain `lean --trust=0` does not send imported declarations to the kernel, as [tranche 95](#tranche-95-checks) recorded. The replay of this tranche therefore applies the replay function to the stored objects over the imported base. The fresh replay from an empty environment was not repeated; the external base is that of the second fresh replay of tranche 95.

**Open.** The recovery of a usable guide from the tree of calls, the enumeration of the colourings and cuts of the first test and its running time remain written. So do the linked decomposition of Section 16.1, the complete leaf procedures of Section 16.3, the fast counts and the end-to-end time bounds. The unrestricted sharper bound for both optima remains open.

### Tranche 96 checks

**Lean, fresh compile.** The nibbles lane had a hard memory limit of 12,884,901,888 bytes (12 GiB) with `memory.oom.group` set, a soft limit of 9,663,676,416 bytes and 32,386,544 KiB of physical memory. Every invocation used `-M24576 -j1`; no lower cap was used. The compiler processes ran in user scopes with the lane's 12 GiB `MemoryMax`, so an over-limit compiler would have been killed alone. No process was killed. The external objects of Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies were read from the same build as in tranches 94 and 95, whose `lake-manifest.json` is identical to this tree's. The 1,352 earlier project objects were reached through a directory of per-file symbolic links after all 1,347 sources of tranche 94 had been matched to its records, all 1,347 object digests of tranche 94 had been matched to its records, and the objects of the three modules, the umbrella and the audit of tranche 95 had been matched to the digests recorded in its evidence.

The five modules, the umbrella and the full audit compiled with `-DwarningAsError=true` and empty logs for the six library modules: [BagGuideTests](lean/MathProofs/HasseJump/BagGuideTests.lean) in 4 s, [BagGuideDelete](lean/MathProofs/HasseJump/BagGuideDelete.lean) in 3 s, [BagGuideBudget](lean/MathProofs/HasseJump/BagGuideBudget.lean) in 6 s, [BagGuideCalls](lean/MathProofs/HasseJump/BagGuideCalls.lean) in 6 s, [BagGuideSearch](lean/MathProofs/HasseJump/BagGuideSearch.lean) in 6 s and the umbrella in 4 s, each below 3.2 GiB. [HasseJumpAudit](lean/HasseJumpAudit.lean) exited 0 with a peak resident set of 4.28 GiB. The first attempts failed: twelve at the tests module, six at the deletion tree, nine at the budget, eight at the calls and ten at the search, and the new audit block took five attempts in a separate root before the full audit passed at its first attempt. The causes were patterns of `rintro`, the association of a union of three sets, names resolved under the declaration prefixes `Realizes.` and `Layout.`, the order of the arguments of `Route.covered`, `Link.trans` and the centroid alternatives, the base case of a growth that would have required a link of a mark to itself, a false monotonicity statement for a grown set, which was removed, the absence of `Finset.Pairwise` and of the cardinality law for a disjoint union, an elimination of an existential into `Type`, which was replaced by a choice, the direction of the normalization of a cut, which shrinks to its part inside the set and therefore needs the interior lemma, two unification timeouts between an induced graph and the current graph, repaired by rewriting with the induction hypothesis first, lemmas renamed in this toolchain, and metavariable targets of `omega`.

**Strict audit.** [HasseJumpAudit](lean/HasseJumpAudit.lean) produced all 8,190 `#print axioms` reports: 7,549 list a subset of `propext`, `Classical.choice` and `Quot.sound`, namely 6,350 all three, 651 `propext` and `Quot.sound`, 541 `propext` alone and 7 `Quot.sound` alone, and 641 declarations depend on no axiom. The 61 new names report a subset of the three, except `Route.prefix`, which reports `propext` and `Quot.sound`. The 7,170 `#check` requests, 411 examples and 122 executable checks ran, including the 61 new requests, the four new examples and the new residual components, components and deletion tree check. The closing sweep reports `modules=1295 declarations=28382 theorems=20069 axioms=#[propext, Classical.choice, Quot.sound]`. The new modules contribute 147 declarations and 107 theorems. [HasseJumpSolutionAudit](lean/HasseJumpSolutionAudit.lean) and [JumpStarAudit](research/reports/2026-11-29-hasse-jump-treewidth/JumpStarAudit.lean) are unchanged, import neither the umbrella nor the new modules, were not recompiled and were replayed from their earlier objects.

**Kernel replay over the imported base.** The [driver](#tranche-96-evidence) of tranche 95 imports the 71 direct external dependencies and no project module, reads each single-part project object with `Lean.readModuleData` and applies `Lean.Kernel.Environment.replay` in dependency order, with the checks recorded in [tranche 95](#tranche-95-checks). Two runs on the 1,357 objects of this tranche passed with identical output apart from their timings. Each replayed 30,251 constants, including 21,518 theorems: 29,963 were checked by the kernel and 122 were repeated theorem entries; 166 unsafe or partial constants were skipped by the replay function, one more than in tranche 95, a recursion helper of the new call tree. No project object declares an axiom. The base held 815,823 constants at the default trust level and was not rechecked in these runs. The runs took 2 minutes 6 seconds and 2 minutes 23 seconds, with a scope memory of at most 2.51 GiB; the resident peak of 8.00 GiB consists mostly of mapped object pages.

**Static checks.** The [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed offline with PR #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. Across 1,357 distinct sources including audit roots the delimiters balanced, the import graph was acyclic and the marker scan was clear. The full audit queues 8,190 `#print axioms` requests, 7,170 `#check` requests, 411 examples and 122 executable checks; the guard of the closing sweep agrees with its 1,295 imports, and the preflight requires exactly one closing sweep. `git diff --check` passed.

**Finite checks.** The [new replay](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-96-replays) passed with assertions enabled: 45,541 instances of a layout and a set of marks on all labelled graphs through five vertices, with 40,960 successes of the first test and 43,849 of the second, 105,533 residual components of the first test, 93,504 private components and 34,338 other components of the second test; 84,073 deletion trees with 32,082 returned solutions and 40,830 covered solutions; and 46,590 layouts with 9,199 nonterminal calls, 91,720 terminal calls, 54,329 children and 21,300 private leaves. Its three corrections were a growth that added every neighbour at once, an assertion that the candidate set is nonempty at $p=0$, and covers restricted to the region instead of all names. All 47 regression scripts passed: the 46 of [tranche 95 checks](#tranche-95-checks) and the new one.

**Paper.** Two fresh offline builds with Tectonic 0.17.0 and cached resources gave byte-identical [220-page PDFs](preprints/hasse-jump-treewidth/paper.pdf), TeX logs, extracted text and font reports. All 25 fonts are embedded; the four math symbol fonts carry no Unicode map. The only match of the diagnostic grep is the banner line of package `infwarerr`. The text of pages 1, 3, 213 and 218 was inspected.

| Paper file | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-jump-treewidth/paper.tex) | `3a24e8cf2b67e5e86dcad5c5a4994fd1f1a6686a7f9d4d5636b8f842a0f8b52c` |
| [paper.pdf](preprints/hasse-jump-treewidth/paper.pdf) | `68d306a6ae2662e28abae181b71ed363ae97039b66f4dea5b25151500fcfde97` |

**Branch.** The fetched head and clean worktree matched `5d99947d4a4bb23ea4f0edffe3dfd7f91fdbd1ca`; no newer commit was on the PR branch and both integration runs on that head were queued. The following checkpoints were pushed to `research/hasse-jump-treewidth` before this record. [PR #196](https://github.com/derekblair/math-proofs/pull/196) remained an open draft. No CI pass is claimed.

| Commit | Change |
|---|---|
| `76a290b9ce` | Tests, deletion tree and budget modules, umbrella |
| `e9361f6730` | Call tree module with the call and child bounds, umbrella |
| `74a144b470` | Search from a layout, explicit budget lemmas, umbrella |
| `85837d06d8` | Audit block, guide search replay, proof map, research note, contents |

**Evidence on nibbles.** `/home/derekblair/projects/math/math-formalize96-196.8jT9UxqW` holds the driver, the plan, the run scripts, the overlay of objects, the logs and both release directories. The drivers and scripts are not part of the repository.

<a id="tranche-96-evidence"></a>

| File | SHA-256 |
|---|---|
| `ReplayLibrary.lean` | `5cc53d9b282b719f927945ec815fccd3b3e8502ef69a744d3e07f81227b0a28f` |
| `plan96.tsv` | `a24355365e9c5176ee5b0bf46e47b47fadb86c195e524f5edc556fea48725cfd` |
| `run_lean.sh` | `2a1b255fc2d15c23d4192ea651e25e62ec1e51a9a781a52c5d00fb0e56197524` |
| `compile_module.sh` | `c0cb3ba12e0f900ef239ce222e74257763cf250b70fa0dd5c8676a50dccc2891` |
| `render.sh` | `6f1b02baf030408ca78b267281b7a99663620fdf0acd8421dd73d08445897197` |
| `regress.sh` | `9e2ed5aac1840d0f4434296f001e1dbad08e47279472e131f59c60b42afaf4ee` |
| `Audit96.lean` | `40f0584d533b3490be0a6f0053953f7682eb0618980ee1b5e56b6247e56bb388` |
| `replay96-a.out` | `1ddf867eaf0a45b49753ab70668af047df31a421c71f57dd5ea16a614e5e5289` |
| `replay96-b.out` | `4172a890b146db8e64e11cd0838a0e5bb782906014f403c6c8e1ad2c01c395da` |
| `audit96-1.log` | `54b4afee3e154f301eb2e6c79b25ada607e17dc9949625fa2dff594ca837008a` |
| `tests-13.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `delete-7.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `budget-11.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `calls-10.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `search-12.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `umbrella-5.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `replay96-a.memory.log` | `df3f0a11807a962b54b9093dcd4bd25cf55b5e60ba6037beafaa2e4c041adf36` |
| `replay96-b.memory.log` | `7e0570fea6e4af04ad7c8db77b7264409fd2fc4b659d3d31a61e82496108b207` |
| `audit96-1.memory.log` | `91ec76dc5283e3b53f2504372bc582bb98910db364de8fcaef08751d94bfc39c` |
| `preflight-1.log` | `f2cf8822e32b1a59d5862102b54420f57c757268735232e48df1e9ac9562ccd1` |
| `preflight-star-1.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `release-a/paper.pdf` | `68d306a6ae2662e28abae181b71ed363ae97039b66f4dea5b25151500fcfde97` |
| `release-b/paper.pdf` | `68d306a6ae2662e28abae181b71ed363ae97039b66f4dea5b25151500fcfde97` |
| `release-a/paper.log` | `e64cfa36929a812bfb3adfe2e3e43254b057b413fdee2203dfd365b715743c05` |
| `regressions-1.log` | `ac3dfb863d6854978030bd848976d0336ec1b7bf1c854f41399a9ceeaeee807f` |

## Tranche 97

**PARTIAL.** The [guide recovery](lean/MathProofs/HasseJump/BagGuideRecover.lean) at the checkpoint and the [return to a layout](lean/MathProofs/HasseJump/BagGuideLayout.lean) give a layout at cover budget $5t+1$ and block budget $p$ from confined calls on a symmetric graph, for $p\ge 1$. Confinement is an explicit hypothesis. A successful test recorded by the call does not by itself certify the particular deletion set stored in it. The existence proof from a layout supplies confinement and uses choice.

The [proof map](lean/docs/hasse-jump.md#tranche-97) describes the additional results. The exhaustive first test is executable. The split-network shore characterization gives a separate specification for the faster search. The cost result bounds a sum of first-test search allowances and second-test deletion-tree visits. It uses the earlier finder with choice. It does not bound the execution time of the exhaustive cut search. The [numerical comparison](lean/MathProofs/HasseJump/BagSelectFatness.lean) assumes the size inequalities supplied on paper by disjoint paths. The graph construction proving existence of a linked optimal decomposition, implementation and cost of flow, complete leaf procedures, fast weighted counts and end-to-end bounds still lack complete Lean proofs. The unrestricted sharper bound remains open.

### Tranche 97 checks

**Checkpoint.** After fetching, the clean lane and its remote were at `386574410d603381c1fd8d3d27840086129541ee`, extending the open draft PR head `f2741d6035becd4db717ddf9f6b96bdd39f742dc`. Both reported build jobs were in progress. I checked the precursor's fresh Lean 4.35.0 build records on nibbles for `BagGuideCalls`, `BagGuideSearch`, `BagGuideTree`, `BagGuideRecover`, the umbrella and the audit. All six source hashes match the Git blobs at the checkpoint, and their objects and logs match the saved digests. The overlay check matched the other 1,353 objects and sources. The two previous kernel replays agree after removing timings. They report 1,359 modules, 30,371 constants, 21,582 theorems, 30,077 replayed entries, 122 repeated entries, 172 excluded entries and zero project axioms. The earlier audit checked 28,485 declarations in 1,297 modules with 20,119 theorems. Its 8,230 named axiom reports match in order and contain only the standard three axioms.

**Resumed build.** All six modules added on resumption, the updated umbrella and [full audit](lean/HasseJumpAudit.lean) compiled freshly and serially on nibbles with Lean 4.35.0, `-M24576 -j1 -DwarningAsError=true`, within the lane's 12 GiB cgroup. I used the installed toolchain and a private directory of links to the checked prior objects. Other Lean activity delayed launches. The lane cgroup recorded a peak of 9,666,658,304 bytes, 5,511 high-water events and zero maximum, OOM or kill events through replay. A first probe failed because the first Lean search root lacked the earlier objects. Linking the individual dependencies read-only resolved this. No installation or lower Lean cap was used. The solution and joint audit roots do not import the added modules and retain their earlier objects.

| Source | Successful log stem | Peak RSS (KiB) |
|---|---|---:|
| [BagGuideLayout.lean](lean/MathProofs/HasseJump/BagGuideLayout.lean) | `layout1` | 3,276,276 |
| [BagGuideFirst.lean](lean/MathProofs/HasseJump/BagGuideFirst.lean) | `FirstA` | 3,282,344 |
| [BagGuideSplit.lean](lean/MathProofs/HasseJump/BagGuideSplit.lean) | `SplitA` | 3,301,012 |
| [BagGuideWork.lean](lean/MathProofs/HasseJump/BagGuideWork.lean) | `WorkA` | 3,311,624 |
| [BagGuideSelect.lean](lean/MathProofs/HasseJump/BagGuideSelect.lean) | `SelectB` | 3,295,932 |
| [BagSelectFatness.lean](lean/MathProofs/HasseJump/BagSelectFatness.lean) | `FatnessA` | 3,312,360 |
| [HasseJump.lean](lean/MathProofs/HasseJump.lean) | `umbrella` | 3,523,256 |
| [HasseJumpAudit.lean](lean/HasseJumpAudit.lean) | `audit` | 4,695,624 |

**Repairs.** The first compile of `BagGuideSelect` resolved `Apart` to a list predicate. Qualifying `Select.Apart` restored the intended assertion about disjoint blocks. The focused audit first used an unavailable `Finset.isEmpty` on two negative examples. Both now check cardinality zero. The focused rerun passed 63 pairs of name and axiom requests, three examples and an executable test of five marks with one or two common neighbours, plus a zero-budget rejection.

**Full audit.** The sweep reported `modules=1303 declarations=28615 theorems=20213 axioms=#[propext, Classical.choice, Quot.sound]`. All 8,293 named reports matched their queries in order and used only subsets of those three axioms. The full file ran 7,273 name checks, 418 examples and 124 executable checks. The resumed modules add 130 declarations and 94 theorems.

**Kernel replay.** The existing driver replayed the dependency-ordered plan, including the replacement umbrella and audit, over the imported external base. Its last line reads `summary ok modules=1365 constants=30501 theorems=21676 eligible=30327 replayed=30205 repeated=122 excluded=174 axioms=0`. The 174 skipped entries are unsafe or partial. The driver checks repeated theorems for equality and checks for missing eligible entries after replay. Its peak RSS was 8,381,968 KiB. This was one resumed replay at default trust. The external base was imported, as in tranche 96. The earlier fresh replay from an empty environment was not repeated. The unchanged scratch driver emitted the same deprecation and unused-variable warnings as at the checkpoint. They were outside the project build.

**Static checks.** The [audit preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed with companion #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The plan contains 1,365 distinct sources including the audit roots. The import graph is acyclic, the delimiters balance and the marker scan is clean. The changed modules and audit contain zero uses of `sorry`, `admit` or `native_decide`. The closing audit guard agrees with 1,303 project imports. `git diff --check` passed.

**Finite checks.** The [two replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-97-replays) ran with Python assertions enabled. I corrected the checkpoint's integer ordering of bit masks to actual set inclusion and added counterexamples, checked the unrecursed components and spine length, and counted oriented edge visits explicitly. The layout traversal checked 253,979 blocks across 56,464 recovered guides from 46,590 layout cases. Six path controls lose the size bound without confinement. The first-test replay compared 106,716 budgeted flows with exhaustive cuts among 305,385 colourings across 6,435 instances. It inspected 121,286 extra cuts and performed 132,900 residual searches against an allowance of 133,240. The precursor log lists 48 passing scripts including its then-current recovery replay. This resume reran that replay after repair and added the first-test comparison.

**Paper.** Two cached Tectonic 0.17.0 builds gave byte-identical [PDFs](preprints/hasse-jump-treewidth/paper.pdf) (221 pages), TeX logs, extracted text and font reports. All 25 fonts are embedded, with 4 lacking Unicode maps. The only diagnostic grep match was the package banner for `infwarerr`. The title, verification summary, Sections 16.1 and 16.2 and verification scope were inspected.

**Branch checkpoints.** All the following commits reached both `research/hasse-jump-treewidth` and `lane/math-formalize97-196`. [PR #196](https://github.com/derekblair/math-proofs/pull/196) remains a draft. No remote CI pass is claimed.

| Commit | Change |
|---|---|
| `386574410d` | Inherited paper and replay checkpoint, carried to the PR with its repairs |
| `ab129450b8` | Correct mask inclusion, add controls and qualify the recovery claim |
| `0e77f1ebfe` | Require disjoint nonempty blocks in the layout recovery and check the covers |
| `02d851b4b3` | Compare first-test enumeration and split-vertex flow |
| `31c7b6b8cc` | First and second searches, shores, budgets, selection, profile descent and audit |

<a id="tranche-97-evidence"></a>

**Evidence on nibbles.** The previous build and replay records are in `/home/derekblair/projects/math/math-formalize97-196.JkMaE1Tk`. The resumed run records are in `/home/derekblair/projects/math/math-formalize97-196-resume.WI7S28ss`. Each successful source stem has a command and exit record (`.run`), timing (`.time`), output (`.log`) and a source and object digest pair (`.sha256`). The object paths in the plan refer to the build at replay time. The temporary object and rendering directories of the resumed run were removed after verification. The hashes below use the prefix `checkpoint/` for the previous evidence directory.

| Evidence | SHA-256 |
|---|---|
| `checkpoint/run_lean.sh` | `c8433780e7c1ad8f010ba70727ef6782a5a13cb679e0735c809fa0abb124d10f` |
| `checkpoint/audit-1.log` | `c4ba6078310de72ae9b684fc6f910979601527afba56484a03529beffc6fd77f` |
| `checkpoint/plan97.tsv` | `e3cb6e36c1894c19e4f45316e7030bd84551ba3e4d554ae30c9f13392d647cf6` |
| `checkpoint/ReplayLibrary.lean` | `5cc53d9b282b719f927945ec815fccd3b3e8502ef69a744d3e07f81227b0a28f` |
| `checkpoint/replay97-a.out` | `f01b23b4b87e6e2155e008571cd39614207f42759d3f4dfc00edc87336fd6f27` |
| `checkpoint/replay97-b.out` | `36a61bd296375a5a620efac4ce93aebc801f1701e547439e5770c2ed30956f7d` |
| `checkpoint/regressions-1.log` | `67e60459192a3fb4664363924279aa9abe379b83a1cca653304504b4ba4c1cf7` |
| `history.log` | `3ee8222a883964ee4d5eb2aec7eec3c84c853fd7691f0fb1cbbdbf2ae986fdb4` |
| `check-overlay.log` | `9b377f7e5f5c4b0460ac2dab5f60119b506eb29a37fcd154213e7864b18f20b7` |
| `cgroup.log` | `f9d69967507b71d5bdd0b49f23acafd674def62873aa8fd9d7703eb85717028e` |
| `kernel.log` | `d956fa0872233df55d514f6c270b9f88aecbf6ae13fa028579f5c9a07d9672a6` |
| `render.log` | `3e37ab52e0082fa3d93d49d4fe96821032c2c8c2670541b4a00fc70616d1b662` |
| `lean-one.sh` | `c05ab59ace46689180bbf887079350e7665ee4e06480863ce90d1b272595f832` |
| `preflight-final.log` | `3f68a6622e8701534f6f48bf815b773d3767c1ed980946f89ac32c82712df8de` |
| `star.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `extra2.log` | `9af20145a9d71bf52140555a6f51bd25795a2c547d0d85a1ac3416743643fca3` |
| `audit.log` | `0ff3f48954c3f34301743329c4ee39a48f0702ca48198c6e443593a420412efb` |
| `axioms-final.log` | `9c3a3a79751bc18dd51dabe234f18c73c65dc6499e321c1a5f362b5f98481008` |
| `plan.tsv` | `794dcf4c599bed3d00f5eca24bc46a905888f96ce18098c170f28c1e73313442` |
| `kernel.out` | `27e9d9bdf961bf1f5a9c5b40cad555a28f93ae79697822c8ef052e262319195a` |
| `kernel.time` | `4d25228fb01a5b63e7710e4ba34b2810c31c14d49afd0a424e443820edfd95f7` |
| `first-shores.log` | `ec6ead69dbb01cda9a864aabbe9f4e1d9f62c7d9e1269b55cb02ba33d31b1a35` |
| `recover-layout.log` | `5440e7efa67d7a2d9c74c616003f0ae31a05e087e8807dfb622b1b64149001d8` |
| `render.sh` | `adf412ab4374cee5b56573f04f27cc294b13c5ef4c05aad6e83db7952e09ddea` |
| `paper-release.log` | `7bb3e9c6d6e49e8a8b22b97a7386f97178a37cdddfa911d22b10339c7da8cd1b` |
| `paper.tex` | `a5b696fe9d2669b9d42778fac6b6eaebb1b8bee5a6f2f4186f4638a497aa3b75` |
| `paper.pdf` | `bf4520e06ddee1d6bc5df6f33ccd0c54c3e0e6ae8b508c28a2c4928d01c56b11` |

## Tranche 98

**PARTIAL.** The [proof map](lean/docs/hasse-jump.md#tranche-98) separates the minimum-cut computation, executable guide construction, operation counts and rooted decomposition step. For symmetric graphs and $p\ge1$, [guide](lean/MathProofs/HasseJump/BagGuideBuild.lean) takes the graph and the two budgets. Its success guarantee no longer requires supplied calls or confinement. On failure the claimed layout with parameters $t,p$ is impossible. A success outside that promise is allowed. The [work bound](lean/MathProofs/HasseJump/BagGuideAccount.lean) covers ternary assignments, unit arcs generated, arc inspections, discovery unwinds and deletion-tree visits. It leaves finite-set manipulation, ordering, growth and assembly unpriced. The faster adjacency-list implementation on paper is separate.

The [root step](lean/MathProofs/HasseJump/BagSelectRoot.lean) uses minimum-separator exchange in place of the path witnesses for the local bag bounds. Both copies preserve the required size inequalities at every position and shrink the deficient root. Global minimization with rerooting at an arbitrary offending bag, the complete Section 16.3 leaf procedures, fast weighted counts and end-to-end time bounds still lack complete Lean proofs. The unrestricted sharper simultaneous bound remains open.

### Tranche 98 checks

**Start.** A fetch of `research/hasse-jump-treewidth` gave `279519ae6abd1837db01edd6e1ecb4ecc72b169d`, matching the clean reused worktree on `lane/math-formalize98-196` and the open draft [PR #196](https://github.com/derekblair/math-proofs/pull/196). All three reported jobs were queued. No remote pass is claimed.

**Dependencies.** The prior verifier matched 1,353 source and object pairs. The four objects for calls, search, guide trees and recovery matched the tranche 97 records, as did their sources. I rebuilt six more dependencies from that tranche because their temporary object directory had been removed. The new private search root linked the unchanged objects individually. The solution and joint audit roots do not import this tranche and retain their earlier objects.

**Lean build.** Lean 4.35.0 compiled all fifteen new modules, the umbrella, the [full audit](lean/HasseJumpAudit.lean) and the six dependencies above serially on nibbles. Each invocation used `-M24576 -j1`. Source builds and the focused audit treated warnings as errors. There were delays while other Lean jobs ran. No tool was installed, and no lower Lean cap was used. The lane's 12 GiB cgroup reported a peak of 9,665,757,184 bytes through replay, with 4,186 high-water events, 0 maximum events, 0 OOM events and 0 OOM kills.

The five unsuccessful source attempts are preserved. The fixes replaced deprecated conditionals and removed redundant simplifier arguments in the scan and growth proofs, simplified the recursive equation in the augmentation proof, exposed the conditional and qualified the strict subset lemma in the split choice, and made the induced graph explicit and removed a redundant simplification in the charge proof. The table lists the successful attempts only. All 17 changed Lean sources match the checkpoint at `7d4e6e02a5` and their build hashes.

| Source | Record stem | Peak RSS (KiB) |
|---|---|---:|
| [BagGuideLayout.lean](lean/MathProofs/HasseJump/BagGuideLayout.lean) | `Layout1` | 3,258,168 |
| [BagGuideFirst.lean](lean/MathProofs/HasseJump/BagGuideFirst.lean) | `First1` | 3,321,708 |
| [BagGuideSplit.lean](lean/MathProofs/HasseJump/BagGuideSplit.lean) | `Split1` | 3,314,824 |
| [BagGuideWork.lean](lean/MathProofs/HasseJump/BagGuideWork.lean) | `Work1` | 3,324,448 |
| [BagGuideResidual.lean](lean/MathProofs/HasseJump/BagGuideResidual.lean) | `Residual5` | 1,840,720 |
| [BagGuideAugment.lean](lean/MathProofs/HasseJump/BagGuideAugment.lean) | `Augment6` | 1,854,596 |
| [BagGuideFlow.lean](lean/MathProofs/HasseJump/BagGuideFlow.lean) | `Flow6` | 1,848,236 |
| [BagGuideNetwork.lean](lean/MathProofs/HasseJump/BagGuideNetwork.lean) | `Network6` | 3,317,588 |
| [BagGuideSelect.lean](lean/MathProofs/HasseJump/BagGuideSelect.lean) | `Select6` | 3,304,996 |
| [BagSelectFatness.lean](lean/MathProofs/HasseJump/BagSelectFatness.lean) | `Fatness6` | 3,320,112 |
| [BagGuideAssemble.lean](lean/MathProofs/HasseJump/BagGuideAssemble.lean) | `Assemble7` | 3,305,908 |
| [BagGuideQuery.lean](lean/MathProofs/HasseJump/BagGuideQuery.lean) | `Query8` | 3,310,784 |
| [BagGuideGrow.lean](lean/MathProofs/HasseJump/BagGuideGrow.lean) | `Grow8` | 3,316,380 |
| [BagGuideOrder.lean](lean/MathProofs/HasseJump/BagGuideOrder.lean) | `Order8` | 3,322,720 |
| [BagSelectExchange.lean](lean/MathProofs/HasseJump/BagSelectExchange.lean) | `Exchange8` | 3,324,524 |
| [BagSelectMinimum.lean](lean/MathProofs/HasseJump/BagSelectMinimum.lean) | `Minimum8` | 3,324,444 |
| [BagSelectCopies.lean](lean/MathProofs/HasseJump/BagSelectCopies.lean) | `Copies8` | 3,334,412 |
| [BagSelectRoot.lean](lean/MathProofs/HasseJump/BagSelectRoot.lean) | `Root8` | 3,327,224 |
| [BagGuideChoose.lean](lean/MathProofs/HasseJump/BagGuideChoose.lean) | `Choose10` | 3,324,164 |
| [BagGuideBuild.lean](lean/MathProofs/HasseJump/BagGuideBuild.lean) | `Build10` | 3,336,556 |
| [BagGuideAccount.lean](lean/MathProofs/HasseJump/BagGuideAccount.lean) | `Account11` | 3,334,120 |
| [HasseJump.lean](lean/MathProofs/HasseJump.lean) | `umbrella11` | 3,548,164 |
| [HasseJumpAudit.lean](lean/HasseJumpAudit.lean) | `audit12` | 4,673,240 |

**Audit.** The focused check ran 123 new paired queries. The full sweep returned `modules=1318 declarations=29024 theorems=20483 axioms=#[propext, Classical.choice, Quot.sound]`. The fifteen new modules account for 409 declarations, including 270 theorems. All 8,416 axiom reports matched their queries in order. Only subsets of the three displayed axioms occurred. The full file also ran 7,396 name checks, 422 examples and 127 executable checks. The new examples include recovery of a layout with cover budget $5t+1$ from a successful guide and success under the original promise. The three executable checks exercise cancellation and rejection at the budget, induced networks, deletion and dead ends, private leaves, guide assembly, the recursive charge and both root copies.

**Kernel replay.** The previous driver ran once over the imported external base at default trust. All 1,380 entries matched the plan in order, including the umbrella, companion modules and all three audit roots. The summary was `summary ok modules=1380 constants=30907 theorems=21943 eligible=30722 replayed=30597 repeated=125 excluded=185 axioms=0`. Of the 409 new declarations, 395 replayed directly, three were repeats and 11 were excluded. Repeated theorems are checked for equality. Unsafe and partial entries are excluded. The driver checks for missing eligible entries after replay. Its peak RSS was 8,232,628 KiB. The external base was not rechecked from an empty environment. Deprecation and unused-variable warnings from the unchanged scratch driver are outside the project build.

**Static checks.** The [preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed with companion #194 pinned at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The import graph of 1,380 sources is acyclic, the delimiters balance and the marker scan is clean. The changed Lean files contain zero occurrences of `sorry`, `admit`, `sorryAx` or `native_decide`. The closing guard checks 1,318 project modules. `git diff --check` passed.

**Finite checks.** All 49 earlier regression scripts and [three new Python replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-98-replays) passed with assertions enabled. The residual replay compared 232,881 budgeted runs on 77,627 ordered lists with exhaustive shore minima and checked 92 split networks and a cancellation case. Of 6,243 inputs to the deterministic guide, all 1,972 with a layout found by the independent oracle succeeded, as did 269 others. The remaining 4,002 failed. The zero-budget sample includes 183 calls propagating child failure. The exchange replay made 513,156 comparisons on small graphs and 30,096 more in two path controls. One control exhibits failure of both local bounds before minimization.

**Paper.** Two offline builds with cached Tectonic 0.17.0 produced identical [PDFs](preprints/hasse-jump-treewidth/paper.pdf) (223 pages), TeX logs, extracted text and font reports. All 25 fonts are embedded and 4 lack Unicode maps. The only diagnostic grep match was the package banner for `infwarerr`. I checked the title, verification summary, Sections 16.1 and 16.2, and the closing scope and replay counts.

**Pushed checkpoints.** These commits reached both `research/hasse-jump-treewidth` and `lane/math-formalize98-196`. PR #196 remains a draft.

| Commit | Change |
|---|---|
| `c14bf9bb91` | Residual paths and cut potentials on small multigraphs |
| `5680b9e500` | Crossing scan and arc inspections |
| `1dfa79af0d` | Residual augmentations, budget and split capacities |
| `a6b2ce0527` | Separator exchanges and controls before minimization |
| `a42888da34` | Guide and split drafts, audit requests and provisional paper |
| `099aebb25f` | Independent layout comparison and replay documentation |
| `7d4e6e02a5` | Final split choice and recursive charge proofs |

**Evidence on nibbles.** The records are in `/home/derekblair/projects/math/math-formalize98-196.8zJhIgGd`. Each source stem has its command and exit status (`.run`), timing (`.time`), output (`.log`) and source and object hashes (`.sha256`). The paths in the plan refer to objects at replay time. Temporary build and rendering directories for this tranche were removed after verification. The driver is in the [earlier checkpoint directory](#tranche-97-evidence). The last two digests refer to the preprint files in this branch.

| Evidence | SHA-256 |
|---|---|
| `one.sh` | `a2b87ff89f488d5ebece0604dbe31f1679a9c67b92bf73ea83d4a22190b9cd14` |
| `build` | `61456773184bfa032d49184878d4aa06eb24cc106f0b0d103b4e4e762b0fb257` |
| `checklogs.py` | `747ef5e945f4385db7060ff4c7a8113f7f6edd75b320f86e5128e228bf51d3bc` |
| `check-source.py` | `5205dab9db80d1687289421434e9ce8bdd997242428b002dae0616854519eeb8` |
| `source-check.log` | `5271d35f06a53531bd14cd45f78c3cc524b4f281b40005aa742968f09d40cd4b` |
| `verify-prior.log` | `646cd08fcb87d15c28f33587a74c785689604ca9027477ab731ba2cba5c4954d` |
| `preflight-final.log` | `af08dc451b693a6d91cd659e3bbf5ed162f24127924fa97db3c11fb363a794f0` |
| `star-final.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `build-table.log` | `8fcd95a316de71fed5483a11f41591b9a6d6fbcb16cf424a5fb8d9829c951fd9` |
| `cgroup.log` | `a2401d6f4c22f2d190bbe647f30fab4d5c72ff0ea48a7bb942166dc1f97623fa` |
| `AuditExtra.lean` | `b3e8f2f64e03c82eedd3fa4ebdaba01f3442f847fa7ce2d252c8f983d75772ef` |
| `extra11.log` | `e08f22b76b6cf34d1a1afc98247b7bfc9671ef9e1b8abc9c09e7d140b7335e0d` |
| `extra-axioms.log` | `db1aca3c5bc02c8353d13149c69999aee376ca50e2f76d850804d12b16dfd604` |
| `audit12.run` | `72479985f031409e308cdd4927c8f60eafc03f8e15fc1c1684b8ae0251b8a37e` |
| `audit12.time` | `675ab8f8340fa60ec83171cede20693074b252a8b732e18dc9ce28dfef756761` |
| `audit12.log` | `c392f3e55c8bff2f88e720c8c60df056ef34c624afd803a17e3d96673a552f74` |
| `check-axioms.py` | `c9bfa2bceaa92b1f954d803782488148f58e07022d0f5a3adbbb8f463b9e1118` |
| `axioms.log` | `c20a36995c896f8a3668d954e43922644de5980e92563a16596dd28d7e3fa30e` |
| `plan.py` | `4cc358b8d2ae0cf3ed7b4c7f2845a95d60c2be13d1aa557baa2148a67eb96c4e` |
| `plan.tsv` | `f767f9763d25a92c0f67e5c62818ef9d58e33cad2413636e8f37a86ad2ddd90d` |
| `kernel.run` | `35404c97edda0549a7a08b413229ed45dcdcb38a9e41066819e8c4ce27527479` |
| `kernel.log` | `0d7c2481317051f30eb23d8682a620c729cae45319bc3e983bb9764a1e4f9a7c` |
| `kernel.out` | `9af5014f751576fa786bd36a357937ab067b55aa0337821b775f3084610713eb` |
| `kernel.time` | `922ed578f039ce891c9340f7516154bddd33be5797671ea8c2778627885c21eb` |
| `verify-results.py` | `c4ccac43b6596098713266776909648670b47797f3e0f54962da9f4e2b8c7bf8` |
| `verified.log` | `0d5348ee5d56cc63131e85f8de80d9e9f8eab0ca8573b85e00a633684e348edf` |
| `regress.sh` | `46decc63ed482075b0b0143b50f2945a3bde1ae87704b162d3aefddfc203a3b8` |
| `regressions.log` | `c14a08dfd40729b2901122fbcdfd77944ad60e70bab67a1d22551735ec3497d6` |
| `residual.log` | `da2b7eb86f0f2f7b4a417e3918dd00b7b8be58c1a730fad438d80557e084bcd0` |
| `exchange.log` | `ee951b0e52ab7a21a65b80990c99c1353073b8c502c4fb35fc162439ddf49329` |
| `guide-final.log` | `e99430f17963a5ed28ff8d08ffd8f72bb4e83972f2ebaafb6ba454cb8feaa0dc` |
| `render.sh` | `e9cb77947fe1e8d6299a8791d93ad6d03dbcfeba3e2fa38064c438b293df6820` |
| `render.log` | `982974e5cd73e4a2b6b998027d01ce59de4a45a060edb83349485d89510e3748` |
| `paper.log` | `75b5cbb178d96921a277f607c7f47991c79c921b71f12c0cfbbb5297ffa044c8` |
| `fonts.log` | `4e4e71b5317759a52163c93360b1bfd3fad1cd09b88eb94e213231046490ca5a` |
| `hashes.txt` | `7ded2478c5bb7039ccf9dd660d9a72027d39059b7f898463fd7f1db8833d2e55` |
| `checkpoint/ReplayLibrary.lean` | `5cc53d9b282b719f927945ec815fccd3b3e8502ef69a744d3e07f81227b0a28f` |
| `paper.tex` | `a08d58b3eaf3e6ce944802f6fe96522a9ca3a0edcd6e25954032df89f31c1b59` |
| `paper.pdf` | `9bac94e48a9d539cdd3c60196849f01a157943b954bebf5cb22e432402ada982` |

## Tranche 99

**PARTIAL.** The [global linked-decomposition lemma](lean/MathProofs/HasseJump/BagSelectGlobal.lean) is proved at every feasible width on a symmetric graph on `Fin n`. In particular one can start at treewidth itself. Moving a cut to an arbitrary deficient occurrence preserves all positive size counts across the cut. The new fork and the old occurrence both shrink in the two copies. Comparing the addresses below that fork gives a strict lexicographic decrease from the original tree, including at repeated bags. The minimum exists without bounding the number of occurrences. Reverse prefix order on addresses returns the original kind of forest decomposition.

The [selective recovery results](lean/MathProofs/HasseJump/BagSelectCertified.lean) remove the need to supply such a decomposition. The same witness works for intersections of offers from valid layouts. The [computed guide](lean/MathProofs/HasseJump/BagSelectGuided.lean) now suffices for a width decision and recovery of both optima with a $2n+1$ record tape. For $p>0$ failure excludes the layout promise at $t,p$. The total variant tries $p+1$ and falls back to the unrestricted search. The width optimum is certified against all passing outputs. Passing every local inequality at some larger width alone is insufficient, as the example of $K_{b,2b-1}$ in Section 16.1 shows.

The [two counters](lean/MathProofs/HasseJump/BagSelectForget.lean) compute the reference summands by charging each name once. The [leaf table](lean/MathProofs/HasseJump/BagLeafTable.lean) and [iteration](lean/MathProofs/HasseJump/BagLeafRepeat.lean) decide realizability on the supplied retained graph and target with any positive number of copies at nonterminal positions. A single ternary universe bounds the union of the tables for all expansions. See the [proof map](lean/docs/hasse-jump.md#tranche-99).

**Remaining work.** The first leaf algorithm still needs the choice of retained names, checks and attachment for hidden pieces, and the link to target generation and profile comparison. The directional leaf test is also incomplete. The count still enumerates the wide family, and `counted_both` assumes prefix certificates. Neither the explicit offers nor the fallback establish the sharper running time. Full machine-time bounds for the combined algorithms and the unrestricted sharper simultaneous bound remain open.

### Tranche 99 checks

**Start.** The clean reused worktree on `lane/math-formalize99-196` matched the fetched `research/hasse-jump-treewidth` and draft [PR #196](https://github.com/derekblair/math-proofs/pull/196) at `f3a162ba0d702ac596a6e2bc384c7b25e5916922`. All three reported CI jobs were queued. These checks are local to nibbles.

**Dependencies and build.** The prior verifier matched 1,353 unchanged source and object pairs. The four additional records for calls, search, guide trees and recovery matched the earlier checkpoint. The solution and joint audit roots retain their prior objects. The private search path reused these 1,357 objects. Lean 4.35.0 compiled 21 more dependencies, all twelve new modules, the changed umbrella and the [full audit](lean/HasseJumpAudit.lean) serially at `-M24576 -j1`. Builds and the focused audit treated warnings as errors. The 12 GiB lane cgroup recorded a peak of 8,021,946,368 bytes through replay, with 0 high events, 0 maximum events, 0 out-of-memory events and 0 out-of-memory kills. All fourteen changed Lean sources match the checkpoint at `96be8bd4e5` and the successful build records. The static scan found no `sorry`, `admit`, `native_decide` or `sorryAx` in them.

The first attempts for rerooting, forest conversion, position counting, block extraction, the leaf table and repetition needed repairs. These included name resolution, type and projection mismatches, induction cases and redundant or deprecated simplifications. The initial standalone smoke test on a three-element chain was interrupted after more than three minutes. Its replacement uses two elements and checks success, guide rejection and fallback. Only successful runs on the final sources are counted below.

| Source | Record stem | Peak RSS (KiB) |
|---|---|---:|
| [BagGuideLayout.lean](lean/MathProofs/HasseJump/BagGuideLayout.lean) | `GuideLayout1` | 3,314,076 |
| [BagGuideSelect.lean](lean/MathProofs/HasseJump/BagGuideSelect.lean) | `GuideSelect1` | 3,308,704 |
| [BagSelectFatness.lean](lean/MathProofs/HasseJump/BagSelectFatness.lean) | `SelectFatness1` | 3,324,088 |
| [BagSelectFromSchedule.lean](lean/MathProofs/HasseJump/BagSelectFromSchedule.lean) | `FromSchedule1` | 3,310,928 |
| [BagSelectLex.lean](lean/MathProofs/HasseJump/BagSelectLex.lean) | `Lex1` | 3,300,552 |
| [BagSelectExchange.lean](lean/MathProofs/HasseJump/BagSelectExchange.lean) | `SelectExchange1` | 3,317,312 |
| [BagSelectMinimum.lean](lean/MathProofs/HasseJump/BagSelectMinimum.lean) | `SelectMinimum1` | 3,311,120 |
| [BagSelectCopies.lean](lean/MathProofs/HasseJump/BagSelectCopies.lean) | `SelectCopies1` | 3,310,576 |
| [BagSelectRoot.lean](lean/MathProofs/HasseJump/BagSelectRoot.lean) | `SelectRoot1` | 3,327,516 |
| [BagSelectReroot.lean](lean/MathProofs/HasseJump/BagSelectReroot.lean) | `Reroot2` | 3,329,588 |
| [BagSelectToForest.lean](lean/MathProofs/HasseJump/BagSelectToForest.lean) | `ToForest2` | 3,325,960 |
| [BagGuideFirst.lean](lean/MathProofs/HasseJump/BagGuideFirst.lean) | `GuideFirst1` | 3,331,224 |
| [BagSelectForget.lean](lean/MathProofs/HasseJump/BagSelectForget.lean) | `Forget1` | 3,328,392 |
| [BagGuideSplit.lean](lean/MathProofs/HasseJump/BagGuideSplit.lean) | `GuideSplit1` | 3,323,636 |
| [BagSelectPositions.lean](lean/MathProofs/HasseJump/BagSelectPositions.lean) | `Positions2` | 3,323,060 |
| [BagSelectToBlocks.lean](lean/MathProofs/HasseJump/BagSelectToBlocks.lean) | `ToBlocks2` | 3,335,484 |
| [BagSelectGlobal.lean](lean/MathProofs/HasseJump/BagSelectGlobal.lean) | `Global1` | 3,330,272 |
| [BagSelectCertified.lean](lean/MathProofs/HasseJump/BagSelectCertified.lean) | `Certified1` | 3,318,488 |
| [BagGuideWork.lean](lean/MathProofs/HasseJump/BagGuideWork.lean) | `GuideWork1` | 3,335,788 |
| [BagLeafTable.lean](lean/MathProofs/HasseJump/BagLeafTable.lean) | `Leaf2` | 3,339,648 |
| [BagGuideResidual.lean](lean/MathProofs/HasseJump/BagGuideResidual.lean) | `GuideResidual1` | 1,854,940 |
| [BagGuideAugment.lean](lean/MathProofs/HasseJump/BagGuideAugment.lean) | `GuideAugment1` | 1,863,864 |
| [BagGuideFlow.lean](lean/MathProofs/HasseJump/BagGuideFlow.lean) | `GuideFlow1` | 1,856,380 |
| [BagGuideNetwork.lean](lean/MathProofs/HasseJump/BagGuideNetwork.lean) | `GuideNetwork1` | 3,339,324 |
| [BagGuideQuery.lean](lean/MathProofs/HasseJump/BagGuideQuery.lean) | `GuideQuery1` | 3,327,036 |
| [BagGuideGrow.lean](lean/MathProofs/HasseJump/BagGuideGrow.lean) | `GuideGrow1` | 3,332,184 |
| [BagGuideOrder.lean](lean/MathProofs/HasseJump/BagGuideOrder.lean) | `GuideOrder1` | 3,326,680 |
| [BagGuideChoose.lean](lean/MathProofs/HasseJump/BagGuideChoose.lean) | `GuideChoose1` | 3,327,756 |
| [BagGuideAssemble.lean](lean/MathProofs/HasseJump/BagGuideAssemble.lean) | `GuideAssemble1` | 3,329,448 |
| [BagGuideBuild.lean](lean/MathProofs/HasseJump/BagGuideBuild.lean) | `GuideBuild1` | 3,340,252 |
| [BagLeafRepeat.lean](lean/MathProofs/HasseJump/BagLeafRepeat.lean) | `Repeat2` | 3,331,956 |
| [BagGuideAccount.lean](lean/MathProofs/HasseJump/BagGuideAccount.lean) | `GuideAccount1` | 3,335,204 |
| [BagSelectGuided.lean](lean/MathProofs/HasseJump/BagSelectGuided.lean) | `SelectGuided1` | 3,330,696 |
| [HasseJump.lean](lean/MathProofs/HasseJump.lean) | `umbrella1` | 3,555,544 |
| [HasseJumpAudit.lean](lean/HasseJumpAudit.lean) | `audit1` | 4,320,216 |

**Audit.** All 105 new paired queries passed in the focused audit. The full sweep returned `modules=1330 declarations=29333 theorems=20668 axioms=#[propext, Classical.choice, Quot.sound]`. The new modules contain 309 declarations including 185 theorems. All 8,521 axiom reports matched their source queries in order and used only subsets of the three displayed axioms. The full source has 7,501 name checks, 424 examples, 131 executable IO checks and one environment sweep. The four new evaluations exercise repeated bags, empty and nonempty block extraction, double charges, retained path and width failures, strict gain from repetition with a nonrepeatable terminal, and both paths through the guided search.

**Kernel replay.** The prior `ReplayLibrary.lean` driver ran over the imported external base at default trust. It checked the entire project plan in order, including the companion and three audit roots. All 3,302 project imports read from local sources appeared earlier than their importers in the plan. The replay output ends in `summary ok modules=1392 constants=31211 theorems=22124 eligible=31018 replayed=30873 repeated=145 excluded=193 axioms=0`. Maximum RSS was 8,348,892 KiB. A repeat is a matching theorem already seen. Exclusions are unsafe or partial constants. The replay did not rebuild or replay Lean and Mathlib from an empty environment. The twelve added modules account for 309 constants, 281 replayed, 20 repeated, 8 excluded. The net increase since tranche 98 is 304 constants. Among the 1,380 earlier entries, only the audit root changed its counts, from 111 constants and 69 theorems to 106 constants and 65 theorems.

**Static checks and finite comparisons.** The [preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed against companion #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. The 1,392-source graph was acyclic, with balanced delimiters, 43 matching shared sources and no forbidden markers. The preflight's historical failed-snapshot counter concerns earlier coverage. The full build and ordered axiom check above supply the current result.

The 52 earlier Python regressions and [four new replays](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-99-replays) passed with assertions enabled. On all 1,100 graphs through five vertices, 11,910 rerootings and 517 splits from optimum trees preserved the required bounds. Four full-bag starts ended above optimum. Computed lists and intersections matched the width oracle, with jump and tie checks on 692 shuffled orders. Direct assignments agreed on 3,065 fixed targets and 34,199 pairs of counts. A separate comparison of 1,807,670 chains on 4,005 targets found 105 strict gains from repetition.

**Paper.** Two offline builds with cached Tectonic 0.17.0 gave identical [PDFs](preprints/hasse-jump-treewidth/paper.pdf) (225 pages), TeX logs, text extractions and font reports. All 25 fonts are embedded and 4 lack Unicode maps. The only diagnostic grep match was the `infwarerr` package banner. I inspected the title, verification summary, new arguments on pages 211, 218 and 220, and the finite results on page 224. The source and PDF hashes appear below.

**Checkpoints.** These reached both `research/hasse-jump-treewidth` and `lane/math-formalize99-196`. PR #196 remains a draft.

| Commit | Change |
|---|---|
| `3d930f43cc` | Obtain the starting binary decomposition from a schedule |
| `9ea469afc6` | Check global descent against chordal completions |
| `3d10e89d52` | Reroot trees, count positions and extract guide blocks |
| `c36a6a64af` | Prove selective recovery and intersection guarantees |
| `2c1705e7ed` | Add the retained table, forget counters and audit |
| `da4cccc25e` | Complete the global proof and update the paper |
| `e4b5cec276` | Prove closure under positive nonterminal repetitions |
| `96be8bd4e5` | Reduce the executable chain check and document the iteration |
| `bb5fb66ff9` | Compare repetition with direct enumeration |
| `a307d73a62` | Update the proof map and finite comparisons |

**Local evidence.** The records below are in `/home/derekblair/projects/math/math-formalize99-196.P42Ncceh` on nibbles. The replay driver is in the prior `math-formalize97-196.JkMaE1Tk` directory. The source and PDF are in the preprint directory. For each build stem, `.run` records the command and return code, `.time` the resource use, `.log` the output and `.sha256` the source and object hashes. The temporary object and rendering directories are removed after verification. The plans record the paths used during verification.

| File | SHA-256 |
|---|---|
| `one.sh` | `0d537b8477214c251f612cf5b52d1148d1b2bebf1e04b72e389f7ce61221651c` |
| `build` | `23aa13c5d6ce2d1dcc55e886a70f15ef2a8235a99b4ccc00c4ea6d3bdadb2e57` |
| `modules` | `37985e157c70bc5cc3b7c18d7ef603a9a17daaa18e61f8f27754fbc3210ecd89` |
| `checklogs.py` | `747ef5e945f4385db7060ff4c7a8113f7f6edd75b320f86e5128e228bf51d3bc` |
| `check-source.py` | `bb02a43fc4f390df88aedc4cf9473db4be870879fa7cef57c7e9f5b3494f7738` |
| `source-check.log` | `1029cde22de34e96bfb91b6dd7d9226cb1165926a36200fc3a533725da9ad19b` |
| `verify-prior.log` | `646cd08fcb87d15c28f33587a74c785689604ca9027477ab731ba2cba5c4954d` |
| `preflight-final.log` | `9dd3bc60a09c56659f6ccb604ff8c5d56893a83f0a374538c15964cfbf744b05` |
| `star-final.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `build-table.log` | `2efb15b5c1fb50cb04e662aa6d77c3be066261224f821afd18eedc22bd8e58b9` |
| `cgroup.log` | `ca5ae192f7dd5c329695874e128ee6b776075282cc83db6f73efb5d10572562c` |
| `extra-small.lean` | `9bd411760b9ae421276b043fd7134f7cecbf3d67dcb4d510eb926035d4fa1543` |
| `extra2.run` | `5d171a8a815b31c8f955e91668720e2d34124d5abbe427d3fabb78832d741716` |
| `extra2.log` | `73c686aceb6e020a453a9b5d4715ff1ca26b479cfb134752e51bad16cb9b01ec` |
| `extra-axioms.log` | `5bb84673cacc49d7accee7cb894c40012b2a4eb6633cdc6585d997c0ee81a282` |
| `audit1.run` | `1c3d557844bffb79d4241a946757bd09d75b27f71e3df24e241bed53729d7262` |
| `audit1.time` | `85ae6ce1279491c5c54b473c87df373f53126b991a24b30e178e7de0e04d6072` |
| `audit1.log` | `41ce8336ded6615bbf295e0d68405ff079e2716a80ce77010e262d5f233ecd7c` |
| `check-axioms.py` | `2624398a616f3191c09df69daeac2bd2f5e11aabed17c59f6b765094ee472f7a` |
| `axioms.log` | `bd388ef561c3fc679305bb953aabe1f4ebd97f7a69f03e2ca9a00bd580d66375` |
| `plan.py` | `1db28d8dafe3f7137e0bc255c842c0df2543e921faefd38eff3846b3eaad0748` |
| `plan.tsv` | `997228f8044416a896d593b3e5cd2f0b8a226ddba806ccf97489e71594779726` |
| `check-plan.py` | `a8d2bd62049cb129c841dc6b786331bce24fc5a4f9fbc4f21b2e978c6c67a9a5` |
| `ordered.log` | `32d0867da5d8a964cb021bbad2da017a13eabbe3934bfb4143b240a84eab6f9f` |
| `kernel.run` | `30e8f3a6ffb926c611638bc86a483e66136dae64a4920de62c979d199b714249` |
| `kernel.log` | `ecec0a2e98f3b0442e4c119875c247b61db6aeb128562a2a9831474fa1ce9aeb` |
| `kernel.out` | `154434f70560d51e622ad32016e3b4ec3b41235f6e0f18f7cee30c8d118cb717` |
| `kernel.time` | `7819a1a760ffa06c6d9eb4e7fb3c6706901c57e75bcef917f818799421e7d360` |
| `replay-compare.log` | `5a5d6e4985c763bb81938fad0b87a5bb51658c9c3a79a3ecf69821e7ee91ae08` |
| `verify-results.py` | `000e8fd30aa75ee2150b9dfca6be1310cfe3e305d7b8fabf4a2be51b64c5ab64` |
| `verified.log` | `ae6da8cbf001129504633f66c0753112cd851a837be3b854257f4ba9eaccd1b8` |
| `regress.sh` | `1c23f952695af9add1aa859e23c0ae1e8c5026d855062151f12f62fff36c09d2` |
| `regressions.log` | `c281b820e9e59a5d251cc081d24dfa57d521c794f5cf686e10891b107e32ee21` |
| `global.log` | `b0ebb85466b090242ac34fad2be1ab7b1d56055c33ab9a975bf78ab1a802657c` |
| `guided.log` | `ecfc1a97a569c6e99a6603bf618f2b647df19076b2745077889d01f042ed65f6` |
| `leaf.log` | `fc84ed5926a4a95a465a5c1ed11c32150007ecb26081c340f7d933b30d3b1c38` |
| `repetition.log` | `0cfe05a56f17f2fbeaf670a8aede7069d86ddc9fb3dc5ef3107087aa1b7366ee` |
| `render.sh` | `0210b6bfa015f421d1e034fc7f3adfee1939de73e2c978228dcb8761741a08b5` |
| `render.log` | `6a594c6830e59d3aee60fe9aea5c641569368467411ecc3fe2b64e221e87e989` |
| `paper.log` | `59de396efceed867967e421cd43265f4603b144f62c7173b7a0785d39634be7e` |
| `fonts.log` | `3878e74124812847346b257d2a49701f110609f17a1091d74fad42db604bdafe` |
| `hashes.txt` | `06069b86e462e09db1d4db75bf3bf9d0b7c9575b2524a4da0b351c4e407d2bc0` |
| `checkpoint/ReplayLibrary.lean` | `5cc53d9b282b719f927945ec815fccd3b3e8502ef69a744d3e07f81227b0a28f` |
| `paper.tex` | `23e9d2e8ecbc1203da9ea37066aa4fd0f89cd617468e6020a1f5762427637723` |
| `paper.pdf` | `e86536f0322db2dd0052f770a9be2a50436645f805dc4981765f91a566090738` |

## Tranche 100

**PARTIAL.** The [leaf catalogue](lean/MathProofs/HasseJump/BagLeafCatalogue.lean) of [Lemma 16.5](preprints/hasse-jump-treewidth/paper.pdf#page=220) starts with a symmetric Boolean graph on numbered names, the leaf set $U$, its boundary $A$ and a width $k$. It generates pruned shapes and typical load words and decides each proposal. The [root theorem](lean/MathProofs/HasseJump/BagLeafComplete.lean) proves that the union of the answers is exactly the set of feasible root bags, assuming $A$ is a subset of $U$. With the whole graph as leaf, nonemptiness is equivalent to `TreewidthLE` at every boundary.

**First test.** The new proof uses a direct variant of the first leaf algorithm. Keep all leaf names and close the small tips under arbitrary joins to build [hidden branches](lean/MathProofs/HasseJump/BagLeafHidden.lean). Each attachment duplicates the actual bag and forbids a new boundary name in the attached branch. The same ternary bound applies to the hidden table, every attachment closure and every repetition closure. The [comparison](lean/MathProofs/HasseJump/BagLeafCompare.lean) reads exact loads from actual bags. [Shortening](lean/MathProofs/HasseJump/BagLeafSegment.lean) preserves the full set of rows, even before the final filter. The [shape budget](lean/MathProofs/HasseJump/BagLeafBudget.lean) and [normalization](lean/MathProofs/HasseJump/BagLeafNormalize.lean) remove the supplied-target hypothesis. See the [proof map](lean/docs/hasse-jump.md#tranche-100).

**Remaining work.** The decision and the sets of profiles and root bags are executable. The full realizing tree is an existence conclusion. Backtracking and composition through arbitrary guide operations still need formal implementations. The separate component implementation and the directional test have no complete Lean verification. The weighted prefix count still uses the wide family, and `counted_both` assumes prefix certificates. The full machine-time bounds and the unrestricted sharper simultaneous bound remain open.

### Tranche 100 checks

**Start and scope.** The reused worktree on nibbles was clean at `0c683a7e41c08869edc92167e1267c934a5e71ef` after fetching. The draft [PR #196](https://github.com/derekblair/math-proofs/pull/196) and `origin/research/hasse-jump-treewidth` matched. The three CI builds reported queued at the start. The evidence below is local. The Lean sources are unchanged since `33b470cd33`.

**Build.** The earlier verifier matched 1,353 unchanged source and object pairs. The four further records for calls, search, guide trees and recovery matched tranche 99. The old umbrella and full audit objects were excluded. A private directory on tmpfs held the new objects with read-only reuse of the remaining dependencies. Lean 4.35.0 compiled 33 dependencies, the 16 new modules, the umbrella and the full audit serially at `-M24576 -j1` with warnings as errors. The 12 GiB cgroup recorded a peak of 9,666,199,552 bytes through replay. It recorded 8,573 high events at the soft threshold, with zero maximum events, out-of-memory events or kills. All 51 successful build records match the source and object hashes. The 18 changed Lean files match the commit and contain no `sorry`, `admit`, `native_decide` or `sorryAx`.

The first import lookup needed the existing object paths made visible in the private directory. Early drafts needed a targeted simplification, an explicit binder, a case split under a dependent match, explicit arguments to monotonicity lemmas, the current conditional rewrite and a qualified finite-set lemma. Only successful builds of the final sources are counted here.

| Source | Record stem | Peak RSS (KiB) |
|---|---|---:|
| [BagLeafHidden.lean](lean/MathProofs/HasseJump/BagLeafHidden.lean) | `LeafHiddenSelectToForest` | 3,328,604 |
| [BagLeafMount.lean](lean/MathProofs/HasseJump/BagLeafMount.lean) | `LeafMountSelectToForest` | 3,325,532 |
| [BagLeafFixed.lean](lean/MathProofs/HasseJump/BagLeafFixed.lean) | `LeafFixedSelectToForest` | 3,332,560 |
| [BagLeafExpand.lean](lean/MathProofs/HasseJump/BagLeafExpand.lean) | `LeafExpandGuideFlow` | 3,329,608 |
| [BagLeafDecision.lean](lean/MathProofs/HasseJump/BagLeafDecision.lean) | `LeafDecisionSelectFromSchedule` | 3,333,368 |
| [BagLeafMove.lean](lean/MathProofs/HasseJump/BagLeafMove.lean) | `LeafMoveSelectForget` | 3,327,452 |
| [BagLeafCompare.lean](lean/MathProofs/HasseJump/BagLeafCompare.lean) | `LeafCompare2` | 3,336,864 |
| [BagLeafSegment.lean](lean/MathProofs/HasseJump/BagLeafSegment.lean) | `LeafSegment1` | 3,327,748 |
| [BagLeafWords.lean](lean/MathProofs/HasseJump/BagLeafWords.lean) | `LeafWords1` | 3,333,872 |
| [BagLeafShape.lean](lean/MathProofs/HasseJump/BagLeafShape.lean) | `LeafShape2` | 3,341,600 |
| [BagLeafBudget.lean](lean/MathProofs/HasseJump/BagLeafBudget.lean) | `LeafBudget2` | 3,337,288 |
| [BagLeafCatalogue.lean](lean/MathProofs/HasseJump/BagLeafCatalogue.lean) | `LeafCatalogue1` | 3,339,688 |
| [BagLeafPrune.lean](lean/MathProofs/HasseJump/BagLeafPrune.lean) | `LeafPrune1` | 3,334,316 |
| [BagLeafGroup.lean](lean/MathProofs/HasseJump/BagLeafGroup.lean) | `LeafGroup1` | 3,336,364 |
| [BagLeafNormalize.lean](lean/MathProofs/HasseJump/BagLeafNormalize.lean) | `LeafNormalize1` | 3,337,112 |
| [BagLeafComplete.lean](lean/MathProofs/HasseJump/BagLeafComplete.lean) | `LeafComplete1` | 3,333,012 |
| [HasseJump.lean](lean/MathProofs/HasseJump.lean) | `umbrella1` | 3,567,420 |
| [HasseJumpAudit.lean](lean/HasseJumpAudit.lean) | `audit1` | 4,215,544 |

**Axioms.** The focused run checked 138 paired queries. The full [audit](lean/HasseJumpAudit.lean) returned `modules=1346 declarations=29753 theorems=20917 axioms=#[propext, Classical.choice, Quot.sound]`. The new modules account for 420 declarations and 249 theorems. All 8,659 axiom reports matched the requests in order, with only subsets of `propext`, `Classical.choice` and `Quot.sound`. The source contains 7,639 name checks, 426 examples, 134 executable IO checks and one environment sweep. The new evaluations check typical words through maximum load two, a hidden edge under an empty retained bag, width and boundary failures, the empty graph and both roots with a singleton boundary.

**Kernel replay.** The prior driver replayed the plan over the imported external base at default trust, including the companion and three audit roots. All 3,337 project imports read from local sources preceded their importers in the plan. The final line is `summary ok modules=1408 constants=31631 theorems=22373 eligible=31426 replayed=31281 repeated=145 excluded=205 axioms=0`. The new modules contributed 420 constants with 408 replayed, 0 repeated and 12 excluded. Repeats are matching theorem entries and exclusions are unsafe or partial constants. Peak RSS was 8,171,900 KiB. The external base was not replayed from an empty environment.

**Static checks and finite replays.** The [offline preflight](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_audits.py) and [joint plan](research/reports/2026-11-29-hasse-jump-treewidth/check_jump_star.py) passed against companion #194 at `69bc78a14908875dd53dc451f8cad5d2f47aa4e8`. All 1,408 sources had balanced delimiters, no cycles or forbidden markers and 43 matching shared sources. The preflight also prints a historical failed-snapshot count. The fresh builds and ordered axiom check above establish the current status.

All 56 earlier regressions and [three new scripts](research/reports/2026-11-29-hasse-jump-treewidth/README.md#tranche-100-replays) passed with assertions enabled. The new comparisons covered 23,754 decisions with and without repetition, 1,334,520 whole-table equalities under shortening and 6,928,383 inclusions. The independent elimination oracle agreed on all 35,247 proposed root bags across 2,313 catalogues. Of those bags, 14,903 were feasible.

**Paper.** Two offline Tectonic builds gave byte-identical [227-page PDFs](preprints/hasse-jump-treewidth/paper.pdf), logs, text extractions and font reports. All 25 fonts are embedded and 4 lack Unicode maps. The diagnostic scan matched only the `infwarerr` package banner.

**Checkpoints.** Each reached both `research/hasse-jump-treewidth` and `lane/math-formalize100-196`. The PR remains a draft.

| Commit | Change |
|---|---|
| `cdabdb1987` | Build the free hidden-branch table over all leaf names (pending Lean check) |
| `9fd808a182` | Cross-check hidden closure against component completion and explicit elimination |
| `97f579692d` | Prove all hidden branches and arbitrary attachments on fixed leaf targets |
| `e2b54d1bc4` | Decide all leaf expansions and obtain a full decomposition from success |
| `f124361221` | Prove exact load comparison and invariance of every leaf row under shortening |
| `ef45843b90` | Enumerate typical load words and certify both directions of the shape table |
| `0c92680830` | Bound pruned shapes and build the leaf catalogue with no supplied targets |
| `ce473895f7` | Normalize every linked witness and recover exactly every feasible leaf root |
| `33b470cd33` | Integrate the sixteen leaf modules and check their public results and examples |
| `19d0580548` | Prove the direct leaf catalogue in the paper and test every small root against elimination |
| `4cb3465e35` | Map the leaf proofs and record the three independent comparisons |

**Local evidence.** Records on nibbles are in `/home/derekblair/projects/math/math-formalize100-196.R02sLeiG`. For each build stem, `.run` records the command and status, `.time` the resource use, `.log` the output and `.sha256` the source and object digests. The replay driver is in `/home/derekblair/projects/math/math-formalize97-196.JkMaE1Tk`. The plans retain verification-time paths. Temporary objects and rendering directories are removed after verification. The TeX and PDF are in the preprint directory.

| File | SHA-256 |
|---|---|
| `one.sh` | `c555160aba37640d955ad9b779a9cecf0549618acb81d56332b4378f2dfab689` |
| `build` | `23aa13c5d6ce2d1dcc55e886a70f15ef2a8235a99b4ccc00c4ea6d3bdadb2e57` |
| `serial` | `38506183105ba04d20cc841e661d2f470b50e9ba48f7a01500408744bff0063a` |
| `modules` | `8c9f79cf5f4079929fc6686cc6a1a71e6079a2b13a7a536963b69a67fea675c7` |
| `prior.log` | `0b923c640d91d538af8fd5af0adb4c045d13a5eaacee6a3fbf8e9c55b2b1457a` |
| `plan.py` | `c24cc83da705692a754f83e3aee6ddda62b3951d6de686099215b79d667d903d` |
| `plan.tsv` | `8996553e351f4658918270d56b998ac915547f72f3c3323d93cc48dd05d738ba` |
| `check-plan.py` | `18fe3b3eeb5f6de8ca09fef0b81b0c6e76579144e2af5518866fc8dda5e16bda` |
| `ordered.log` | `0db316e194358ccf97e0c4c1ff98d534e9db3d4766785d2a5e37af65fb50af7f` |
| `checklogs.py` | `747ef5e945f4385db7060ff4c7a8113f7f6edd75b320f86e5128e228bf51d3bc` |
| `build-table.log` | `94430896ffec4d956835fd958f8943efc030a055b3d07c5209621cd22890a651` |
| `check-source.py` | `b52a7cfd9f7f7d41b16775bf45015345f79738f3bc86dc0c71c25b7e1817c16e` |
| `source-check.log` | `52395430b4aa10adb5f14ab9722b99ba38ea77a52dec3f53e3ed474855d43311` |
| `extra.lean` | `4f675780f345dc0e29cedb5ad5e35d81ef2fe749c5aa71c1234577a56d5736c9` |
| `extra1.log` | `cf107c8f4f2e4b6d32ea168ce005317c569529b50df18c3415ed34fca02b7bc8` |
| `extra1.run` | `b580531c5f57bf61e7372ed273926ce1b110c1694efde4faeec12141d14ecf37` |
| `extra-axioms.log` | `ddee8adeca1370a0a424bc5b706f3abf9d81bb2c150f85ef316bd7e677d2cb63` |
| `audit1.run` | `2bdea7b3e2709e0f7589ae2fbdaacd5fbc968d3fd4b4b025364d5980fd958855` |
| `audit1.time` | `0489cb802d6e1669142d71bd237d156aa05553516293e7d1233b2d6f27489905` |
| `audit1.log` | `52ca3dca87fde9c64783a3ffd906c9d92bedbdac72fced2e965cf332c4c9a653` |
| `check-axioms.py` | `2d8fb4b448e5f67fa14bb11cc7278ab5f62e332cef8b456b087c21eae7c7551b` |
| `axioms.log` | `7338e6d04d35943207f160e52f5a46d5f41f4980e45bba6f9ea0a98e72d4e1fb` |
| `kernel.run` | `b27e7c813e7f969605a73265dd2b6fa046424e8fdd147f725d5f420d6293959b` |
| `kernel.log` | `5f1dd40d86772a0c3e5af22995dac1054e7b9a081a807e1bbd1cb9d157e0cfc3` |
| `kernel.out` | `90c8e1cbcb798d0fc8f2fbb8594aac958790e3a36e03e95c18c182a109774d5c` |
| `kernel.time` | `df4b5e2613fd97cb1f6c54aa2f31190abe601a8892e4dc4fa462103eace7eec4` |
| `cgroup.log` | `7c0614805c0aa8c651450e719fc8a5c414a7b011dc110da70557f7d4cbb4cb1e` |
| `preflight.log` | `21e155bf6d1b523192bd3c92ed98a547d5ae032840e7bfd909d323ea5760d5e2` |
| `star.log` | `c340d8523e3760dd282f6eeca65babc4ae1de30a0106c293c5450e9151b12aa1` |
| `regress.sh` | `47179ca01f14fe168d25103d1863fc10296a3fd322a09b59671b319e024ddc8c` |
| `regressions.log` | `e647783a1bb6675cd6f6267e37fc831071e5f86a2f4fb26a521f9551f65e6db9` |
| `hidden.log` | `9781eb0e456205d77de43b3af6d015f51d80d27e511bfe3b919d60ea736278fd` |
| `segment.log` | `5ad0917c49a66e7e9804e6d69675e7b6b1ad11e57e1d03e36212e6d76c28c1a3` |
| `catalogue.log` | `b35aafbb77b4aeb9f1485cac0ece4bf4a1d0ea9686467554bc13090da7f80557` |
| `verify-results.py` | `076c5cad62aa915dd06bc3474ba1b2fa2affc334dc703b7156bb6e37d08da97c` |
| `verified.log` | `43dfe8d267fd743b95a2e7ce8d58b2df7844a132f763edf3ce86c1f4eb64a36a` |
| `render.sh` | `f808b75fe5cecca45655d146dd51523a6916ebc7287a1a2d6870916fe36ae835` |
| `render.log` | `64c541d71f9cd0aabe200546dfa6795430a00dd118219c66f940635487c26e29` |
| `paper.log` | `97533d62fea5205ca84b115f70220391016077fd1da2cd95921afb6f477f0d18` |
| `fonts.log` | `512b45a3de1baa0a966bb9452a80b5ef19f37d01db022e7591fa89449bb57bf2` |
| `hashes.txt` | `5e05bba637d9405d94d48a07b50bc3286dcf238f145fd41040259d6bdfc7259d` |
| `pages.log` | `2b2eb529eb8626aa21fcf11ecc82537d54cc2bcf0de45701dbebbad4f43c5ec4` |
| `checkpoint/ReplayLibrary.lean` | `5cc53d9b282b719f927945ec815fccd3b3e8502ef69a744d3e07f81227b0a28f` |
| `paper.tex` | `400c2dc4c5dc75a4b254bcb8d15bc85c76ab8cacb3fe73e737b6371316cc62c9` |
| `paper.pdf` | `fedaa89ca4ce19ccd04c0931e6d7754a3e10ad11ce08f1b3679f441245495096` |
