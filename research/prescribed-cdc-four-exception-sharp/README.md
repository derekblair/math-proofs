# Four exceptional marks: exact terminal census and literal obstruction
The specific question is the four-mark attached-tree quotient model. A trivalent tree has leaves labeled by four marks. Identify leaves of each common mark; no remaining edge is identified. The cut promise requires separating-mark cuts to have size at least four, except cuts separating one designated exceptional mark, which must have size at least three. An allowed exception also applies to its complementary shore.

The exhaustive relative scan of the existing 2,871 canonical exact nonfull states returns 0,0,0,0,176 by the number of distinct exceptional marks actually charged. It iterates triangular pairs of representative states and deduplicates the second state's 24 relabelings as full flux-and-cut states. Counts are for that census convention, not for unlabeled literal trees or graphs. Thus adding a third exceptional mark does not introduce a terminal bad pair, conditional on the existing exact table coverage. Four exceptions do, and this is not merely an artifact of cut overapproximation. Dijkstra-style positive sum-of-child-leaf costs recovers minimum leaf witnesses in the table. Canonicalization is accounted for in each predecessor, including the seed; full discarded states cannot contribute to a nonfull parent.

A=((((0,3),1),((1,3),0)),3), B=(((1,2),(0,2)),2). Join their roots. Every mark occurs three times. The raw quotient is the listed 14-vertex simple, connected, triangle-free cubic graph. It has no proper 3-edge-coloring, hence no nowhere-zero 4-flow by the standard cubic equivalence (three nonzero colors of F₂²). Exact separating-mark cut minima, in mask order, are 0,3,3,5,3,4,4,3,3,4,4,3,5,3,3,0. Python obtains these numbers directly from all 2^14 vertex subsets, independently of the preserved state trace; it independently rejects colorability by exact full-search on graph edges. The unique non-star 3-cut up to complementation has shore {2,10,11,12,13} and carries only mark 2. This is not a counterexample under cyclic 4-edge connectivity or to an unrestricted cycle-double-cover statement. The ordinary Lean declarations verify attached-tree noncolorability and all 16 exact minimum cut values without native_decide or compiler-specific axioms. Graph-level Lean proof refers to the literal 21 edge indices and star constraints.

Replay from the current directory with g++ C++20 and Python3, and optionally lean 4.27 or LEAN_BIN and LEANC_BIN pointing to its tools. The 16-digit exact table comes from the prior four-mark certificate; this replay does not re-prove its global coverage or provide a kernel certificate for the 176 census.

The optional FourTableLiteral.lean replays the entire terminal no-bad-pair statement for at most three exceptions in Lean, checking both state orders and all 24 permutations (not counting duplicate classes). The native proof uses Lean.ofReduceBool and Lean.trustCompiler; the generic proof of the predicate and permutation list coverage is ordinary. It consumes the untrusted fixed 2,871 rows, not a proof of their closure or the graph-level reduction. No C++ result is used as the decision bit. The exported library is built solely from Lean's own generated checker source. The literal graph witness and its exact cut values remain compiler-independent ordinary kernel proofs.

The literal counterexample has minimum possible order in the
attached-tree model. Each of four mark cuts needs at least three
incident leaves, so the tree must have at least twelve leaves
and ten unmarked internal vertices. After identification the
quotient therefore has at least fourteen vertices, as attained
by the checked example.

From the repository root, run:

    lake env bash research/prescribed-cdc-four-exception-sharp/replay.sh

The repository shell assembles the prior four-mark input shards
rather than storing an additional copy.
