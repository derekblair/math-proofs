# Kernel-checked Lean components for the three-port arguments

These are reusable proof components, not an end-to-end graph proof. They were verified under official Lean 4.34.1, Release commit 5045d0056413266e57c625dcd7c365b10e377c52. All imports are from Std. The checked declaration ancestries use only propext, Classical.choice and Quot.sound as listed; no sorryAx, native decision axiom, or external solver is used.

- The binary-triple lemma derives two constant coordinates from pairwise Hamming distance at most one, the arithmetic gives plus-side bounds 35 and 33 under the ball-size and exterior-count premises, and the separator arithmetic gives 224 under the odd-arm and fixed-shore premises.
- The exterior counting lemma derives at least four exterior points from the stated distinct-line and disjoint-set incidences. The finite two-by-two code gives at most four full lines. A separate integer budget contradiction is conditional on the stated bounded-defect data.
- The pure-minus arithmetic derives the order-69 core size, enumerates its seven degree profiles, proves every positive margin, and gives the final contradiction under the stated graph-derived port-star, square-mass and Jensen hypotheses.

Replay: run the exact official version with `lean --stdin < <file>.lean` for each source. Compare the axiom lines to the corresponding log, check the status is zero, and verify the source manifest. The files do not formalize the actual graph BFS/cycle geometry, or the external exact reachability and graph search. The finite arm results and the general conjecture are not Lean-verified end to end.
