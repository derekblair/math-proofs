# Exact all-vertex traces with ambiguous recoverable multi-edits

Reconstructing a unique transitive base is unnecessary. The proof
enumerates pure insertion-only or deletion-only degree completions,
then uses exact sparse probes at outputs on which candidate predictions
disagree. It is near-linear for fixed edit count and can remain
subquadratic for growing edit counts under the stated model.

Run `python3 -I -B replay.py` to cross-check 81 adjacency-only inputs
including exact fallback probes on ambiguous restorations. The Lean
module independently verifies that exact probes preserve a true
candidate, every actual split strictly reduces the candidate count,
and a unanimous surviving prediction is exact. It does not formalize
the graph generator, runtime, radix trie or low-rank arithmetic.
