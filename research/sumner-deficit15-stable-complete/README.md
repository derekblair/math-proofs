# Stable Sumner leaf-parent threshold n−15

[Proof](PROOF.md) and [pinned dependencies](DEPENDENCIES.md). This package covers all 1,051,052,640 qualifying classes at each n≥29, modulo oriented isomorphism and reversal, in tournaments on 2n−3 vertices. It does not establish order 28, unrestricted Sumner, priority, or an end-to-end Lean proof.

Run `python3 check.py --fresh` to reconstruct the archived sources, regenerate both native atlases and run all 126,726 adaptive cases, then compare the reference and pruned verifier on 1,000 cases. Without `--fresh` the native atlases are taken from the sealed archive. Requires Python 3, C++20, Node.js and GNU shell utilities. Set `JOBS=1` to use one adaptive worker.
