# Projective-plane ten-bare extension

[The proof](PROJECTIVE.md) handles all polyhedral cubic projective-plane maps with at most ten bare vertices after the prescribed two triangle contractions. It forces a simple cycle of length 4, 8, 16 or 32 without assuming a bound on original order, face degree or edge-width. This is not a Lean proof or the unrestricted Erdős–Gyárfás conjecture.

Run `python3 check.py` from a repository checkout containing the sibling cross-color basis. To use a standalone copy, pass the path to the [exact pinned basis](https://github.com/derekblair/math-proofs/tree/61a8a30dcee162e729dd56297ef9c33aef1e05e6/research/eg-crossing-hall-dual-cut) as the command's sole argument. The wrapper checks the base source file hashes, decompresses the byte-pinned certificate, and compares the exact verifier log.
