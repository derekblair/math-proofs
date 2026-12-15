# Erdős #151 at H = 13

[Ten-page paper](paper.pdf) · [Manuscript](paper.md) · [Lean](../../lean/MathProofs/Erdos151/Main.lean) · [Proof map](../../lean/docs/erdos151-h13.md) · [Verification](../../VERIFY-179.md)

**Conditional reduction.** For a K₄-free graph of order n ≥ 63 with H(n) = 13 the target is a clique transversal of size at most n − 13. At every order in the range, the proof reduces the target to the two local Ramsey bounds R(3,8) ≤ 28 and R(3,10) ≤ 41. No particular numerical value of H(63) or H(64) is assumed as a known fact.

The original dossier treats [63](../../research/erdos151-order63-complete/README.md), [64](../../research/erdos151-order64-complete/ORDER64.md) and [65 onward](../../research/erdos151-corrected-finite-band/through65/PROOF.md) separately. The formal reduction uses a wheel matching to exclude cubic cores and counts incidences directly in the mixed case. The [independent finite checks](checks/README.md) reconstruct mixed links, rooted Wagner neighborhoods and coloring witnesses. The formal proof does not consume these outputs.

## Paper reproduction

Copy only `paper.md` and `render.py` into an empty directory. Run `python3 -IB render.py` there. The renderer uses Pycairo with Cairo 1.18.0, DejaVu Serif, Fira Sans and Fira Mono. It fixes both timestamps and reads no research files. The paired-link figure is drawn from the eight adjacency masks checked by `checks/mixed_links.py`. Font versions and renderer versions can affect PDF bytes. Two separate clean builds on nibbles produced the [recorded hash](../../VERIFY-179.md#paper).
