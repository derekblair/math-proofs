# Erdős #151 at H = 13

[Four-page paper](paper.pdf) · [Manuscript](paper.md) · [Lean](../../lean/MathProofs/Erdos151/Main.lean) · [Proof map](../../lean/docs/erdos151-h13.md) · [Verification](../../VERIFY-179.md)

**Conditional reduction.** The proposed bound is a transversal of size at most n − 13 for K₄-free graphs of order n ≥ 63 with H(n) = 13. The paper explains which steps follow in Lean and which still depend on the written argument. It makes no claim about the actual value of H at any specified order.

The dossier treats [63](../../research/erdos151-order63-complete/README.md), [64](../../research/erdos151-order64-complete/ORDER64.md) and [65 onward](../../research/erdos151-corrected-finite-band/through65/PROOF.md) separately. The [finite checks](checks/README.md) reconstruct the small mixed links, rooted Wagner neighborhoods and coloring witnesses independently. These checks do not certify the remaining Lean hypotheses.

## Paper reproduction

Copy only `paper.md` and `render.py` into an empty directory. Run `python3 -IB render.py` there. The renderer uses Pycairo with Cairo 1.18.0, DejaVu Serif, Fira Sans and Fira Mono. It fixes both timestamps and reads no research files. The paired-link figure is drawn from the eight adjacency masks checked by `checks/mixed_links.py`. Font versions and renderer versions can affect PDF bytes. Two separate clean builds on nibbles produced the [recorded hash](../../VERIFY-179.md#paper).
