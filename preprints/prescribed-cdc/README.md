# Five prescribed circuits with a spanning-tree complement

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof map](../../lean/docs/prescribed-cdc.md) · [Verification](../../VERIFY-186.md) · [Register replay](../../research/prescribed-cdc-register/) · [Original argument](../../research/prescribed-cdc-robust-five/PROOF.md)

Suppose deleting the edges of five vertex-disjoint circuits from a cyclically four-edge-connected cubic graph leaves a spanning tree. Can those circuits form one layer of a five-cycle double cover? The paper reduces the question to a finite calculation on a 16 by 16 grid, then constructs the five layers from a flow on the contraction.

**[CONDITIONAL]** Lean proves the reduction for arbitrary finite simple graphs, with the precise hypotheses of Theorem 1. **[COMPUTED]** An independent C++ replay verifies the candidate register. Appendix A describes how Lean reduces `MarkedTreeCut.FivePalette.Register.accepted = true` to a smaller check. The sufficient equality `MarkedTreeCut.FivePalette.Register.residual = true` remains open.

## Reproduction

The source uses Latin Modern. For this edition the two builds used Tectonic 0.17.0 with cached resources, from separate empty output directories containing only the source.

```sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
```
