# Dyadic cycles in Schreier dipoles

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean proof map](../../lean/docs/schreier-dipoles.md) · [Verification](../../VERIFY-155.md) · [Original theorem](../../research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/THEOREM-METABELIAN-SCHREIER.md)

**Theorem.** Let $G=\langle x,y\rangle$ have abelian derived subgroup and let $H$ have finite index in $G$. Join each vertex $Hg$ on the left to $Hg,Hgx,Hgy$ on the right. If the three neighbors are distinct at every left vertex, this bipartite graph contains a simple cycle of length $2^k$ for some $k\ge2$.

[Main.lean](../../lean/MathProofs/SchreierDipole/Main.lean) proves `SchreierDipole.headline` and its direct application `dyadic_of_metabelian`. These theorems allow infinite ambient groups and arbitrary finite-index stabilizers. The proof first passes to the finite permutation image. It lifts through normal 2-subgroups, inducts on shore size and checks a short list of families using affine coordinates. The order-two argument in Appendix F uses 31 walks to avoid a split by displacement-image size.

The local result in Section 9 needs only fourteen exclusions on the marked abelian quotient and gives a 16- or 32-cycle even at infinite index. Lifting and expansion in the general proof can increase the cycle length.

## Supplementary checks

The [one-point supplement](one-point.md) gives a related calculation with fields. Appendix C and the Lean proof work directly with finite abelian quotient groups.

The [strip supplement](strips.md) describes an independent verifier for [slope zero](slope-zero.json), [slope two](slope-two.json) and [two rows](two-rows.json). The same words and branch structure are implemented with explicit integer witnesses in Lean. The JSON and the supplementary programs are unnecessary for compilation.

## Rebuild the paper

Run `pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex` in this directory. The source uses plain pdfTeX and Computer Modern. The large certificate tables reside in the Lean modules. No external data or scripts are needed.
