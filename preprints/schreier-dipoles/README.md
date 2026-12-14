# Dyadic cycles in Schreier dipoles

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean proof map](../../lean/docs/schreier-dipoles.md) · [Verification](../../VERIFY-155.md) · [Original theorem](../../research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/THEOREM-METABELIAN-SCHREIER.md)

**Partial formalization of PR #155.** The marks $1,x,y$ join the left and right copies of $H\backslash G$ by right multiplication. Properness means that they give three different neighbors at every left vertex. The question asks for a simple cycle of length $2^k$, $k\ge 2$, for every such action of a two-generated metabelian group at finite index.

The paper proves an unconditional local bound of 16 or 32 under fourteen explicit exclusions on the abelian marking. It also proves a bound of 4, 8 or 16 for actions factoring through an abelian group, a lifting theorem through normal 2-subgroups and a reduction of the full question to a restricted family of finite groups. The restriction and the equivalence are in [Main.lean](../../lean/MathProofs/SchreierDipole/Main.lean). The restricted assertion itself remains unproved in Lean.

The [one-point supplement](one-point.md) gives a separate computational proof for an odd derived group acting transitively. It uses two of the research dossier's words and three possible starting values in each scalar coordinate. It is independent of the paper's Lean results.

The [strip supplement](strips.md) gives the common verifier for Appendices A and B and three integer certificates for [slope zero](slope-zero.json), [slope two](slope-two.json) and [two rows](two-rows.json). These give a length bound of 32 for all three remaining long models over arbitrary abelian fibers. They also cover the order-five and order-six markings. These calculations are outside Lean.

## Rebuild the paper

Run `pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex` in this directory. The source uses plain pdfTeX and Computer Modern. All word lists and proofs are in the source. No external data or scripts are needed.
