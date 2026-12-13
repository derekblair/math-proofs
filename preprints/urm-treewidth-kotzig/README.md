# Uniquely Restricted Matching on Bounded Treewidth: Optimization, Exact Counting, and Bipartite DFVS Reduction (PR #145)

This preprint documents the complete, unconditional Lean 4 formalization of pull request
`#145` (`research/reports/2026-11-29-urm-treewidth/`), comprising 14 submodules plus
umbrella under [`lean/MathProofs/URMTreewidth/`](../../lean/MathProofs/URMTreewidth/)
(15 files, 14,789 lines, Lean 4.35.0 + Mathlib `56a005855`, zero `sorry`, zero
`native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Kotzig's bridge theorem, rank certificates, and sparse forest bounds**
   (`Kotzig`, `Certificate`, `Boundary`, `Forest`, `Glue`, `State`):
   `URMTreewidth.kotzig_bridge`, `URMTreewidth.exists_rankCert_iff_isUniquelyRestricted`,
   `URMTreewidth.card_mmTable_le`, and `URMTreewidth.card_bagState_le`
   (`<= 2^{((|B|+1)(6 log_2(|B|+1) + 15))}`).
2. **Weighted and unweighted treewidth optimizer** (`NiceTD`, `Realize`, `DP`):
   computable deterministic dynamic program `URMTreewidth.urmOptimizer` with
   `URMTreewidth.urmOptimizer_eq_maxWeightURM`, `URMTreewidth.urmOptimizer_eq_maxCardURM`,
   and explicit transition-work bound `URMTreewidth.dpWork_le`
   (`dpWork td <= td.nodeCount * 2^{((t+2)(18 log_2(t+2) + 72))}`).
3. **Companion exact signed treewidth counting DP** (`Counting`, `CountDP`):
   computable signed integer treewidth dynamic programs `URMTreewidth.urmCounter`,
   `URMTreewidth.urmSpectrum`, and `URMTreewidth.urmMaxCount` over the exact same
   canonical bag state space and `2^{O(t log(t+1))} * |T|` transition structure,
   proved unconditionally exact via `URMTreewidth.signedPeel_urm_indicator`,
   `URMTreewidth.signed_sum_jointOrder2_pinned`, `URMTreewidth.sum_ordWitness_eq_derivSign`,
   and the root bijection `URMTreewidth.rootToPeeling`
   (`URMTreewidth.urmCounter_eq_card_urm`, `URMTreewidth.urmSpectrum_eq_card_urm_size`,
   `URMTreewidth.urmMaxCount_eq_card_max_urm`).
4. **Bipartite DFVS-to-URM treewidth-preserving reduction** (`Reduction`):
   for every finite loopless digraph `D`, `URMTreewidth.gadgetGraph D` is bipartite with
   `2|V| + 2|A|` vertices (`URMTreewidth.gadgetGraph_bipartite`, `URMTreewidth.card_gadgetVert`),
   satisfies exact optimality transfer `maxCardURM (gadgetGraph D) = |A| + maxInducedDAG D`
   and `maxCardURM (gadgetGraph D) + dfvs D = |A| + |V|`
   (`URMTreewidth.maxCardURM_gadgetGraph_eq`, `URMTreewidth.maxCardURM_gadgetGraph_add_dfvs`),
   and lifts any width-`t` tree decomposition of `D.underlying` to an explicit tree
   decomposition `URMTreewidth.liftedTreeDecomp` of width `<= max (2t + 1) 2`
   (`URMTreewidth.liftedTreeDecomp_width_le`).

## Files and PDF status

- `paper.tex` — pure-ASCII LaTeX manuscript claiming strictly what the 15 Lean files
  prove (100% of `\lean{...}` declarations verified against fresh Lean 4.35.0 `.olean`
  constant dumps).
- `paper.pdf` — **pending compilation on a TeX-equipped host**. The verification machine
  (`dominic`) has only plain TeX (`texlive-base` / `texlive-binaries`: `pdftex`, `luatex`,
  `xetex`) and lacks LaTeX (`pdflatex`, `xelatex`, `lualatex`, `article.cls`, `amsmath.sty`)
  and `tectonic`; fleet standing rules prohibit fresh software installations without
  explicit owner permission. Build `paper.pdf` on any LaTeX or Tectonic host with:
  ```sh
  pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
  ```
- Verification receipt: [`../../VERIFY-145.md`](../../VERIFY-145.md).
- Lean family documentation: [`../../lean/docs/urm-treewidth-kotzig.md`](../../lean/docs/urm-treewidth-kotzig.md).
- Preserved original research dossier: [`../../research/reports/2026-11-29-urm-treewidth/`](../../research/reports/2026-11-29-urm-treewidth/).
