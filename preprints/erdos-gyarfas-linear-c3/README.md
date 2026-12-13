# A Sharp Dyadic Cycle Bound for All Linear C3 Lifts of K3,3 and Q3

Formalized preprint accompanying PR #144 (`MathProofs.ErdosGyarfas.LinearC3` and `MathProofs.ErdosGyarfas.TerminalResidues`).

## Files

- [`paper.tex`](paper.tex): pure-ASCII LaTeX source matching all verified Lean 4 theorems in [`lean/MathProofs/ErdosGyarfas/LinearC3/Main.lean`](../../lean/MathProofs/ErdosGyarfas/LinearC3/Main.lean) and [`lean/MathProofs/ErdosGyarfas/TerminalResidues.lean`](../../lean/MathProofs/ErdosGyarfas/TerminalResidues.lean).
- `paper.pdf`: pending compilation on a TeX-equipped host (the verification host `dominic` has only plain `texlive-base`/`texlive-binaries` without `pdflatex`, `xelatex`, `lualatex`, `tectonic`, `latexmk`, or `article.cls`).

## Build

On any host with `pdflatex` or `tectonic`:

```bash
pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
# or:
tectonic paper.tex
```

## BibTeX

```bibtex
@misc{blair2026linearc3,
  author = {Derek Blair},
  title  = {A Sharp Dyadic Cycle Bound for All Linear $C_3$ Lifts of $K_{3,3}$ and $Q_3$},
  year   = {2026},
  month  = dec,
  note   = {Lean 4 formally verified preprint, \url{https://github.com/derekblair/math-proofs}}
}
```
