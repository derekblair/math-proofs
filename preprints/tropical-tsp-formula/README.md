# Exact min-plus formula complexity of directed TSP

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/tropical-tsp-formula.md) · [Verification](../../VERIFY-180.md) · [Original note](../../research/reports/2026-11-29-tropical-tsp-formula/tropical-tsp-formula.md)

A directed tour on $d$ vertices and a fixed-endpoint directed Hamiltonian path on $d+1$ vertices have the same optimal number $H(d)$ of variable occurrences in a binary min-plus tree. The paper gives a matching construction, a lower bound using three weight levels, the exact optimum for nonnegative prices and the growth rate $4^d 2^{(\log_2 d)^2/4+O(\log d)}$. Sharing a computed value between different parents is outside the model.

## Reproduction

The self-contained source uses Latin Modern. With Tectonic 0.17.0 and the cached bundle used for this edition, run the following in this directory.

```sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
```

## Citation

```bibtex
@misc{tropicalTSPFormula2026,
  title = {Exact min-plus formula complexity of directed {TSP}},
  year = {2026},
  month = dec,
  note = {Preprint with Lean proofs, 15 December 2026},
  url = {https://github.com/derekblair/math-proofs/tree/research/tropical-tsp-formula/preprints/tropical-tsp-formula}
}
```
