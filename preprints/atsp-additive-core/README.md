# Polynomial-space directed TSP with a structured core

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/atsp-additive-core.md) · [Verification record](../../VERIFY-181.md) · [Original reports](../../research/reports/2026-11-29-additive-core-tsp/README.md)

The input has signed binary weights, arbitrary outside and crossing arcs, and a supplied min-plus factorization on the core. The paper presents an exact optimization argument using port links, assignments and a path-cover recursion. It also describes the bounded-depth overlay variant and when a hidden core can be recovered.

**Formal status is partial.** Lean proves exact optimum costs for every core size, including a fallback for small cores. It also checks the five bounds on call counts. For fixed layouts it bounds Boolean operations and live bits for global-factor recognition and signed matching. The path recursion has a separate resource proof that assumes a budget for mask operations. The full bit-time and polynomial-space analysis, the separate coloring algorithm and the specialized typed variants remain open in Lean.

## Reproduction

Use Tectonic 0.17.0 and the cached bundle with Latin Modern. Run the following in this directory.

```sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
```

## Citation

```bibtex
@misc{atspAdditiveCore2026,
  title = {Polynomial-space directed {TSP} with a structured core},
  year = {2026},
  month = dec,
  note = {Preprint with partial Lean formalization, 15 December 2026},
  url = {https://github.com/derekblair/math-proofs/tree/research/atsp-additive-core/preprints/atsp-additive-core}
}
```
