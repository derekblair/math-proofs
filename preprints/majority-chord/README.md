# Balance and adjacent pairs in a strict majority order

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/majority-chord.md) · [Verification](../../VERIFY-184.md) · [Original note](../../research/reports/2026-11-29-majority-chord/balance-critical-chord.md)

For a finite poset whose pairwise majorities give a strict total order, how much balance is lost by considering only consecutive pairs? At width at most two the loss is zero. With nine labels the best pair can score $282/566$ while the best consecutive pair scores $280/566$. The paper gives the swap inequality behind the positive result, a second obstruction at width three and a one-third guarantee for an autonomous triple at width at most three. The general consecutive one-third problem remains open here.

## Reproduction

The self-contained source uses Latin Modern. In this directory, with Tectonic 0.17.0 and the cached TeX resources used for this edition, run

```sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
```

## Citation

```bibtex
@misc{majorityChord2026,
  title = {Balance and adjacent pairs in a strict majority order},
  year = {2026},
  month = dec,
  note = {Preprint with Lean proofs, 15 December 2026},
  url = {https://github.com/derekblair/math-proofs/tree/research/poset-majority-chord/preprints/majority-chord}
}
```
