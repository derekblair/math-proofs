# Hamilton-Cycle Switching, Small-Cut Parity, and Weak-Domination Obstructions Around Sheehan's Conjecture (PR #149)

This preprint documents the Lean 4 formalization of pull request `#149`
(`research/reports/2026-11-29-sheehan-three-cut/`), comprising 9 submodules plus
umbrella under [`lean/MathProofs/Sheehan/`](../../lean/MathProofs/Sheehan/)
(10 files, 14,756 lines) together with the 2 preserved pre-existing PR #149 finite
certificate modules under [`lean/Mathproofs/Combinatorics/`](../../lean/Mathproofs/Combinatorics/)
(`SheehanOddGuardModule.lean`, `SheehanBothFixedMatchings.lean`, 116 lines) —
**12 scoped files, 14,872 lines total**, Lean 4.35.0 + Mathlib `56a005855`,
all 2,243 declarations verified to depend only on standard axioms `propext`,
`Classical.choice`, and `Quot.sound`, zero `sorry`, zero `native_decide`:

1. **Berman's Theorem 5 & Thomason's 1978 4-regular multigraph parities**
   (`Multigraph`, `Thomason`): `Sheehan.Multigraph.berman_even_spanningTree_decomps`,
   `Sheehan.Multigraph.thomason_even_diff_ordered`, `Sheehan.Multigraph.thomason_even_diff`,
   `Sheehan.Multigraph.thomason_even_vertexSplit`, `Sheehan.Multigraph.thomason_even_total`,
   `Sheehan.Multigraph.thomason_even_same`, and `Sheehan.thomason_fourRegular_parity_headline`.
2. **Unconditional six-cut two-cycle dichotomy** (`PortCut`, `SixCut`):
   `Sheehan.SixCutTable.all_128_support_eq_12`, `Sheehan.SixCutTable.any_ref_support_card_ge_twelve`,
   `Sheehan.sixCut_odd_A_implies_path_support`, `Sheehan.sixCut_twoCycle_second_hamilton`
   (either a second all-6 Hamilton cycle or at least 9 distinct 2-cut Hamilton cycles,
   allowing coincident cut ports), `Sheehan.sixCut_twoCycle_exists_second`, and
   `Sheehan.sixCut_twoCycle_headline`.
3. **Unconditional four-cut marked-edge switching** (`FourCutSwitching`):
   `Sheehan.FourCut.singleMark_parity_eq`, `Sheehan.FourCut.doubleMark_parity_eq`,
   `Sheehan.FourCut.fourCut_markFreeSide_second_hamilton`,
   `Sheehan.FourCut.fourCut_one_one_cut_second_hamilton` (bundled in
   `Sheehan.fourCut_unconditional_headline`),
   `Sheehan.FourCut.fourCut_aligned_two_one_second_hamilton`, and
   `Sheehan.FourCut.fourCut_repeated_ports_two_one_second_hamilton` (arbitrary arm sizes,
   coincident ports allowed).
4. **Unconditional eight-cut alternating-rectangle switching & odd-shore family**
   (`EightCutRectangles`): `Sheehan.EightCutRectangles.single_switch_iff`,
   `Sheehan.EightCutRectangles.signed_cycle_second_hamilton`,
   `Sheehan.EightCutRectangles.opposite_sign_pair_second_hamilton`,
   `Sheehan.EightCutRectangles.double_switch_interlacing_second_hamilton`,
   `Sheehan.EightCutRectangles.same_pair_order_correlation_second_hamilton`,
   `Sheehan.EightCutRectangles.complete_six_pairs_second_hamilton`,
   `Sheehan.EightCutRectangles.disjoint_pool_switch_iff` (bundled in
   `Sheehan.eightCut_rectangles_pool_headline`), and the explicit `2k + 15` odd-shore family
   `Sheehan.EightCutRectangles.oddShore_realization_second_hamilton`.
5. **Eight-cut graph-to-parity reduction & conditional support bridge** (`EightCutParity`):
   unconditional split-parity laws (`Sheehan.EightCutParity.eightCut_split_parity_pair`,
   `Sheehan.EightCutParity.eightCut_split_parity_sum_s`), 2- and 4-crossing splicing,
   unconditional `Sheehan.EightCutParity.eightCut_to_parity_model`, and conditional
   `Sheehan.EightCutParity.eightCut_support_second_hamilton_of_unsat` modulo
   `IsEmpty Sheehan.EightCutParity.EightCutParityModel` (bundled in
   `Sheehan.eightCut_parity_reduction_headline`).
6. **Unconditional exponential weak-domination obstructions** (`WeakDomination`):
   `Sheehan.WeakDomination.port_packing_no_weak_dom`, kernel-checked 8-vertex block and
   7 distinct covers, and `Sheehan.WeakDomination.exists_exp_weak_dom_obstructions`
   (`Sheehan.weakDomination_exponential_headline`: `7^k` distinct Hamilton cycles of a
   `40k`-vertex simple 4-regular graph all failing `IsWeakBlueDomSet`).
7. **Preserved pre-existing finite certificates**: `SheehanOddGuardModule.no_nonempty_local_guard`
   and `SheehanBothFixedMatchings.fixed_matchings_certificate` / `alternate_certificate`.

## Honest verification scope (`PARTIAL`)

The overall PR `#149` verification verdict is **PARTIAL**: the external 737,806-step CaDiCaL
LRAT refutation of `IsEmpty Sheehan.EightCutParity.EightCutParityModel` (`sheehan-eight-support.md`),
the 4,521,361-orbit short-side census for shore length `n <= 12` (`sheehan-eight-short-side.md`),
4-vertex-connectivity checks for `weakObsGraph` and the 22-vertex fixture, and secondary
exploratory dossier notes remain outside Lean 4. Sheehan's conjecture itself remains open.

## Files and PDF status

- `paper.tex` — pure-ASCII LaTeX manuscript (626 lines, 35,858 bytes, sha256
  `ce8964d87fc692f30578a1fdd013ea2cc57c081cadbda8a64855414980f5f552`), claiming strictly what
  Lean proves (154/154 `\lean{...}` references, 120 unique declarations, 0 missing).
- `paper.pdf` — freshly compiled 2026-12-13 via 3-pass `pdflatex` in
  `alexgshaw/overfull-hbox:20251031` (**9 pages**, 0 warnings, 0 overfull hboxes, 100%
  embedded Type 1 fonts verified by `pdffonts`, sha256
  `efe0e4191f50fae1a365ffaa4659abfdc2783b86b7f36452eb3c7230c5aad226`).
  Rebuild on any LaTeX host with:
  ```sh
  pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
  ```
- Verification receipt: [`../../VERIFY-149.md`](../../VERIFY-149.md).
- Lean family documentation: [`../../lean/docs/sheehan-hamilton-switching-cuts.md`](../../lean/docs/sheehan-hamilton-switching-cuts.md).
- Preserved original research dossier: [`../../research/reports/2026-11-29-sheehan-three-cut/`](../../research/reports/2026-11-29-sheehan-three-cut/).

## Citation

```bibtex
@misc{mathproofs2026sheehan,
  title  = {Hamilton-Cycle Switching, Small-Cut Parity, and Weak-Domination Obstructions Around Sheehan's Conjecture: A Machine-Checked Lean 4 Formalization},
  year   = {2026},
  note   = {math-proofs repository, pull request \#149, preprint \texttt{preprints/sheehan-hamilton-switching-cuts/}}
}
```
