# Counting linear extensions by Hasse vertex cover

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) · [Research report](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/) · [Verification](../../VERIFY-187.md)

The input is the strict comparison matrix of a finite labelled poset. The algorithm finds a small cover of the Hasse edges, enumerates its compatible orders and counts ordered gap words by a recurrence on type populations. Integer perturbations allow the recurrence to work on singular zero-one matrices.

The paper gives a deterministic fixed-parameter bit-time argument for the exact count, parameterized by the minimum Hasse vertex-cover size. Lean proves that an executable Boolean-list evaluator returns the exact count. It bounds [algebraic stages](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean), coefficients and reconstruction fractions. The [TM2 translation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStackCode.lean) preserves transition counts for Boolean stack code. Stack code with proved transition bounds covers the core orders, the type census, word arithmetic, determinants and the [grid filter](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean). Its tables, grid size and width are [laid down](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean) from the core length and the number of labels. Verification of the full stack implementation and its uniform time bound remains open.

**Tranche 30 is PARTIAL, UNVERIFIED.** The [paired writer](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedRun.lean) builds the ordinary and replacement tables from reachable stack contents. For encoded input length $L$ and cover bound $k$, the proposed bounds are $f(k)(L+1)^6$ per pair and $g(k)(L+1)^7$ from a filled bank to a frame's answer. The [retained sample sweep](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepStage.lean) gives the candidate `countingTime` for one binary-stack TM2 machine within $h(k)(L+1)^{10}$ transitions. All three multipliers are specified to be primitive recursive. The [original target](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean) is unchanged, and the [candidate proof](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedEntry.lean) requires no additional program.

The [verification record](../../VERIFY-187.md#tranche-30-binary-machine-bound) distinguishes the historical subset check from the pending fresh build, axiom audit, kernel replay and execution checks. The [LaTeX source](paper.tex) reflects this scope. The [PDF](paper.pdf) retains the tranche 24 note pending the coordinator's rebuild and layout review.

## Reproduction

Built with Tectonic 0.17.0 using its locally cached bundle. From this directory run

```sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
```

## Citation

```bibtex
@misc{hasseVertexCover2026,
  title = {Counting linear extensions by {Hasse} vertex cover},
  year = {2026},
  month = dec,
  howpublished = {Research preprint, math-proofs, PR 187}
}
```
