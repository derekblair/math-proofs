# Counting linear extensions by Hasse vertex cover

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) · [Research report](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/) · [Verification](../../VERIFY-187.md)

The input is the strict comparison matrix of a finite labelled poset. The algorithm finds a small cover of the Hasse edges, enumerates its compatible orders and counts ordered gap words by a recurrence on type populations. Integer perturbations allow the recurrence to work on singular zero-one matrices.

The paper gives a deterministic fixed-parameter bit-time argument for the exact count, parameterized by the minimum Hasse vertex-cover size. Lean proves that an executable Boolean-list evaluator returns the exact count. It bounds [algebraic stages](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean), coefficients and reconstruction fractions. The [TM2 translation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStackCode.lean) preserves transition counts for Boolean stack code. Stack code with proved transition bounds covers the core orders, the type census, word arithmetic, determinants and the [grid filter](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean). Its tables, grid size and width are [laid down](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean) from the core length and the number of labels. Verification of the full stack implementation and its uniform time bound remains open.

**Tranche 32 is PARTIAL, UNVERIFIED.** For $n$ labels the proposed [sample program](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedRun.lean) uses at most $C(k)(n+1)^7$ transitions per retained point. The [sweep and interpolation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepStage.lean) together use at most $C(k)(n+1)^8$. Each stage has its own primitive-recursive factor in the cover bound $k$.

The header and comparison table have $L=n^2+n+1$ bits. Since $(n+1)^2\le 2(L+1)$, the candidate `countingTime_four : BooleanTime 4` bounds the entire binary-stack TM2 computation by $f(k)(L+1)^4$ transitions. The earlier `countingTime : BooleanTime 5` follows as a corollary. The [original target](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean) is unchanged. The [candidate proof](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedEntry.lean) takes no program or cover as input.

The [verification record](../../VERIFY-187.md#tranche-32-transition-bounds) gives the size audit, Python checks and pending bakkie checks. The [LaTeX source](paper.tex) reflects the new bound. The [PDF](paper.pdf) retains the tranche 24 note pending the coordinator's rebuild and layout review.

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
