# Counting linear extensions by Hasse vertex cover

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) · [Research report](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/) · [Verification](../../VERIFY-187.md)

The input is the strict comparison matrix of a finite labelled poset. The algorithm finds a small cover of the Hasse edges, enumerates its compatible orders and counts ordered gap words by a recurrence on type populations. Integer perturbations allow the recurrence to work on singular zero-one matrices.

The paper gives a deterministic fixed-parameter bit-time argument for the exact count, parameterized by the minimum Hasse vertex-cover size. Lean proves that an executable Boolean-list evaluator returns the exact count. It bounds [algebraic stages](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean), coefficients and reconstruction fractions. The [TM2 translation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStackCode.lean) preserves transition counts for Boolean stack code. Stack code with proved transition bounds covers the core orders, the type census, word arithmetic, determinants and the [grid filter](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean). Its tables, grid size and width are [laid down](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean) from the core length and the number of labels. Verification of the full stack implementation and its uniform time bound remains open.

**Tranche 34 is PARTIAL, UNVERIFIED.** The proposed [stack program](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreDispatch.lean) computes a greedy Hasse cover from the input. If the cover is empty, the order is an antichain. Its only word has coefficient one, so the usual census factorial gives $n!$ without building the grid. Otherwise the program uses the [original interpolation stage](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedController.lean).

The [time argument](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchTime.lean) budgets $285(n+1)L^2$ transitions through halt on antichains, where $L=n^2+n+1$ is the number of input bits. On all inputs the proposed bound is $C(k)(n+1)^8$ for a primitive-recursive factor $C$ and every valid cover bound $k$. This gives $4C(k)L^4$ in bits and $2C(k)(L+1)^4$ under the [original convention](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean).

The [verification record](../../VERIFY-187.md#tranche-34-empty-core-dispatch-and-replay) separates the completed Python checks from the pending bakkie build, axiom audit, executable checks and kernel replay. The [LaTeX source](paper.tex) reflects these proposed bounds. The [PDF](paper.pdf) retains the tranche 24 note pending the coordinator's rebuild and layout review.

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
