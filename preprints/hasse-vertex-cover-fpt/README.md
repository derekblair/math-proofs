# Counting linear extensions by Hasse vertex cover

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) · [Research report](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/) · [Verification](../../VERIFY-187.md)

The input is the strict comparison matrix of a finite labelled poset. The algorithm finds a small cover of the Hasse edges, enumerates its compatible orders and counts ordered gap words by a recurrence on type populations. Integer perturbations allow the recurrence to work on singular zero-one matrices.

The paper gives a deterministic fixed-parameter bit-time argument for the exact count, parameterized by the minimum Hasse vertex-cover size. Lean proves that an executable Boolean-list evaluator returns the exact count. It bounds [algebraic stages](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean), coefficients and reconstruction fractions. The [TM2 translation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStackCode.lean) preserves transition counts for Boolean stack code. Stack code with proved transition bounds covers the core orders, the type census, word arithmetic, determinants and the [grid filter](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean). Its tables, grid size and width are [laid down](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean) from the core length and the number of labels. Verification of the full stack implementation and its uniform time bound remains open.

**Tranche 36 is PARTIAL, UNVERIFIED.** The proposed [stack program](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreDispatch.lean) computes a greedy Hasse cover of size $h$ from the input. It skips interpolation when the cover is empty or contains all $n$ labels. In the first case the census factorial gives $n!$. In the second, [each surviving order](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFullOrder.lean) is already a complete extension and contributes one. Only $0<h<n$ uses the [original interpolation stage](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedController.lean).

For $L=n^2+n+1$ input bits the proposed budgets through halt are $285(n+1)L^2$ on antichains and [$(51+238(2k)^{2k})L^3$ when $h=n$](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFullTime.lean). The latter uses $n=h\le 2k$ to pay for all $n^n$ trials. The [uniform bound](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchTime.lean) is $C(k)(n+1)^8$ for a primitive-recursive factor $C$ and every valid cover bound $k$. The [size audit](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInputClock.lean) uses $3(n+1)^2\le 4L$ and $7(n+1)^2\le 8(L+1)$. The latter gives $(8/7)^4 C(k)(L+1)^4$ under the [original convention](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean).

A separate [convolution evaluator](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseConvolutionReplay.lean) can check an individual sample or interpolate from $n+1$ points. It can take exponential time. The [Python checks](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_interpolation.py) use exact polynomial arithmetic for the large interpolation calls. Both controllers returned the expected answers on all 136 proper cores through four labels under this model. A complete stack execution through the original interpolation path remains open.

The [verification record](../../VERIFY-187.md#tranche-36-interpolation-and-input-length) lists the checks pending on bakkie. The [PDF](paper.pdf) reflects tranche 35. Its pdfTeX build emitted a metadata command into the page content. The [source](paper.tex) now selects the metadata command by engine. The coordinator still needs to rebuild and check the four pages.

## Reproduction

For the cached Tectonic 0.17.0 route, run in this directory on the build host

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
