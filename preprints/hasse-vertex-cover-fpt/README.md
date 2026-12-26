# Counting linear extensions by Hasse vertex cover

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) · [Research report](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/) · [Verification](../../VERIFY-187.md)

The input is the strict comparison matrix of a finite labelled poset. The algorithm finds a small cover of the Hasse edges, enumerates its compatible orders and counts ordered gap words by a recurrence on type populations. Integer perturbations allow the recurrence to work on singular zero-one matrices.

The paper gives a deterministic fixed-parameter bit-time argument for the exact count, parameterized by the minimum Hasse vertex-cover size. Lean proves that an executable Boolean-list evaluator returns the exact count. It bounds [algebraic stages](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean), coefficients and reconstruction fractions. The [TM2 translation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStackCode.lean) preserves transition counts for Boolean stack code. Stack code with proved transition bounds covers the core orders, the type census, word arithmetic, determinants and the [grid filter](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean). Its tables, grid size and width are [laid down](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean) from the core length and the number of labels. Verification of the full stack implementation and its uniform time bound remains open.

**Tranche 33 is PARTIAL, UNVERIFIED.** The proposed [binary-stack machine](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedController.lean) starts on the encoded input alone. It finds a cover, processes the core orders, sums their factorial-weighted contributions and halts with the canonical binary count.

The [time argument](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedTime.lean) first bounds a single run by $C(k)(n+1)^8$ transitions for every valid cover bound $k$. The factor is primitive recursive. For $n$ labels the header and table occupy $L=n^2+n+1$ bits. The inequalities $(n+1)^8\le 4L^4$ and $(n+1)^8\le 2(L+1)^4$ give a quartic bound in the actual number of bits and the candidate `pairedCountingTime : BooleanTime 4` under the [original size convention](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean).

The [verification record](../../VERIFY-187.md#tranche-33-full-machine-trace) gives the size audit, Python checks and pending bakkie checks. The [LaTeX source](paper.tex) reflects the new bound. The [PDF](paper.pdf) retains the tranche 24 note pending the coordinator's rebuild and layout review.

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
