# Hamilton-cycle switching, small-cut parity, and weak-domination obstructions

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof map](../../lean/docs/sheehan-hamilton-switching-cuts.md) · [Verification receipt](../../VERIFY-149.md)

Suppose the edges left after removing a Hamilton cycle from a finite simple 4-regular graph form two cycles. How many edges between those cycles can another Hamilton cycle use? We label the crossing edges separately, including when two meet the same vertex.

| Number of crossing edges | Result |
|---|---|
| Six | Another Hamilton cycle uses all six, or at least nine distinct pairs are realized as exact crossing sets. |
| Eight | Another Hamilton cycle uses two, four or eight if either singleton support graph or either of their complements has no perfect matching. |
| Eight, with a shore of order at most twelve | The same conclusion holds without any support hypothesis. The other shore can have any size. |

A singleton support edge requires a spanning path on the shore **and** a complementary three-path cover on the other six labels. The support theorem includes a kernel proof that the parity model is empty. Its 13 cases use reverse unit propagation with initial clauses derived from the graph constraints. Neither a solver result nor a certificate-validity assumption appears in the graph theorem.

For the short-shore theorem the square and pentagon have a direct proof. For sizes six through ten, Lean checks [branching proofs over the possible red diagonals](../../lean/MathProofs/Sheehan/EightCutCensus/Search.lean) with 27,875 local path certificates. For [eleven](../../lean/MathProofs/Sheehan/EightCutCensus/Order11.lean) and [twelve](../../lean/MathProofs/Sheehan/EightCutCensus/Order12.lean), Lean checks adjacent intervals covering all possible diagonal sets. Bitwise operations verify the path covers in batches. Section 6.3 gives a ten-vertex example and explains both checks. Each certificate forces a contradiction on the other shore using parity and actual path covers.

The paper also treats spanning-tree and Hamilton-decomposition parity, marked four-cut switching and alternating rectangles. For every positive `k` the explicit four-vertex-connected quartic graph on `40k` vertices has a family of `7^k` distinct Hamilton cycles, each failing the weak blue-domination criterion. The 22-vertex locked-matching example has a separate connectivity certificate.

## Lean entry points

Use Lean 4.35.0 with the [pinned dependencies](../../lean/lake-manifest.json). The [main module](../../lean/MathProofs/Sheehan/Main.lean) gives full graph hypotheses.

```lean
import MathProofs.Sheehan
import Mathproofs.Combinatorics.SheehanFixtureConnectivity

#check Sheehan.sixCut_twoCycle_headline
#check Sheehan.eightCut_support_headline
#check Sheehan.eightCut_short_shore_headline
#check Sheehan.EightCutParity.eightCutParityModel_isEmpty
#check Sheehan.WeakDomination.connected_exp_weak_dom_obstructions
#check SheehanBothFixedMatchings.fixture_fourVertexConnected
```

The [dossier](../../research/reports/2026-11-29-sheehan-three-cut/) reports a support-free census through order twelve. Lean now covers this full range without assuming any orbit count. A lift for arbitrary quartic skeletons, and the full graph interpretation of the fixed-matching enumeration are outside the formalization. The unrestricted eight-cut case and Sheehan's conjecture remain open.

## Reproducing the paper

In this directory, run `pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex` three times. The [receipt](../../VERIFY-149.md) records the image, timestamp settings, and Lean commands. The PDF has twelve pages.

| Artifact | SHA-256 |
|---|---|
| `paper.tex` | `fd5431f3189c41a4d7eaf9fc1873ad9a1bd169703bc41e18f72660faca2bd2fd` |
| `paper.pdf` | `7786ace4c213e644203e169208af47f9f2a130bfc651cd4473891569f6937bc4` |

## Citation

```bibtex
@misc{mathproofs2026sheehan,
  title  = {Hamilton-Cycle Switching, Small-Cut Parity, and Weak-Domination Obstructions Around Sheehan's Conjecture: A Machine-Checked Lean 4 Formalization},
  year   = {2026},
  note   = {math-proofs repository, pull request \#149, preprint \texttt{preprints/sheehan-hamilton-switching-cuts/}}
}
```
