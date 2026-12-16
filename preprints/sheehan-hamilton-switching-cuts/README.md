# Hamilton-cycle switching, small-cut parity, and weak-domination obstructions

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof map](../../lean/docs/sheehan-hamilton-switching-cuts.md) · [Verification receipt](../../VERIFY-149.md)

Suppose the edges left after removing a Hamilton cycle from a finite simple 4-regular graph form two cycles. How many edges between those cycles can another Hamilton cycle use? We label the crossing edges separately, including when two meet the same vertex.

| Number of crossing edges | Result |
|---|---|
| Two or four | Another Hamilton cycle keeps every crossing edge and all edges outside one shore fixed. |
| Six | Another Hamilton cycle uses all six, or at least nine distinct pairs are realized as exact crossing sets. |
| Eight | Another Hamilton cycle uses exactly two, four or eight crossing edges, for shores of any size. |

Thus a uniquely Hamiltonian graph in this setting would need **at least ten** edges between its two complementary cycles. For the local rerouting with two or four crossings it suffices to have a single cycle edge-disjoint from the Hamilton cycle on a proper vertex set, even in a graph without a regularity hypothesis.

The [eight-cut proof](../../lean/MathProofs/Sheehan/EightCutCert/Lines/Result.lean) compares two ways to close paths on a shore. Changing two artificial edges preserves a particular split count whenever only the third pairing is available. Section 6.4 derives a constraint from this [exchange](../../lean/MathProofs/Sheehan/EightCutCert/Exchange.lean) and uses it in 13 kernel-checked refutations. The argument allows all singleton support graphs, including those for which both the graph and its complement have perfect matchings.

## Independent proofs for special cases

A singleton support edge requires a spanning path on the shore **and** a complementary three-path cover on the other six labels. If a support graph or its complement lacks a perfect matching, a separate kernel proof rules out the resulting parity model. Its 13 cases use reverse unit propagation with initial clauses derived from the graph constraints. Neither a solver result nor a certificate-validity assumption appears in the graph theorem.

For the short-shore theorem the square and pentagon have a direct proof. For sizes six through ten, Lean checks [branching proofs over the possible red diagonals](../../lean/MathProofs/Sheehan/EightCutCensus/Search.lean) with 27,875 local path certificates. For [eleven](../../lean/MathProofs/Sheehan/EightCutCensus/Order11.lean) and [twelve](../../lean/MathProofs/Sheehan/EightCutCensus/Order12.lean), Lean checks adjacent intervals covering all possible diagonal sets. Bitwise operations verify the path covers in batches. Section 6.3 gives a ten-vertex example and explains both checks. Each certificate forces a contradiction on the other shore using parity and actual path covers.

The paper also treats spanning-tree and Hamilton-decomposition parity, marked four-cut switching and alternating rectangles. For every positive `k` the explicit four-vertex-connected quartic graph on `40k` vertices has a family of `7^k` distinct Hamilton cycles, each failing the weak blue-domination criterion. The 22-vertex locked-matching example has a separate connectivity certificate.

## Lean entry points

Use Lean 4.35.0 with the [pinned dependencies](../../lean/lake-manifest.json). The [main module](../../lean/MathProofs/Sheehan/Main.lean) gives full graph hypotheses.

```lean
import MathProofs.Sheehan
import Mathproofs.Combinatorics.SheehanFixtureConnectivity

#check Sheehan.twoCycle_small_cut_headline
#check Sheehan.twoCycle_cut_at_least_ten
#check Sheehan.hamilton_reroute_small_boundary
#check Sheehan.sixCut_twoCycle_headline
#check Sheehan.eightCut_twoCycle_headline
#check Sheehan.eightCut_support_headline
#check Sheehan.eightCut_short_shore_headline
#check Sheehan.EightCutParity.eightCutParityModel_isEmpty
#check Sheehan.WeakDomination.connected_exp_weak_dom_obstructions
#check SheehanBothFixedMatchings.fixture_fourVertexConnected
```

The [dossier](../../research/reports/2026-11-29-sheehan-three-cut/) reports a support-free census through order twelve. Lean now covers this full range without assuming any orbit count. A lift for arbitrary quartic skeletons and the full graph interpretation of the fixed-matching enumeration are outside the formalization. The general case of larger cuts and Sheehan's conjecture remain open.

## Reproducing the paper

In this directory, run `pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex` three times. The [receipt](../../VERIFY-149.md) records the image, timestamp settings, and Lean commands. The PDF has 13 pages.

| Artifact | SHA-256 |
|---|---|
| `paper.tex` | `3820ae71232f9e73e6e53ef1c29bd49ae4572c73675087496ae23a88cec7c33e` |
| `paper.pdf` | `3f10d64869eec70fc5bfe9c9896f390c28804e7d40b817dbf8d32b9e12d67010` |

## Citation

```bibtex
@misc{mathproofs2026sheehan,
  title  = {Hamilton-Cycle Switching, Small-Cut Parity, and Weak-Domination Obstructions Around Sheehan's Conjecture: A Machine-Checked Lean 4 Formalization},
  year   = {2026},
  note   = {math-proofs repository, pull request \#149, preprint \texttt{preprints/sheehan-hamilton-switching-cuts/}}
}
```
