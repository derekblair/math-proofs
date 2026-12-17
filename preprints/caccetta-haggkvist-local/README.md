# Local degree spread in a smallest directed-triangle counterexample

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](../../lean/MathProofs/CHLocal/Main.lean) · [Proof guide](../../lean/docs/caccetta-haggkvist-local.md) · [Verification](../../VERIFY-175.md)

Suppose a finite nonempty oriented graph with no directed triangle has minimum outdegree at least one third of its order. If it has smallest order among all such graphs, two vertices in one outneighborhood must have different outdegrees within that neighborhood. Theorem 1 bounds the total excess over the local minima, allowing arbitrary indegrees and outdegrees. For constant outdegree divisible by three, Theorem 2 forces a local difference of at least two.

The Lean proof derives the count and the descent directly from the graph. The [original dossier](../../research/caccetta-haggkvist-local/) also studies weighted orientations and vertex separators. Those questions lie outside this result. Whether any counterexample exists remains open in this work.

## Reproduction

Run the following in an otherwise empty directory containing `paper.tex`. Plain pdfTeX with its standard fonts and Unicode mapping suffices.

```sh
SOURCE_DATE_EPOCH=1797292800 FORCE_SOURCE_DATE=1 pdftex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```

From this folder, `python3 -I -B checks/small_graphs.py` independently checks the counts by enumerating all labeled orientations through five vertices. Each row gives order, directed-triangle-free count, outregular count, count with positive minimum outdegree and count meeting the conjecture's threshold without a triangle. The final total is 31,113. The Lean proof has no input from this computation.
