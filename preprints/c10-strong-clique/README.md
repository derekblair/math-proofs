# Strong cliques in C₁₀-free graphs

[Paper](paper.pdf) · [Source](paper.md) · [Lean proof map](../../lean/docs/c10-strong-clique.md) · [Verification](../../VERIFY-183.md) · [Research dossier](../../research/dossiers/c10-strong-clique/)

For a finite simple graph with no ordinary cycle of length ten, take a set of edges in which each two disjoint edges have endpoints joined by an ambient edge. How large can this set be if every vertex has degree at most d?

The **exact maximum** is 0, 1, 5, 10, 18, 22, 28, 34 and 39 for d = 0 through 8 respectively. It is **9d − 36 for every d ≥ 9**. The value at cap eight exceeds the linear expression by three. The [proof summary](paper.pdf#page=17) lists all matching cases.

```lean
import MathProofs.C10StrongClique

example (d : ℕ) : IsGreatest (C10Profile.sizes d) (C10Profile.target d) :=
  C10Profile.exact_verified d

example (d : ℕ) (h : 9 ≤ d) : IsGreatest (C10Profile.sizes d) (9*d-36) :=
  C10Profile.exact_linear d h
```

The Markdown source uses horizontal rules as page breaks and a marker for the four matching diagrams in §7. The renderer uses Python 3, pycairo and the DejaVu Serif and Sans fonts. From this directory, `python3 render.py paper.pdf` typesets the manuscript with fixed metadata.

## Citation

```bibtex
@misc{mathproofsC10StrongClique2026,
  author = {{Math Proofs project}},
  title = {Strong cliques in {$C_{10}$}-free graphs},
  year = {2026},
  note = {Manuscript with Lean verification, PR 183}
}
```
