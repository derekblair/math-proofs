# Strong cliques in C₁₀-free graphs

[Paper](paper.pdf) · [Source](paper.md) · [Lean proof map](../../lean/docs/c10-strong-clique.md) · [Verification](../../VERIFY-183.md) · [Research dossier](../../research/dossiers/c10-strong-clique/)

For a finite simple graph with no ordinary cycle of length ten, take a set of edges in which each two disjoint edges have endpoints joined by an ambient edge. How large can this set be if every vertex has degree at most d?

The **proved maximum** is 0, 1, 5, 10, 18 and 22 at caps 0, 1, 2, 3, 4 and 5 respectively. For every d ≥ 10 it is 9d − 36. At each cap from 6 through 9 Lean proves attainment of the proposed maximum and reduces the upper bound to a finite list of cases. The [last page](paper.pdf#page=11) specifies the outstanding matching sizes and orders. The proposed value 39 at cap eight already exceeds 9d − 36 there.

```lean
import MathProofs.C10StrongClique

example (d : ℕ) (h : d ≤ 5 ∨ 10 ≤ d) :
    IsGreatest (C10Profile.sizes d) (C10Profile.target d) :=
  C10Profile.exact_verified d h
```

The Markdown source uses horizontal rules as page breaks and a marker for the four matching diagrams in §7. The renderer uses Python 3, pycairo and the DejaVu Serif and Sans fonts. From this directory, `python3 render.py paper.pdf` typesets the manuscript with fixed metadata.

## Citation

```bibtex
@misc{mathproofsC10StrongClique2026,
  author = {{Math Proofs project}},
  title = {Strong cliques in {$C_{10}$}-free graphs},
  year = {2026},
  note = {Manuscript with partial Lean verification, PR 183}
}
```
