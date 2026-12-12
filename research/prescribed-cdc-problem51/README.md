# The tree-complement 4-flow question: exact limits of two approaches

[Problem 5.1 of Hoffmann–Ostenhof, Zhang and Zhang](https://doi.org/10.1016/j.ejc.2019.06.006)
asks whether a snark can decompose into a tree and prescribed circuits
whose contraction has no nowhere-zero 4-flow. This package does not resolve it.

- [Bounded census and the authors' 70-vertex Q*](census/README.md):
  the known non-tree decomposition has no 4-flow, independently replayed.
  All 3,150 actual tree-complement decompositions of that same graph
  have a 4-flow. The public bounded catalogue controls also find no
  four-component tree complement at the first possible tested order 30.
  The published positive result already covers the at-most-three
  component case, so the exact enumerated counts and the Q* search
  beyond three components are the new information, not that criterion.
- [The robust two-mark 5-pole obstruction](two-mark/README.md):
  an all-sizes finite-state reduction proves the minority-pair relation
  necessarily contains a four-cycle when each mark is at least
  four-edge-separated from the exterior. This blocks an independent
  imitative replacement of the central and theta blocks of Q*, whose
  required relations are four-cycle-free. One-mark and two-mark cases
  are excluded; three or more marks, coupled replacements and other
  approaches remain open.

Upstream graph catalogues and PDFs are not redistributed, only pinned.
The two subdirectories each contain a precise source replay. The numerical
claims are exact computations plus written reductions, not Lean formalizations.
