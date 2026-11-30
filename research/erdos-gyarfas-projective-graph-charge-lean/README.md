# Lean graph-charge kernel for the projective Erdős–Gyárfás cap

This source formalizes a substantive graph-sum step in the cap-fourteen
reduction. The generic statements work on a finite Mathlib `SimpleGraph`:

- Skew prices cancel on the internal incidences of any vertex subset; its
  remaining charge consists of base contributions plus outward boundary prices.
- If each positive outsider has an edge into the chosen set, the covered
  positive charges cost at most the supplied edge budgets. The proof uses a
  witness edge per positive outsider and relaxes by counting nonnegative
  allowances at every eligible edge. The inequality therefore does not need a
  canonical choice of neighbor.
- One distinguished nonpositive outsider's actual charge is retained while all
  other negative outsider charges are dropped. When the chosen set has three
  vertices with local allowances at most 544, the Euler total is 984, and a
  vertex of degree d >= 9 has charge at most 984 - 110d, this proves d <= 14.
- The disk form proves nonnegative interior charge from a supplied Euler base
  identity and a lower bound on boundary-edge prices.

The topological reduction, wheel enumeration, positive-outside coverage, Euler
identity, and local budgets are hypotheses here. This is not an end-to-end Lean
proof of the graph-theoretic theorem.

With the repository's pinned Mathlib environment, run `sh replay.sh`.
If not using `lake env`, set `LEAN_PATH` to the Mathlib/package libraries and
`LEAN` to the matching Lean executable. No custom axioms or generated object
files are part of the packet.
