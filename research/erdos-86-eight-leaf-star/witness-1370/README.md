# A 1,370-edge witness in the prescribed Q9 eight-leaf-star class

This dossier supplies a concrete signing with exactly **1,370** positive edges. Leaf–leaf squares have odd positive-edge parity, center–leaf squares have even parity, and none of the 4,608 squares is all positive. Together with the companion dossier's verified upper bound of 1,371, the prescribed-star interval is now **1,370–1,371**, with 1,371 still open. This is not a claim about the optimum of the unrestricted Erdős #86 problem.

The witness was found on a signed Q8 leaf quotient by the order-two translation that flips the first four leaf bits (mask 15). The accompanying Python source lifts the fixed two 64-entry ternary vectors. A zero indicates a positive center edge. Nonzero entries specify switching signs, transported by the canonical translation phase. The upper leaf edges are then forced by the mixed faces. The complete leaf translation group is `[0, 15]`; the witness does not improve or contradict the separate optimum 1,368 for signings of leaf-translation rank at least two. It has 18 positive center edges.

This also establishes **1,370 as the exact optimum among signings admitting at least one nonzero leaf translation**, not the optimum for every individual translation type. For a non-unit period, all vertex and undirected edge orbits have size two, so the positive-edge count is even. For a coordinate-unit period the signed contribution of that direction to the excess over 1,024 cancels: each two-site fiber has both sites occupied or both holes, its contribution is the lower unit-edge sign in either case, and those signs alternate by parity of the other seven bits. All other excess terms occur in pairs. Thus a 1,371 witness, if it exists, must have trivial leaf-translation group.

## Replay

- `python3 verify_1370.py StarNineWitness1370.lean` builds all signs from the raw spin vectors and checks endpoint consistency, all squares, total score, all 256 possible leaf translations, and exact agreement with the nine Lean rows.
- `lean StarNineWitness1370.lean` checks the same witness through nine explicit bitset rows using kernel reduction (`decide`). This uses the parent dossier's Lean 4.27.0 and Mathlib pin; no CI or repository-default toolchain result is claimed.
- Optional reproduction of the search, not required for verification: `c++ -O3 -std=c++20 rank1-even.cc -o rank1-even && ./rank1-even 8 200000 707 </dev/null`. The recorded run stopped at seed restart 1097 with quotient score 173, corresponding to `1024 + 2*173 = 1370`. The heuristic is not an upper bound.

For the prescribed-star formulation, see the parent dossier and [Wang's signed-cube framework](https://arxiv.org/html/2611.14906v1). For the unrestricted question, see [Erdős Problem #86](https://www.erdosproblems.com/86).
