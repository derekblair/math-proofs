# Independent compact certificate for the three last degree-81 families

This is an alternative to the orbit-by-orbit verifier in [PROOF.md](PROOF.md). The degree, cover hypothesis, and conclusion are identical. It replaces the 1,927,730 per-orbit graph searches for representatives 1, 11 and 12 with 6,126 literal doubled-square charts whose induced voltage conditions cover the whole nonzero assignment space.

| Representative | Literal charts | Covered nonzero normalized voltages |
| --- | ---: | ---: |
| 1 | 2,085 | 43,046,720 |
| 11 | 2,493 | 43,046,720 |
| 12 | 1,548 | 43,046,720 |

## Why a chart extends to other voltages

Each chart begins with an explicit doubled square found in a literal 90-vertex second graph for one known voltage. Project it to the 30-vertex first graph. Its vertices remain distinct chart names even when two of them have the same projected base vertex.

Choose a spanning tree of the small chart and give one named root sheet zero. Propagate the sheet by adding the signed chord voltages along this chart tree. Each sheet coordinate is now a homogeneous linear form in the 16 second-stage voltages. For every chart edge, impose the equation that its two offsets differ by the transport along its projected edge. This checks all cycle consistency equations. For every pair of distinct chart vertices with the same projection, impose that their sheet forms differ. These noncollision constraints are sufficient for the resulting assignment of chart vertices to lifted vertices to be injective. Pairs with different projections cannot collide. All edges then occur in the actual lift, so the injection maps the doubled square to a doubled square, with exactly the same lengths and disjointness. This gives one checked conjunction of linear equations and inequations per chart, without assuming that the projected chart itself is a graph embedding.

The union of the conjunctions is checked on the entire ternary 16-dimensional domain except zero. The checker independently reconstructs the first graphs, checks each literal certificate, and recomputes every linear form; the compressed file contains neither trusted forms nor precomputed coverage bits. The bounds on the remaining two lifts follow from the same doubled-square theorem as in the per-orbit proof.

## Replay

```sh
bash replay_cylinders.sh
# Equivalent Python-only replay (slower):
python3 check_cylinders.py
```

The fast replay forms an exact bitset while the uncovered set is dense and then switches to explicit uncovered codes. Each linear row is evaluated as the sum of its low and high eight-coordinate contributions modulo 3. This is a bit representation of the same exhaustive predicate, not a probabilistic filter. The run checked zero remaining nonzero voltage codes for all three representatives. The packet is still computer-assisted and not end-to-end Lean.
