# Lean certificates for order 44

This tool produces the data that `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/` uses
to prove the order-44 case of `N42-N44-PROOF.md` in Lean (`TwoDegreeFour44.false_of_44`). Lean
checks the data by kernel evaluation, in place of the C++ enumeration of `n44-t0.cpp` and
`n44-not0.cpp`. Order 42 is not covered.

**Nothing in this folder is trusted.** `certgen.cpp` is an untrusted oracle. Lean re-checks each
certificate:
- The checker `Completion.check` (in `DiameterFour/Completion.lean`) is evaluated by
  `decide +kernel`.
- `Completion.check_sound` proves that an accepted certificate rules out every completion.

A wrong certificate makes a kernel evaluation return `false`, and its module fails to compile.

The charts themselves are written in Lean (`TwoDegreeFour44/Charts.lean`). `certgen.cpp` keeps a copy of their edge lists, used only to search. If the two copies differed, a certificate would refute the wrong chart and fail its kernel check, so the copy cannot make Lean accept anything false.

## What is certified

A *chart* is a labelled graph on `{0, …, 43}`. It fixes every edge within distance three of a root `0`. The vertices `0`–`21` are *closed*: all of their edges are in the chart. A *row* names two labels as the hubs, of degree four; every other label has degree three. The row is *refuted* when no set of further edges completes the chart to a graph with those degrees, no `C₄`, no `C₈` and diameter at most four (`Completion.Refuted`). The proof in `TwoDegreeFour44/CaseA.lean` and `CaseB.lean` shows that every graph in the order-44 case is labelled by one of these charts, with its hubs at the labels of a row.

| Chart | Case of `N42-N44-PROOF.md` | Rows | Hub labels | Certificate nodes per row | Total nodes |
|---|---|---:|---|---|---:|
| A | `t = 0`: the root sees no hub at distance three; one edge inside layer three | 231 | any two rim labels, `22 ≤ p < q ≤ 43` | 123 (9 rows), 125 (182), 303 (4), 327 (16), 403 (15), 467 (1), 1,127 (4) | 41,321 |
| B1h | `t = 1`: the fold of layer four uses the hub at depth three | 8 | `18` and a rim label `22`–`29` | 2,335 | 18,680 |
| B1s | `t = 1`: the fold uses the hub's sibling | 8 | `18` and a rim label `22`–`29` | 65 | 520 |
| B2s | `t = 2`: both hubs at depth three, siblings | 1 | `18`, `19` | 611 | 611 |
| B2c | `t = 2`: both hubs at depth three, not siblings | 1 | `18`, `20` | 611 | 611 |

The dossier's 16 rows at `t = 1` (8 rim slots, two fold placements) and its two rows at `t = 2` are these B-chart rows. At `t = 0` the Lean proof uses a single chart with all 231 placements of the two rim hubs. The dossier's `n44-t0.cpp` searches the hub placements up to the chart's symmetries.

A certificate is a tree:
- `split` branches on whether a pair of vertices is an edge;
- `sat` records that a vertex has all its edges;
- `cyc4` and `cyc8` close a forbidden cycle;
- `deg` shows that a vertex cannot reach its degree;
- `far` shows that two vertices are at distance more than four;
- `hole` points to a separately refuted state.

The search is the dossier's branch-and-propagate scheme: degree-forced edges, diameter clauses, and branching on the smallest candidate set. For each row it also searches the images of the row under 32 random chart automorphisms. It keeps the smallest certificate that replays. Every certificate is replayed with the semantics of the Lean checker before it is written. No row needed a `hole`: every certificate is below the 4,000-node piece limit.

## Files

- `certgen.cpp`: the generator, sha256 `17bf93be6f9309530dce0bfa249a06c72416bb97773cdef0b8cc184c89198173`.
  - `certgen CHART OUTDIR [ROWS_PER_FILE] [PIECE_LIMIT] [VARIANTS]` writes `OUTDIR/Rows00.lean`, `OUTDIR/Rows01.lean`, … and the assembly `OUTDIR/All.lean`, which proves `Chart<CHART>.refuted` for every row.
  - It prints one line per row to standard error.
  - `PRINT_E=1` also prints the chart's edge list, for comparison with `Charts.lean`.

## Regenerating

From this folder (C++17; built here with g++ 13.3.0):

```sh
g++ -O2 -std=c++17 certgen.cpp -o certgen
OUT=../../../../lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44
for c in A B1h B1s B2s B2c; do ./certgen $c $OUT/Chart$c 24 4000 32; done
```

This rewrites the 19 committed modules byte for byte: `ChartA/Rows00`–`Rows09`, `Rows00` of each B chart, and the five `All` modules. The search is deterministic; together the five runs take about two seconds. The modules build with `lake build MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44`.
