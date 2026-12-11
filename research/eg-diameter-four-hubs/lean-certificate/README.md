# Lean certificates for the order-44 hub cases

This tool produces the kernel-checked certificates used in Lean for two order-44 cases:
- `TwoDegreeFour44.false_of_44`, replacing the enumeration in `two-degree-four/n44-t0.cpp` and `n44-not0.cpp` (order 42 is not covered);
- `SingleHub44.false_of_44`, replacing all 297 rows of `single-hub/44.cpp` (orders 41–43 are not covered).

**Nothing in this folder is trusted.** `certgen.cpp` is an untrusted oracle. Lean re-checks every certificate:
- The checker `Completion.check` (in `DiameterFour/Completion.lean`) is evaluated by `decide +kernel`, never `native_decide`.
- `Completion.check_sound` proves that an accepted certificate rules out every completion.

A wrong certificate makes a kernel evaluation return `false`, and its module fails to compile.

The charts themselves are written in Lean (`TwoDegreeFour44/Charts.lean` and `SingleHub44/Charts.lean`). `certgen.cpp` keeps independent copies of their edge lists, used only to search. The verification tranche regenerates every module and compares the two edge-list copies. If the copies differed, a certificate would refute the wrong chart and fail its kernel check, so the copies cannot make Lean accept anything false.

## What is certified

A *chart* is a labelled graph on `{0, …, 43}`. It fixes every edge within distance three of a root `0`. The vertices `0`–`21` are *closed*: all of their edges are in the chart. A *row* specifies the degree exceptions: either two degree-four hubs, or one hub with an odd degree from 5 to 21. Every other label has degree three. A row is *refuted* when no set of further edges completes the chart to a graph with those degrees, no `C₄`, no `C₈` and diameter at most four (`Completion.Refuted`). The Lean case analyses show that every graph in scope is labelled by one of the charts, with its hub or hubs at the labels of a row.

### Two nonadjacent degree-four hubs

| Chart | Case of `N42-N44-PROOF.md` | Rows | Hub labels | Total certificate nodes |
|---|---|---:|---|---:|
| A | `t = 0`: the root sees no hub at distance three; one edge inside layer three | 231 | any two rim labels, `22 ≤ p < q ≤ 43` | 41,321 |
| B1h | `t = 1`: the fold of layer four uses the hub at depth three | 8 | `18` and a rim label `22`–`29` | 18,680 |
| B1s | `t = 1`: the fold uses the hub's sibling | 8 | `18` and a rim label `22`–`29` | 520 |
| B2s | `t = 2`: both hubs at depth three, siblings | 1 | `18`, `19` | 611 |
| B2c | `t = 2`: both hubs at depth three, not siblings | 1 | `18`, `20` | 611 |
| **Total** | | **249** | | **61,743** |

The dossier's 16 rows at `t = 1` and its two rows at `t = 2` are these B-chart rows. At `t = 0` the Lean proof uses one chart with all 231 placements of the two rim hubs, without quotienting by the chart's symmetries.

### One hub of arbitrary degree

| Chart | Case of `single-hub/44.cpp` | Rows | Hub labels | Total certificate nodes |
|---|---|---:|---|---:|
| AB | one horizontal edge between the far branches | 72 | rim labels `36`–`43` | 9,752 |
| AC | one horizontal edge between a far branch and C | 63 | rim labels `37`–`43` | 6,741 |
| Cs | one horizontal edge between siblings of C | 54 | rim labels `38`–`43` | 10,534 |
| Cn | one horizontal edge between nonsiblings of C | 54 | rim labels `38`–`43` | 17,390 |
| F | no horizontal edge; two folds sharing a parent in C | 54 | rim labels `38`–`43` | 11,972 |
| **Total** | | **297** | | **56,389** |

Each single-hub row tries every odd degree `D = 5, 7, …, 21`, exactly the possibilities forced by handshaking and `1 + 2D ≤ 44`. These are precisely the 297 rows printed by the dossier's order-44 enumerator.

A certificate is a tree:
- `split` branches on whether a pair of vertices is an edge;
- `sat` records that a vertex has all its edges;
- `cyc4` and `cyc8` close a forbidden cycle;
- `deg` shows that a vertex cannot reach its degree;
- `far` shows that two vertices are at distance more than four;
- `hole` points to a separately refuted state.

The search is the dossier's branch-and-propagate scheme: degree-forced edges, diameter clauses, and branching on the smallest candidate set. For each row it also searches the images of the row under 32 random chart automorphisms and keeps the smallest certificate that replays. Every certificate is replayed with the exact semantics of the Lean checker before it is written. No row in either family needed a `hole`: every row is proved with `check_sound (R := [])`, below the 4,000-node piece limit.

## Files

- `certgen.cpp`: the generator, sha256 `c7c8577a356701dcddb3de9454dc2556964d34c8532460199b28faefa564ae31`.
  - `certgen CHART OUTDIR [ROWS_PER_FILE] [PIECE_LIMIT] [VARIANTS]` writes `OUTDIR/Rows00.lean`, `OUTDIR/Rows01.lean`, … and the assembly `OUTDIR/All.lean`, which proves `Chart<CHART>.refuted` for every row.
  - `CHART` is `A`, `B1h`, `B1s`, `B2s`, `B2c`, `S44-AB`, `S44-AC`, `S44-Cs`, `S44-Cn` or `S44-F`.
  - It prints one line per row to standard error.
  - `PRINT_E=1` also prints the chart's edge list, for comparison with `Charts.lean`.

## Regenerating

From this folder (C++17; built and checked with g++ 13.3.0, `-Wall -Wextra`):

```sh
g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp -o certgen
T=../../../../lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44
for c in A B1h B1s B2s B2c; do ./certgen $c $T/Chart$c 24 4000 32; done
S=../../../../lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub44
for c in AB AC Cs Cn F; do ./certgen S44-$c $S/Chart$c 24 4000 32; done
```

This rewrites the 39 committed modules byte for byte: the 19 two-hub modules and the 20 single-hub modules. The search is deterministic; all 10 runs together take only a few seconds. The complete proof builds with `lake build MathProofs.ErdosGyarfas.DiameterFour`.
