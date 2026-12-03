# The five smallest starters in the bounded four-length catalogue cannot be completed invariantly

The [bounded catalogue](../erdos-gyarfas-weighted-k4-five-dyadic/THROUGH-370.md) admits starting graphs containing dyadic cycles longer than 32. This is a larger intake than the completely dyadic-free starts used in [EXHAUSTIVE.md](EXHAUSTIVE.md). In this larger intake the only cyclic seven-sheet presentations with at most 154 expanded vertices and no 4-, 8-, 16-, or 32-cycle are two classes at 126 vertices and three classes at 154 vertices. **None** admits a deck-invariant matching completion avoiding those four lengths. The proof does not handle arbitrary matchings or larger starting graphs.

| Total base weight | Edge lengths | Chord gains | Surviving unary orbits | Exact matching search nodes |
|---:|---|---|---:|---:|
| 20 | (1,1,2,2,1,13) | (1,1,2) | 0 | 1 |
| 20 | (1,1,2,2,1,13) | (1,1,6) | 16 | 2 |
| 24 | (1,3,4,4,3,9) | (1,1,6) | 72 | 4 |
| 24 | (1,3,4,4,11,1) | (1,1,6) | 93 | 7 |
| 24 | (2,2,4,4,2,10) | (1,1,6) | 142 | 6 |

The orbit-size parity argument from EXHAUSTIVE.md applies to all five. The same unary and binary witness proofs apply after changing only the six path lengths and three gains of the immutable lift. Each unary witness is replayed as a literal vertex list, and every binary exclusion is verified independently on the literal lifted graph. Then the exact bitset search exhausts all remaining assignments of one orbit to each subdivision position. No higher-arity exclusions are needed in any of these five cases.

Generate through32-classes.jsonl as in [THROUGH-370.md](../erdos-gyarfas-weighted-k4-five-dyadic/THROUGH-370.md), then run from this directory:

~~~sh
python shape_scout.py through32-classes.jsonl --limit 24
~~~

Only the 126- and 154-vertex cases are concluded here. The scripts also support scouting larger cases; unfinished searches or numerical solver outputs are not nonexistence proofs. No Lean check.
