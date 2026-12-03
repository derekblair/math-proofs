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

## Exhaustive extension through 210 vertices

There are exactly 16 capped starter classes through total weight 32 (210 expanded vertices): the five above and eleven at total weight 32. There are no classes at intermediate totals. **None of the sixteen admits a deck-invariant cubic completion avoiding 4, 8, 16, and 32.** Six of the eleven new cases fail from the unary and binary exclusions alone. Five require larger witnessed exclusions; the accompanying archive has 5,432 literal cycle certificates across these cases. The exact replay verifies these witnesses afresh and uses an independent Python matching search for all sixteen.

through32-small-classes.jsonl is the weight-filtered prefix of the bounded canonical catalogue. The archive small-proof.tar.gz contains only the independently checked higher-support cycle records, with SHA-256 bc7de0a54500cfb059ed1405b4822d2a24e26952c28d1abd33b0c655558b9fa5. The unary and binary sets are regenerated and the binary cycles are rechecked literally by the scout before the final Python replay.

~~~sh
python shape_scout.py through32-small-classes.jsonl --limit 32 --dest replay-through210
python replay_through210.py through32-small-classes.jsonl replay-through210 small-proof.tar.gz
~~~

As in the smaller theorem, cubic completions not preserving the deck group are not included. Larger capped starters remain outside this finite conclusion.

## Through 245 vertices

The weight-37 prefix of the same exact catalogue has 44 classes. Twelve have odd weight (two at 35 and ten at 37), hence odd expanded order, and cannot be cubic at all by the handshaking identity. **All 32 even-order classes are excluded for deck-invariant matching completion.** Besides the 16 already checked through 210, the 16 additional even cases have weights 34 or 36. The new higher-support witness archive contains 474 checked cycles across two of those cases; the rest need only unary and binary exclusions. A fresh matching replay of the reduced proof, independent of the discovery engine, covers all 32 even classes.

The list through37-classes.jsonl is the exact prefix through weight 37 from the published bounded catalogue. The additional archive mid-proof.tar.gz has SHA-256 7556e28e3ac2f22f84fa4b0f5fc63d601865326f9793ddfed41ed19c3cd227e0. Rebuild the unary and binary files with the same literal-checking driver before running:

~~~sh
python shape_scout.py through37-classes.jsonl --limit 37 --dest replay-through245
python replay_through245.py through37-classes.jsonl replay-through245 small-proof.tar.gz mid-proof.tar.gz
~~~

Larger weights and symmetry-breaking additions remain outside this theorem. No minimum-degree-three counterexample or Lean claim follows from it.

## Through 259 vertices

The same catalogue has **56 classes through total weight 39**, corresponding
to at most 259 expanded vertices. It adds six weight-38 classes (252 vertices)
and six weight-39 classes (259 vertices). The latter have odd order, so cannot
be cubic. None of the six even-order starters has a deck-invariant matching
completion avoiding cycles of lengths 4, 8, 16, and 32.

Four of the six weight-38 cases require only unary and binary exclusions.
The remaining two have weights `(2,2,2,4,4,24)` and respective gains
`(1,1,2)` and `(1,1,3)`. The first uses 14,205 literal cycle witnesses
beyond binary. The second uses 9,317 explicit cycles with at least four
matching-orbit supports, plus 302,534 independently validated ternary
supports. The latter are stored as short triples of matching orbits, not as
trusted obligations: the replay reconstructs the graph on 252 vertices
and checks each by finding a literal simple dyadic cycle. Every retained
exclusion is monotone under adding matching edges.

The archive `larger-proof.tar.gz` has SHA-256
`1551badf49ccdfff333086f9f5759e1a60a3ef839b078f82f1f2bf1322c1c2fa`.
Replay the earlier 44 starter cases as above, then do:

~~~sh
python shape_scout.py through39-classes.jsonl --skip 44 --limit 39 --dest replay-through259
python replay_through259.py through39-classes.jsonl replay-through259 larger-proof.tar.gz
~~~

The second command uses a separate Python exact-cover search after checking
the cycle exclusions. Its optional pivot order changes traversal only, not
the set of candidate matchings. The canonical starter prefix can be regenerated
by the catalogue procedure linked above by filtering for weight at most 39.
No claim is made about symmetry-breaking completions, larger starters, or
the full Erdős–Gyárfás conjecture. This is not a Lean proof.
