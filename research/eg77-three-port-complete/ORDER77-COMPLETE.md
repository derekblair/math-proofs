# Every order-77 bipartite three-port arm has a dyadic cycle

Let G be a finite simple bipartite graph on 77 vertices with exactly three degree-two vertices on one side and all other vertices of degree three. Then it has a cycle of length 4, 8, or 16. This is a scoped computer-assisted finite theorem, not a Lean formalization or a resolution of the Erdős–Gyárfás conjecture.

## No clean hexagon

A clean hexagon avoids the ports and their neighbors. If a candidate has none, the established deletion/stripping argument and exact size inequalities give the no-clean core list. The [earlier numerical and three-defect reduction](../eg77-no-clean-checkpoints/THREE-DEFECT.md), [two-defect exclusion](../eg77-no-clean-two-defect/README.md), and [final one-defect exclusion](../eg77-no-clean-one-defect-complete/README.md) close every nonpure case. The [pure exclusion](../eg77-no-clean-pure-complete/FINAL-PUBLIC.md) covers the final (36,32) pure roster, and the [earlier pure reduction](../eg77-no-clean-checkpoints/PURE-LOW.md) excludes the smaller pure cores.

## Clean hexagons

The structural classification and orbit conventions come from the [complete order-75 proof](../eg75-three-port-complete/ORDER75-COMPLETE.md). At order 77 the no-ear suffix sides have 27 and 26 vertices and the one-ear sides 28 and 27. The exterior pools increase by one, and at least three interchangeable exterior slots already existed in each relevant port enumeration. The order-77 classification is rerun by the C++ census and independent Python orbit checks. There are 504 no-ear shards and 558 one-ear shards. Twin exact path predicates give matching terminal certificates; no cap or witness is evidence. Both predicates use the same shell traversal, but check forbidden path lengths differently.

| Shell | Verified shards | Port seeds | Search nodes | Path queries | Strict transfers |
|---|---:|---:|---:|---:|---:|
| No ear | 504 | 4,397 | 164,989,184 | 7,506,199,259 | 0 |
| One ear | 558 | 558 | 39,665,028 | 1,685,597,090 | 1,023,631 |

The no-ear counts include repeated prefix work in the single subdivided shard. The seeds and coverage are counted once, and the node and query totals are for one run of each pair of path predicates, not both validations combined.

The one-ear engine uses the established inductive transfer: moving to a new clean hexagon strictly reduces the number of ports at shell distance two, a tier between zero and three. Transfers may land at a no-ear configuration. A no-ear shard with strict lower-tier transfers uses the same ordering. The 98 positive-collision no-ear tier-zero rows and 130 tier-zero one-ear rows were verified directly, without transfers; they are possible independent rank-zero foundations. No equal-tier or alternate rank transfer was needed: 503 no-ear shards finish directly. The final no-ear seed is row `0 0 0 8 9`. A deterministic split at its third branching decision reaches 155 prefixes. All eight independent twin receipts visit the entire prefix traversal up to that depth and expand just the prefixes whose ordinals are in their own residue class modulo eight. Early terminal prefixes are checked before that split, so no such prefix is omitted. The eight residue rosters are disjoint and cover all 155 prefixes; every one is uncapped and witness-free. The lower-port-tier induction now closes the one-ear shell.

## Scoped consequence

In the same 15-vertex Halin-shore configuration with a two-vertex separator and three same-side three-port nonsingleton arms, order 75 forced each arm to have at least 77 vertices. Order 77 is now excluded, so the bound for that configuration rises from 248 to **15 + 2 + 3×79 = 254**. This is not a lower bound for arbitrary counterexamples.

## Reproduction

Archive SHA-256: `28f42e5f8c972f3569b8193ad1af40f69d81e66b0e32c8c631dba84f9e0b7c1c`. Extract and run `sha256sum -c COMPLETE77-SHA256SUMS`, `python3 orbit77-burnside.py | cmp - BURNSIDE77.log`, `python3 port-orbits77.py | cmp - ORBITS77.log`, `python3 audit77-final.py all | cmp - ROOT-ALL77.log` and `python3 audit77-final.py ear | cmp - ROOT-EAR77.log`. These audit all selected terminal results and both orbit enumerations. For a raw replay compile with C++20, -O3 and -D_GLIBCXX_ASSERTIONS, with -DMITM only for the second predicate. Compile suffix77-noear-orbits.cc for direct no-ear, suffix77-bidir.cc with -DTRANSFER for the one-ear engine, and suffix77-noear-transfer.cc with -DTRANSFER for lower-tier no-ear runs. Use `bash run77-safe.sh` in the relevant mode and exact roster order. The replay guard must exceed the accepted row's node count; raise it, never certify a capped row. Here 16,000,000 suffices. For the final no-ear row, instead compile suffix77-noear-split.cc with and without -DMITM, and run each executable as `0 0 0 8 9 16000000 3 8 i` for i=0 through 7. Store its outputs as the corresponding split77-final logs. No rank or nested fallback is selected in this certificate.
