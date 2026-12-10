# Complete order-75 exclusion for bipartite three-port arms

Let G be a finite simple bipartite graph on 75 vertices, with exactly three degree-two ports all in one bipartition side and all other vertices cubic. Then G contains a cycle of length 4, 8, or 16. This is a computer-assisted finite theorem about this arm model, not the general Erdős–Gyárfás conjecture and not an end-to-end Lean proof.

## No clean hexagon

A clean hexagon avoids all ports and their neighbors. The [pure-minus proof](../eg75-three-port-no-clean-pure/README.md) excludes the five residual cubic-word rosters after the geometry and incidence inequalities. The [nonpure proof](../eg75-three-port-no-clean-two-defect/README.md) excludes all 24 numeric or analytic cases, including one- and two-defect exterior counts allowing zero full outside lines. The graph geometry was checked separately from its reusable Lean-verified incidence components.

## Clean hexagons

Use the [same shell classification and transfer order](../eg73-three-port-complete/ORDER73-COMPLETE.md). Order 75 adds one vertex to each exterior pool, yielding suffix sides 26 and 25 for a no-ear shell, and 27 and 26 for a one-ear shell. The canonical port-orbit census is unchanged because already at order 73 the interchangeable exterior pool had at least three slots available for the ports. Fresh C++ and independent Python orbit checks agree. Vertex masks use 128 bits, local suffix masks are 32-bit, and capacity work arrays have 27 entries.

The exact literal and meet-in-the-middle path engines agree on all terminal entries of both disjoint rosters. Previously coarse order-73 intervals were already split in this order's roster. Only the final exact intervals count; no capped result or graph witness is accepted.

| Shell | Checked shards | Port seeds | Search nodes | Exact path queries | Strict tier transfers |
|---|---:|---:|---:|---:|---:|
| No ear | 504 | 4,397 | 72,732,952 | 3,363,662,851 | 0 |
| One ear | 558 | 558 | 20,824,418 | 918,067,158 | 554,976 |

The two engines have different exact-length path predicates but share the shell constructor and suffix enumeration. The numbers above count one run of each row, not both checker runs combined. No no-ear row used a transfer or fallback proof.

The no-ear case needs no transfer. Every one-ear transfer lands at a strictly lower tier, the number of ports at clean-hexagon distance two, which lies between zero and three; it may land in an already excluded no-ear shell. Induction through these tiers closes the remaining branch.

## Consequence in the same separator configuration

In the same cubic configuration with a 15-vertex Halin shore, two-vertex separator, and three same-side three-port nonsingleton arms, [the order-73 proof](../eg73-three-port-complete/ORDER73-COMPLETE.md) forced arm order at least 75. Order 75 is now excluded, so the minimum rises to 77 and the scoped ambient bound improves from 242 to **15 + 2 + 3×77 = 248**. No lower bound of 248 is claimed for arbitrary counterexamples.

## Reproduction

Archive SHA-256: `e221a253f8ec133ce7cdb2b12c25d0a931b33dd5f3dd2d8b131dec06b468df03`. Run from an empty directory:

```sh
tar xzf order75-clean-complete-source.tar.gz
sha256sum -c COMPLETE75-SHA256SUMS
python3 orbit75-burnside.py | cmp - BURNSIDE75.log
python3 port-orbits75.py | cmp - ORBITS75.log
python3 select75.py | cmp - SELECTED75.LOGFILES
python3 audit75-mixed.py all | cmp - ROOT-NOEAR75-MIXED.log
python3 audit75-mixed.py ear | cmp - ROOT-EAR75.log
```

For a cold source replay, retain one untouched archive extraction to compare the raw terminal logs. In a second extraction, remove only the four result directories before running:

```sh
rm -rf literal75-results mitm75-results ear-literal75-results ear-mitm75-results
g++ -std=c++20 -O3 -D_GLIBCXX_ASSERTIONS suffix75-noear-orbits.cc -o literal75
g++ -std=c++20 -O3 -D_GLIBCXX_ASSERTIONS -DMITM suffix75-noear-orbits.cc -o mitm75
g++ -std=c++20 -O3 -D_GLIBCXX_ASSERTIONS -DTRANSFER suffix75-bidir.cc -o ear-literal75
g++ -std=c++20 -O3 -D_GLIBCXX_ASSERTIONS -DTRANSFER -DMITM suffix75-bidir.cc -o ear-mitm75
for solver in literal75 mitm75; do
  while read -r row; do CAP=10000000 bash run75.sh none "$solver" $row; done < CANON75-final2.roster
done
for solver in ear-literal75 ear-mitm75; do
  while read -r row; do CAP=10000000 bash run75.sh ear "$solver" $row; done < EAR75.roster
done
python3 audit75-mixed.py all | cmp - ROOT-NOEAR75-MIXED.log
python3 audit75-mixed.py ear | cmp - ROOT-EAR75.log
```

A cap is only a runtime guard; the audit accepts no row stopped at a cap. This packet verifies the clean case. The linked no-clean proofs are part of the complete theorem.
