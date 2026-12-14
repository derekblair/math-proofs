# Complete order-73 exclusion for bipartite three-port arms

Let G be a finite simple bipartite graph on 73 vertices, with exactly three degree-two ports all in one bipartition side and all other vertices cubic. Then G contains a cycle of length 4, 8, or 16. This is a computer-assisted finite theorem about the stated arm model, not the general Erdős–Gyárfás conjecture and not an end-to-end Lean proof.

## No clean hexagon

A clean hexagon avoids all ports and their neighbors. The [separate no-clean packet](../eg73-three-port-no-clean/NO-CLEAN73.md) closes both the pure and nonpure cases after port deletion and degree-two stripping. The pure case uses five-exterior rigidity and exact corrected port caps; the nonpure case uses 20 exact typed branches and the last strict single-defect inequality 3211 > 3155. Lean verifies the local near-port lemma and the general integer Jensen component, not the whole graph argument.

## Clean hexagons

The same proved [shell classification](../eg71-three-port-complete/ORDER71-COMPLETE.md) separates the no-ear and single-ear shells. Going from order 71 to 73 adds one exterior vertex per side; the resulting suffix sides have sizes 25 and 24 without an ear, and 26 and 25 with one. The canonical port-orbit census is unchanged because the interchangeable exterior pools already had three slots available for ports. Both the new C++ census and the independent Python orbit checks reproduce that roster. The search uses complete 128-bit vertex masks, 32-bit suffix masks and work arrays of capacity 26.

The two complete path engines run the same finite search and independently decide which edges close a 4-, 8-, or 16-cycle. No capped result is accepted. The coarse no-ear shards at e=0,t=2 and e=0,t=1 are replaced by disjoint unit ranges; old coarse files are not used in the archive. Exact agreement:

| Branch | Terminal shards | Retained prefixes | Search nodes | Path checks |
| --- | ---: | ---: | ---: | ---: |
| No ear | 504 | 4,397 | 32,912,914 | 1,538,079,973 |
| One ear | 558 | 558 | 10,992,229 | 511,052,711 |

The no-ear case has 2,243 fixed-prefix rejections and no transfers. The single-ear case has 290,296 strict downward transfers, which land in the now-closed no-ear case or at a smaller tier (the number of ports at clean-hexagon distance two). There are no terminal caps or graph witnesses. Since a tier-zero shell has no smaller tier, induction closes the one-ear branch and then the clean case.

## Consequence for the same separator configuration

The [previous order-71 certificate](../eg71-three-port-complete/ORDER71-COMPLETE.md) gave odd arm order at least 73 in the specified cubic configuration with a 15-vertex Halin shore, a two-vertex separator, and three same-side three-port nonsingleton arms. Order 73 is now excluded, so every arm there has order at least 75, and the total rises from 236 to **15 + 2 + 3×75 = 242**. This is not a 242-vertex lower bound for arbitrary counterexamples.

## Reproduction

Archive SHA-256: `0086aed517ac5b5eadbd3efd1b380581fa6ffd5ed6db7d64491751152f9e767f`. Extract and run `sha256sum -c COMPLETE73-SHA256SUMS`, `python3 orbit73-burnside.py | cmp - BURNSIDE73.log`, and `python3 port-orbits73.py | cmp - ORBITS73.log`. Then `python3 audit73-final2.py all | cmp - ROOT-NOEAR73.log` and `python3 audit73-final2.py ear | cmp - ROOT-EAR73.log`. To regenerate all raw receipts, build both sources in C++20 with optimizations and -D_GLIBCXX_ASSERTIONS, and add -DMITM to exactly one build of each. The ear source additionally needs -DTRANSFER. Run run73.sh with branch kind none or ear, the corresponding named solver, and each row of CANON73-final2.roster or EAR73.roster. A cap of 12000000 is sufficient for the recorded shards. The audits verify full ordered coverage and exact equality. See the separate no-clean packet for its earlier geometry and exact controls.
