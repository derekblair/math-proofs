# Five antichain anchors, outside singletons, smaller side exactly five

Extends [the smaller-side case](README.md) using identical sound opposite-aware very-good tests. Orient by poset duality so the designated side has exactly five distinct nonempty signatures; duplicate signatures supply a balanced pair directly. Isolated singleton is reduced as in the preceding note. Quotient designated side by simultaneous S5 relabelling, but do not quotient the other side; overcount, including ties in side size, is harmless. For each representative take cliques in the opposite valid-pair graph, requiring opposite size at least five, and then impose the mirror test on the designated side.

The pair test is exact for two same-side vertices to fail the very-good criterion. If either difference of anchor sets has size at least two, that incomparable pair blocks the chain condition. Else each nonempty difference consists of one anchor and selected opposing predecessor vertices below it but below no common/opposite-signature anchor: those vertices are mutually incomparable and the chain condition fails exactly when there are at least two. The terminal implementation uses two blocker bit masks for the mirror test; an empty directional difference supplies an empty blocker mask.

Complete opposing-aware terminal census: 2,160 designated orbits. Opposite sizes 5 through 10 have counts 128,841, 107,752, 44,447, 8,264, 889, 33; total 290,226. No greater size. Therefore all orders at most 20 (and at least 15). Exact chamber integrals use denominator 20! for all volumes including any fallback; the factorial-basis recurrence is the same as in the preceding note with 20 in both table and common scaling. The volume dimension does not increase in fallback: restricting one interval retains the dimension; a two-interval comparison deletes two factors and replaces them with the signed quadratic area formula of the preceding note. Python integers avoid fixed-width arithmetic. Check strictly positive total volume and test balance with inclusive integer inequalities.

Files terminal5.py, census5.py, check.py, cat.py, sparse.py. Reproducible bounded run:
```sh
timeout 180 bash -o pipefail -c 'python terminal5.py 5 2>terminal5.full.out | python census5.py 20 > census5.out'
```
The generator output cap is 300,000, strictly above the complete count; verify census total matches complete generator count, not merely the cap.

Verified run exited 0. Histogram (opposite size, balance witness kind):
~~~
5 2160 {5: 128841, 6: 107752, 7: 44447, 8: 8264, 9: 889, 10: 33} 290226
[((5, 0), 128841), ((6, 0), 107752), ((7, 0), 44447), ((8, 0), 8264), ((9, 0), 889), ((10, 0), 33)] 290226 CacheInfo(hits=34816027, misses=11093, maxsize=250000, currsize=11093)
~~~
Independent direct subset DP on maximum-order fixture (62,1411385686): 1,428,133,032,000 extensions with anchor 0 before 1, out of 2,248,705,002,240. Chamber integrals exactly agree (audit5-fixture.py and chamber5-fixture.py). No unresolved case.

For the literal order-20 check, write the row 62 1411385686 to a one-line file and pass it to audit5-fixture.py; pipe that row to chamber5-fixture.py with argument 20 for the separate chamber evaluation. This is a finite computer-assisted restriction, not a full five-anchor or integrity-six theorem.
