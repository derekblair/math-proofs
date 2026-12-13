# Q9 eight-leaf star: groups of eight leaf translations

In the prescribed eight-leaf star of even-face directions, the exact maximum with a subgroup of eight leaf translations is **1368** positive edges. For each of the two all-even permutation classes, the exact maximum is **1360**. Groups containing a coordinate unit have an upper bound of **1360**; no equality claim is made for that case.

The [written proof](PROOF.md) reduces unit-free groups to three signed quotient computations. The Node replay verifies all 4,608 square constraints for each stored full-cube witness and repeats the exhaustive quotient optimizations. The unoptimized replay can take tens of seconds. The independent Python control checks all 2,025 rank-three period candidates, recovers the three unit-free permutation orbits, and verifies the full period group of each of the three witnesses by testing all 256 displacements.

```sh
sha256sum -c SHA256SUMS
node --check replay.js
node replay.js --witness-only
node replay.js
python3 independent_check.py
```

These checks use Node and Python 3.10 or later, with no third-party dependencies or network. This is not a Lean formalization. The result complements the [rank-four appendix](../rank-four/README.md) (1344 and 1312) and the [rank-at-least-two result](../README.md) (1368). It neither changes the 1369–1371 prescribed-star interval without a period constraint nor resolves [the unrestricted cube problem](https://www.erdosproblems.com/86). The signed-cube convention follows [Wang’s framework](https://arxiv.org/html/2611.14906v1).
