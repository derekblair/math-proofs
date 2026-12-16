# Q9 eight-leaf star: groups of sixteen leaf translations

In the prescribed eight-leaf star parity model, the exact maximum with a subgroup of sixteen leaf translations is **1344**. For such a subgroup containing a coordinate unit, the exact maximum is **1312**. A translation sends leaf vertices by coordinatewise XOR and leaves the center bit unchanged.

The [proof](PROOF.md) classifies potential rank-four period spaces, proves the all-even upper bound by the Hadamard quotient, and reduces unit-containing cases to one explicit quotient. The [Node replay](replay.js) checks both full Q9 witnesses and the two 6561-vector unit quotient optimizations. The optional [independent Python control](independent_check.py) enumerates all maximal completely singular period spaces and recomputes both representative quotient profiles. It is support for the argument, not a replacement for the all-even proof.

```sh
sha256sum -c SHA256SUMS
node --check replay.js
node replay.js
python3 independent_check.py
```

No dependencies or network are needed beyond Node and Python 3.10 or later (only the Python control uses Python). This result is not Lean-formalized. It does not improve the known 1369–1371 interval without the translation requirement and does not resolve the unrestricted Erdős problem. It complements the rank-at-least-two optimum of 1368 in the companion dossier.

The sign convention and signed-adjacency identity follow [Wang's fully frustrated framework](https://arxiv.org/html/2611.14906v1). The [companion periodic proof](../README.md) has the previous subgroup bound and its own checked witnesses. The [Erdős problem statement](https://www.erdosproblems.com/86) is the unrestricted question. The new reduction, witnesses, and independent arithmetic replay are included in this appendix.
