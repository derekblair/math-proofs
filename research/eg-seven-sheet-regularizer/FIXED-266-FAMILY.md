# One 266-vertex weighted base is excluded for every cyclic gain assignment

Place weights (1,1,6,2,7,23) on the edges 01,02,03,12,13,23 of K4.
For its cyclic seven-sheet covers, **none of the starting lifts**
avoiding cycles of lengths 4, 8, 16 and 32 admits a deck-invariant
cubic completion still avoiding those lengths. The expanded order is 266.
This one weighted base is not the entire 266-vertex catalogue.

Gauge the three star gains at vertex 0 to zero. A common nonzero scaling
of the deck coordinate sets the first nonzero remaining gain to 1.
There are 57 normalized nonzero gain triples and the zero triple. The
weighted base has no nonidentity vertex automorphism. The accompanying
independent enumeration explores all 58 triples and finds 18 that avoid
the four lengths. It works on the 28 branch vertices with positive-weight
edges, expanding lengths analytically: every simple cycle either uses
whole subdivided paths between branch vertices, or would have to stay in
a path, which is impossible. This base has exactly five dyadic circuits
of totals 4, 16, 32, 32, 32 (the other two totals are 14 and 30).

Of the eighteen remaining gain classes, fifteen are excluded by the
same orbit-level unary and binary cuts used in the smaller catalogue.
The other three, gains (1,0,2), (1,0,3), (1,0,4), use 801, 9,574,
and 5,296 checked higher-support literal cycles, respectively. Separate
Python exact matching searches replay the trimmed certificates. The
larger search is not used as a trusted source of negative conclusions.

From this directory run:

~~~sh
python verify_fixed266_catalogue.py fixed266-classes.jsonl
python shape_scout.py fixed266-classes.jsonl --limit 40 --dest replay-fixed266
python replay_fixed266.py fixed266-classes.jsonl replay-fixed266 fixed266-proof.tar.gz
~~~

The archive SHA-256 is
`433ed544ec9a9a75fedd3f1d2c5a19171486ed065ca21fdcfe89aaee02353215`.
Other weight vectors, symmetry-breaking completions, and the full
Erdős–Gyárfás conjecture remain out of scope. No Lean verification.
