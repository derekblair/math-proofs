# Graceful labels for all 510,489 connected cubic graphs on 20 vertices

A graceful labeling of an m-edge graph injectively assigns vertex
labels in [0,m] and induces absolute edge differences 1,...,m
exactly once. Here graphs are finite, undirected and simple.
We prove the finite order-20 case by an exhaustive positive table
and independently verify its coverage. The unbounded conjecture
that all connected cubic graphs are graceful remains open.

The earlier [Kennedy 2021 primary honors-project record](https://digitalcommons.macalester.edu/mathcs_honors/54/)
states the result through order 16; [Gallian 2026](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf)
records the general conjecture. Our independent order-18 table and
this order-20 table bring the verified bound through 20 (odd cubic
orders are impossible by the degree sum). No earlier exact complete
order-18 or order-20 graceful-label result was identified in the
primary sources checked; this is not proof of priority.

## Coverage

Build and run McKay's `geng -cd3D3 20 30`. `-c` enforces
connectivity; both degree bounds are three. This produces 510,489
graph6 rows. The published independent exact count of connected
cubic order-20 isomorphism classes is 510,489 in [Brinkmann,
Goedgebeur and McKay 2011, Table 1](https://dmtcs.episciences.org/articles/551/download).
The `distinct.cpp` checker validates every row and verifies their
exact pairwise non-isomorphism using an independent
equitable-partition refinement / individualization algorithm.
The lexicographic-minimum leaf code is isomorphism invariant;
equal codes explicitly give a relabeling. See the included
order-18 README for complete algorithm reasoning and source
provenance. Hence our valid pairwise non-isomorphic count
equals the entire independently enumerated class.

## Witnesses

Each row of `labels20.txt` is the corresponding graph6 code
followed by 20 vertex labels in graph6 vertex order. The
independent Python verifier rejects any missing row, order change,
label repetition or range error, or wrong edge-difference multiset.
It accepted all 510,489 rows. The producer first ran an exact
search with cap 250,000, leaving 26 cases unchecked. A later
higher-cap pass found positive labels in all 26, worst 987,056
nodes. Neither the search logic nor its failures are used as
a certificate: all cases have explicit checked witnesses.
The initial search took 52.760s wall across eight processes;
the last 26 took 7.943s wall on one process. These are local
measurements, not general performance claims.

## Replay

Run `GENG=/path/to/nauty/geng bash replay.sh` with GNU C++20, Python 3,
and GNU split. The replay uses the producer and independent checkers
from the sibling order-18 folder, regenerates all rows, and checks the
exact data hashes. Set WORKERS for the producer (default 8). If you
already have the literal graph catalogue, set GRAPH20 to its absolute
path instead; the exact manifest digest is still mandatory. This
repository does not vendor the external generator or generated 60 MiB
tables. All witness and coverage checks are still replayable.


`GracefulCheck.lean` proves soundness of the numeric label checker:
accepted edge differences are a permutation of 1,...,m and labels
satisfy the checked uniqueness and bound. `Rows20Control.lean`
checks 64 corpus witnesses in the Lean kernel, including all 26
difficult solver cases and 38 regularly spaced controls. Regenerate
with `python make_order20_control.py` in a directory containing the
regenerated witness table, or use the checked control source. Compile
order18/GracefulCheck, GracefulDirect and GracefulMask in order, then
check the control using Lean 4.27 and matching mathlib. `GracefulRawSound.lean` proves the direct reflected checker implies an
explicit difference-permutation theorem. The external
count/isomorphism logic and entire 510,489 witness set are not
claimed end-to-end Lean verified.
