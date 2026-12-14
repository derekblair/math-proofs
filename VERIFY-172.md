# Verification of PR #172

**PARTIAL.** The full through-20 claim passed an independent computational check. Formal verification of the new family and paper comparison are in progress. Four higher-order census results remain outside Lean.

## What was checked

The headline at `f4e48a43da31a04a3b73cdcf28fb8bc0c8cf05e7` concerns finite connected simple cubic graphs with at most 20 vertices. I incorporated master through `379cd50b7e949009bb884ae26d104fb4b3dbe52b` before verifying the draft, then included `0ed875e0c1b436de2e45bfc1cbfd3cdf2660da78` after PR #169 landed. Both revisions use the same pins.

A graceful labeling is an injection into the integers from 0 through the number of edges, realizing every positive difference up to that number exactly once on the unordered edges. The [formal definitions](lean/MathProofs/CubicGraceful/Graph.lean) use the actual Mathlib edge set, including its cardinality and unordered pairs. Cubicity means three neighbors per vertex. Connectivity is explicit. The degree sum and nonemptiness exclude odd orders and orders below four.

The [order-18](research/cubic-graceful-census/order18/README.md) and [order-20](research/cubic-graceful-census/order20/ORDER20.md) source dossiers supply 64 Lean rows each and external replay claims for the full catalogues. They do not supply a kernel proof of complete coverage. The additional prescribed-bridge, diamond and minimal-defect investigations are separate from the headline. I compiled their Lean modules, without relying on their auxiliary search counts or claiming a proof of those stronger graph statements.

## Original controls

All four source manifests passed `sha256sum -c SHA256SUMS`. I treated the dossier scripts as data. I independently parsed the packed order-18 rows and direct order-20 rows from the Lean source and checked endpoint bounds, distinct simple edges, connectivity, degree three, vertex injection, label bounds and the full difference multisets. All 128 passed. Each order had 64 distinct graph6 encodings. All 26 entries of `remaining20.g6` occurred among the order-20 controls.

The nine submitted Lean files compiled from scratch, each with `lean -j3 --trust=0 -DwarningAsError=true -R <source-directory> -o <fresh-object> <source>`. Every exit code was 0. A separate `LEAN_NUM_THREADS=1 taskset -c 15 leanchecker --verbose` replay of GracefulCheck, Rows0000, GracefulDirect, GracefulMask, GracefulRawSound, Rows20Control, Diamond, DiamondExterior and Tail exited 0. All their axiom reports were subsets of the three standard axioms.

## Independent census

I downloaded the [House of Graphs connected cubic lists](https://houseofgraphs.org/Cubic) at the nine even orders 4 through 20. I wrote a new producer and a standalone verifier. The latter reads only the supplied [integer codes](preprints/cubic-graceful/census/codes.txt.xz). It reconstructs the graph from one bounded endpoint per positive difference. It checks order, cubic degree, connectivity, canonical forms and automorphism multiplicities. It compares the sum of orbit sizes with an independent recurrence for connected labeled graphs at every order 1 through 20. No external numerical count is required. The results also agree with [Brinkmann, Goedgebeur and McKay, Table 1](https://dmtcs.episciences.org/articles/551/download#page=4).

Both C++20 builds used `g++ -std=c++20 -O3 -Wall -Wextra -Werror` and exited 0. The [verification instructions and per-order totals](preprints/cubic-graceful/census/README.md) include the complete data hashes. The verifier accepted all 556,471 classes with exact totals at every order (exit 0). Negative controls for an incomplete stream, a duplicate class, invalid endpoint count, unused digits and a malformed hexadecimal digit were all rejected (exit 1 each). A fresh producer run on six consecutive chunks reproduced the uncompressed stream exactly (cmp exit 0).

The SHA-256 of that stream is `36c95e0d2c09e52fc58b9227104d1714ad4bc08ee592345ec4477dbd2672352a`. These witnesses use a new encoding and a different input ordering. This independent confirmation does not attest the original source-only replay's uncommitted file hashes.
